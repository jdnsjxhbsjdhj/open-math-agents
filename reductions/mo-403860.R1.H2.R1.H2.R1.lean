import OMAReductions.R_mo_403860_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Finite size-4 elimination and permanent-1 minor / row-column-difference
gadget reduction for mo-403860.R1.H2.R1.H2.

We decompose OMA.R_mo_403860_R1_H2_R1.H2 into four components, while proving
all three permanent gadget bijections (addVertexGadget, rowDiffGadget,
colDiffGadget) and full polynomial-time TM2 conditional composition directly
inside this reduction:
- H1 (finite base case, m = 4): polynomial-time handler that directly solves
  all 4x4 instances and passes m >= 5 instances unchanged.
- H2 (unit (m-1)x(m-1) minor filter): polynomial-time search for any pair
  (r, c) whose (m-1)x(m-1) minor has permanent 1, applying addVertexGadget.
- H3 (row/col-difference unit (m-2)x(m-2) minor filter): polynomial-time
  search for row or column pairs differing in two entries whose (m-2)x(m-2)
  minor has permanent 1, applying rowDiffGadget or colDiffGadget.
- H4 (combinatorial core): polynomial-time +1 construction restricted to
  matching-covered square matrices of size m >= 5 with true diagonal, no
  forced vertices, >= 2 matchings in every diagonal minor, no unit
  (m-1)x(m-1) minor, and no row/col-difference unit (m-2)x(m-2) minor.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1

section Gadgets


private def finDrop {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  if h : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

lemma finDrop_ne {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : finDrop k i ≠ k := by
  unfold finDrop
  split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private def finDropEquiv {m : ℕ} (k : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ k} where
  toFun i := ⟨finDrop k i, finDrop_ne k i⟩
  invFun x :=
    if h : x.1.1 < k.1 then ⟨x.1.1, by omega⟩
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
  if h1 : i.1 < min a.1 b.1 then ⟨i.1, by omega⟩
  else if h2 : i.1 + 1 < max a.1 b.1 then ⟨i.1 + 1, by omega⟩
  else ⟨i.1 + 2, by omega⟩

lemma finDrop2_ne {m : ℕ} {a b : Fin m} (hab : a ≠ b) (i : Fin (m - 2)) :
    finDrop2 a b i ≠ a ∧ finDrop2 a b i ≠ b := by
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  unfold finDrop2
  split_ifs <;> constructor <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private def finDrop2Equiv {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Fin (m - 2) ≃ {i : Fin m // i ≠ a ∧ i ≠ b} where
  toFun i := ⟨finDrop2 a b i, finDrop2_ne hab i⟩
  invFun x :=
    if h1 : x.1.1 < min a.1 b.1 then ⟨x.1.1, by
      have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      omega⟩
    else if h2 : x.1.1 < max a.1 b.1 then ⟨x.1.1 - 1, by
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
        simp only [h1, h2, dite_false, h1', h2']
        omega

private def minor2 {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 c1 c2 : Fin m) :
    Fin (m - 2) → Fin (m - 2) → Bool :=
  fun i j => A (finDrop2 r1 r2 i) (finDrop2 c1 c2 j)

lemma matchings_minor1_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (minor1 A r c) =
      Nat.card {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).symm.trans (e.trans (finDropEquiv c)), fun x => by
          have h : A (finDrop r ((finDropEquiv r).symm x))
              (finDrop c (e ((finDropEquiv r).symm x))) = true := he ((finDropEquiv r).symm x)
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
      left_inv := by
        rintro ⟨e, he⟩; ext i; simp
      right_inv := by
        rintro ⟨e, he⟩; ext x; simp }

lemma matchings_minor2_eq {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c1 c2 : Fin m}
    (hr : r1 ≠ r2) (hc : c1 ≠ c2) :
    matchings (minor2 A r1 r2 c1 c2) =
      Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {j : Fin m // j ≠ c1 ∧ j ≠ c2} //
        ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDrop2Equiv hr).symm.trans (e.trans (finDrop2Equiv hc)), fun x => by
          have h : A (finDrop2 r1 r2 ((finDrop2Equiv hr).symm x))
              (finDrop2 c1 c2 (e ((finDrop2Equiv hr).symm x))) = true := he ((finDrop2Equiv hr).symm x)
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
      left_inv := by
        rintro ⟨e, he⟩; ext i; simp
      right_inv := by
        rintro ⟨e, he⟩; ext x; simp }

lemma matchings_transpose {l r : ℕ} (A : Fin l → Fin r → Bool) :
    matchings (fun j i => A i j) = matchings A := by
  unfold matchings
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨e, he⟩ => ⟨e.symm, fun i => by simpa using he (e.symm i)⟩
      invFun := fun ⟨e, he⟩ => ⟨e.symm, fun j => by simpa using he (e.symm j)⟩
      left_inv := by rintro ⟨e, he⟩; ext j; simp
      right_inv := by rintro ⟨e, he⟩; ext i; simp }

/-- Add 1 new vertex `m` with `B m m = true`, `B r m = true`, `B m c = true`. -/
private def addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else decide (i.1 = r.1)
    else
      if _ : j.1 < m then decide (j.1 = c.1)
      else true

lemma addVertexGadget_castSucc_castSucc {m : ℕ} (A : Fin m → Fin m → Bool) (r c i j : Fin m) :
    addVertexGadget A r c i.castSucc j.castSucc = A i j := by
  simp [addVertexGadget, i.2, j.2]

lemma addVertexGadget_castSucc_last {m : ℕ} (A : Fin m → Fin m → Bool) (r c i : Fin m) :
    addVertexGadget A r c i.castSucc (Fin.last m) = decide (i = r) := by
  simp [addVertexGadget, i.2, Fin.ext_iff]

lemma addVertexGadget_last_castSucc {m : ℕ} (A : Fin m → Fin m → Bool) (r c j : Fin m) :
    addVertexGadget A r c (Fin.last m) j.castSucc = decide (j = c) := by
  simp [addVertexGadget, j.2, Fin.ext_iff]

lemma addVertexGadget_last_last {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    addVertexGadget A r c (Fin.last m) (Fin.last m) = true := by
  simp [addVertexGadget]

lemma fin_lt_of_ne_last {m : ℕ} {x : Fin (m + 1)} (h : x ≠ Fin.last m) : x.1 < m := by
  have h1 : x.1 ≠ m := fun heq => h (Fin.ext heq)
  omega

lemma addVertex_forced {m : ℕ} {A : Fin m → Fin m → Bool} {r c : Fin m}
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
      toFun := fun i =>
        if hi : i.1 < m then (e ⟨i.1, hi⟩).castSucc else Fin.last m
      invFun := fun j =>
        if hj : j.1 < m then (e.symm ⟨j.1, hj⟩).castSucc else Fin.last m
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
        subst h1
        simp [addVertexGadget_last_last]⟩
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
          subst h1
          simp [addVertexGadget_castSucc_last]
        · have h1 : i = (⟨i.1, hi⟩ : Fin m).castSucc := by ext; rfl
          conv_lhs => rw [h1]
          simp only [Equiv.coe_fn_mk, Fin.val_castSucc, hi, dite_true, hr, dite_false,
            addVertexGadget_castSucc_castSucc]
          exact he ⟨⟨i.1, hi⟩, hr⟩
      · have h1 : i = Fin.last m := by ext; simp; omega
        subst h1
        simp [addVertexGadget_last_castSucc]⟩

/-- Exact permanent identity for `addVertexGadget`: `matchings B = matchings A + matchings (minor1 A r c)`. -/
theorem matchings_addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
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
      · simp only [hi, dite_true, Fin.val_castSucc]
        have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        rw [h1]
      · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
        subst h1; simp [hlast]
    · simp only [addVertex_toSum, hlast, dite_false, addVertex_fromSum]
      obtain ⟨heLast, heR⟩ := addVertex_forced he hlast
      by_cases hi : i.1 < m
      · by_cases hr : (⟨i.1, hi⟩ : Fin m) = r
        · have h1 : i = r.castSucc := Fin.ext (by simpa using congrArg Fin.val hr)
          subst h1
          simp [hi, hr, heR]
        · have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          simp [hi, hr, h1]
      · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
        subst h1
        simp [heLast]
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · have h1 : (addVertex_fromSum A r c (Sum.inl ⟨e, he⟩)).1 (Fin.last m) = Fin.last m := by
        simp [addVertex_fromSum]
      simp only [addVertex_toSum, h1, dite_true]
      congr 1; apply Subtype.ext; ext i
      simp [addVertex_fromSum, i.2]
    · have h1 : (addVertex_fromSum A r c (Sum.inr ⟨e, he⟩)).1 (Fin.last m) ≠ Fin.last m := by
        simp [addVertex_fromSum, Fin.castSucc_ne_last]
      simp only [addVertex_toSum, h1, dite_false]
      congr 1; apply Subtype.ext; ext x
      simp [addVertex_fromSum, x.1.2, x.2]

/-- Delete entry `(r, c)` from `A`. -/
private def delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if i = r ∧ j = c then false else A i j

private def rowDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 cp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  addVertexGadget (delEntry A r2 cp) r1 cp

private def colDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) (rp c1 c2 : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j => rowDiffGadget (fun a b => A b a) c1 c2 rp j i

lemma matchings_delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) (hrc : A r c = true) :
    matchings A = matchings (delEntry A r c) + matchings (minor1 A r c) := by
  rw [matchings_minor1_eq]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr ?_
  refine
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
        rintro ⟨e, he⟩
        ext i
        dsimp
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

lemma minor1_delEntry_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 cp : Fin m) :
    minor1 (delEntry A r2 cp) r1 cp = minor1 A r1 cp := by
  funext i j
  simp only [minor1, delEntry]
  have hne : finDrop cp j ≠ cp := finDrop_ne cp j
  simp [hne]

private def rowDiff_swapDom {m : ℕ} {r1 r2 : Fin m} (hr : r1 ≠ r2) :
    {i : Fin m // i ≠ r1} ≃ {i : Fin m // i ≠ r2} where
  toFun x := if hx : x.1 = r2 then ⟨r1, hr⟩ else ⟨x.1, hx⟩
  invFun x := if hx : x.1 = r1 then ⟨r2, hr.symm⟩ else ⟨x.1, hx⟩
  left_inv x := by
    by_cases hx : x.1 = r2
    · ext; simp [hx]
    · ext; simp [hx, x.2]
  right_inv x := by
    by_cases hx : x.1 = r1
    · ext; simp [hx]
    · ext; simp [hx, x.2]

private def rowDiff_toSum {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c cp : Fin m}
    (hr : r1 ≠ r2) (hc : c ≠ cp)
    (heq : ∀ j : Fin m, j ≠ c → j ≠ cp → A r2 j = A r1 j)
    (x : {e : {i : Fin m // i ≠ r1} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true}) :
    {e : {i : Fin m // i ≠ r2} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true} ⊕
    {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {j : Fin m // j ≠ c ∧ j ≠ cp} //
      ∀ i, A i.1 (e i).1 = true} :=
  let ⟨e, he⟩ := x
  if h : e ⟨r2, hr.symm⟩ = ⟨c, hc⟩ then
    Sum.inr ⟨{
      toFun := fun x =>
        ⟨(e ⟨x.1, x.2.1⟩).1,
          ⟨fun hx => x.2.2 (by
            have h1 : e ⟨x.1, x.2.1⟩ = e ⟨r2, hr.symm⟩ := by
              rw [h]; exact Subtype.ext hx
            exact congrArg Subtype.val (e.injective h1)),
           (e ⟨x.1, x.2.1⟩).2⟩⟩
      invFun := fun y =>
        ⟨(e.symm ⟨y.1, y.2.2⟩).1,
          ⟨(e.symm ⟨y.1, y.2.2⟩).2,
           fun hx => y.2.1 (by
            have h1 : e.symm ⟨y.1, y.2.2⟩ = ⟨r2, hr.symm⟩ := Subtype.ext hx
            have h2 : ⟨y.1, y.2.2⟩ = e ⟨r2, hr.symm⟩ := by
              rw [← h1]; exact (e.apply_symm_apply _).symm
            rw [h] at h2
            exact congrArg Subtype.val h2)⟩⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
    }, fun x => he ⟨x.1, x.2.1⟩⟩
  else
    Sum.inl ⟨(rowDiff_swapDom hr).symm.trans e, fun x => by
      dsimp [rowDiff_swapDom]
      split_ifs with hx
      · have hne_c : (e ⟨r2, hr.symm⟩).1 ≠ c := fun h1 => h (Subtype.ext h1)
        have hne_cp : (e ⟨r2, hr.symm⟩).1 ≠ cp := (e ⟨r2, hr.symm⟩).2
        have hA := he ⟨r2, hr.symm⟩
        rw [hx, ← heq (e ⟨r2, hr.symm⟩).1 hne_c hne_cp]
        exact hA
      · exact he ⟨x.1, hx⟩⟩

private def rowDiff_fromSum {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c cp : Fin m}
    (hr : r1 ≠ r2) (hc : c ≠ cp)
    (h2c : A r2 c = true) (h1c : A r1 c = false)
    (heq : ∀ j : Fin m, j ≠ c → j ≠ cp → A r2 j = A r1 j)
    (s : {e : {i : Fin m // i ≠ r2} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true} ⊕
      {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {j : Fin m // j ≠ c ∧ j ≠ cp} //
        ∀ i, A i.1 (e i).1 = true}) :
    {e : {i : Fin m // i ≠ r1} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true} :=
  match s with
  | Sum.inl ⟨e, he⟩ =>
    ⟨(rowDiff_swapDom hr).trans e, fun x => by
      dsimp [rowDiff_swapDom]
      split_ifs with hx
      · have hA := he ⟨r1, hr⟩
        have hne_c : (e ⟨r1, hr⟩).1 ≠ c := by
          intro h1
          rw [h1, h1c] at hA
          cases hA
        have hne_cp : (e ⟨r1, hr⟩).1 ≠ cp := (e ⟨r1, hr⟩).2
        rw [hx, heq (e ⟨r1, hr⟩).1 hne_c hne_cp]
        exact hA
      · exact he ⟨x.1, hx⟩⟩
  | Sum.inr ⟨e, he⟩ =>
    ⟨{
      toFun := fun x =>
        if hx : x.1 = r2 then ⟨c, hc⟩
        else ⟨(e ⟨x.1, x.2, hx⟩).1, (e ⟨x.1, x.2, hx⟩).2.2⟩
      invFun := fun y =>
        if hy : y.1 = c then ⟨r2, hr.symm⟩
        else ⟨(e.symm ⟨y.1, hy, y.2⟩).1, (e.symm ⟨y.1, hy, y.2⟩).2.1⟩
      left_inv := fun x => by
        by_cases hx : x.1 = r2
        · ext; simp [hx]
        · have hcne : (e ⟨x.1, x.2, hx⟩).1 ≠ c := (e ⟨x.1, x.2, hx⟩).2.1
          ext; simp [hx, hcne]
      right_inv := fun y => by
        by_cases hy : y.1 = c
        · ext; simp [hy]
        · have hrne : (e.symm ⟨y.1, hy, y.2⟩).1 ≠ r2 := (e.symm ⟨y.1, hy, y.2⟩).2.2
          ext; simp [hy, hrne]
    }, fun x => by
      by_cases hx : x.1 = r2
      · simp only [Equiv.coe_fn_mk, hx, dite_true]
        exact h2c
      · simp only [Equiv.coe_fn_mk, hx, dite_false]
        exact he ⟨x.1, x.2, hx⟩⟩

lemma matchings_minor1_rowDiff {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c cp : Fin m}
    (hr : r1 ≠ r2) (hc : c ≠ cp)
    (h2c : A r2 c = true) (h1c : A r1 c = false)
    (heq : ∀ j : Fin m, j ≠ c → j ≠ cp → A r2 j = A r1 j) :
    matchings (minor1 A r1 cp) =
      matchings (minor1 A r2 cp) + matchings (minor2 A r1 r2 c cp) := by
  rw [matchings_minor1_eq, matchings_minor1_eq, matchings_minor2_eq A hr hc]
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := rowDiff_toSum A hr hc heq
      invFun := rowDiff_fromSum A hr hc h2c h1c heq
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨e, he⟩
    apply Subtype.ext; ext x
    by_cases h : e ⟨r2, hr.symm⟩ = ⟨c, hc⟩
    · simp only [rowDiff_toSum, h, dite_true, rowDiff_fromSum, Equiv.coe_fn_mk]
      by_cases hx : x.1 = r2
      · have hx' : x = ⟨r2, hr.symm⟩ := Subtype.ext hx
        subst hx'; simp [h]
      · simp [hx]
    · simp only [rowDiff_toSum, h, dite_false, rowDiff_fromSum, Equiv.trans_apply,
        Equiv.symm_apply_apply]
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · have hne : (rowDiff_fromSum A hr hc h2c h1c heq (Sum.inl ⟨e, he⟩)).1 ⟨r2, hr.symm⟩ ≠ ⟨c, hc⟩ := by
        intro h
        have h1 : e ⟨r1, hr⟩ = ⟨c, hc⟩ := by simpa [rowDiff_fromSum, rowDiff_swapDom] using h
        have hA := he ⟨r1, hr⟩
        rw [h1] at hA
        simp only [h1c] at hA
        cases hA
      simp only [rowDiff_toSum, hne, dite_false]
      congr 1; apply Subtype.ext; ext x
      simp [rowDiff_fromSum]
    · have h1 : (rowDiff_fromSum A hr hc h2c h1c heq (Sum.inr ⟨e, he⟩)).1 ⟨r2, hr.symm⟩ = ⟨c, hc⟩ := by
        simp [rowDiff_fromSum]
      simp only [rowDiff_toSum, h1, dite_true]
      congr 1; apply Subtype.ext; ext x
      simp [rowDiff_fromSum, x.2.2]

theorem matchings_rowDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c cp : Fin m}
    (hr : r1 ≠ r2) (hc : c ≠ cp)
    (h2cp : A r2 cp = true) (h2c : A r2 c = true) (h1c : A r1 c = false)
    (heq : ∀ j : Fin m, j ≠ c → j ≠ cp → A r2 j = A r1 j) :
    matchings (rowDiffGadget A r1 r2 cp) = matchings A + matchings (minor2 A r1 r2 c cp) := by
  unfold rowDiffGadget
  rw [matchings_addVertexGadget, minor1_delEntry_eq]
  have h1 := matchings_delEntry A r2 cp h2cp
  have h2 := matchings_minor1_rowDiff A hr hc h2c h1c heq
  omega

theorem matchings_colDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r rp c1 c2 : Fin m}
    (hc : c1 ≠ c2) (hr : r ≠ rp)
    (hrpc2 : A rp c2 = true) (hrc2 : A r c2 = true) (hrc1 : A r c1 = false)
    (heq : ∀ i : Fin m, i ≠ r → i ≠ rp → A i c2 = A i c1) :
    matchings (colDiffGadget A rp c1 c2) = matchings A + matchings (minor2 A r rp c1 c2) := by
  have htr : matchings (colDiffGadget A rp c1 c2) =
      matchings (rowDiffGadget (fun a b => A b a) c1 c2 rp) :=
    matchings_transpose (rowDiffGadget (fun a b => A b a) c1 c2 rp)
  rw [htr, matchings_rowDiffGadget (fun a b => A b a) hc hr hrpc2 hrc2 hrc1 heq]
  rw [matchings_transpose A]
  exact congrArg (matchings A + ·) (matchings_transpose (minor2 A r rp c1 c2))

private lemma colDiffGadget_eq_inline {m : ℕ} (A : Fin m → Fin m → Bool) (rp c1 c2 : Fin m) :
    colDiffGadget A rp c1 c2 =
      (fun (i j : Fin (m + 1)) =>
        if hi : i.1 < m then
          if hj : j.1 < m then
            if (⟨i.1, hi⟩ : Fin m) = rp ∧ (⟨j.1, hj⟩ : Fin m) = c2 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (i.1 = rp.1)
        else if _ : j.1 < m then decide (j.1 = c1.1) else true) := by
  funext i j
  simp only [colDiffGadget, rowDiffGadget, addVertexGadget, delEntry]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, dite_true]
    by_cases h1 : (⟨i.1, hi⟩ : Fin m) = rp ∧ (⟨j.1, hj⟩ : Fin m) = c2
    · have h2 : (⟨j.1, hj⟩ : Fin m) = c2 ∧ (⟨i.1, hi⟩ : Fin m) = rp := ⟨h1.2, h1.1⟩
      simp [h1, h2]
    · have h2 : ¬ ((⟨j.1, hj⟩ : Fin m) = c2 ∧ (⟨i.1, hi⟩ : Fin m) = rp) :=
        fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

end Gadgets

section TM2CondComp


open Turing Turing.TM2 Turing.TM2.Stmt StateTransition

lemma flip_bind_some {α : Type*} (f : α → Option α) (x : α) :
    (some x >>= f) = f x := rfl

lemma flip_bind_none {α : Type*} (f : α → Option α) :
    (none >>= f) = none := rfl

lemma iter_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[n] (none >>= f) = none
    rw [flip_bind_none, ih]

/-- Maximum number of `push` operations executed in one `stepAux` call. -/
private def stmtPushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | push _ _ q => 1 + stmtPushBound q
  | peek _ _ q => stmtPushBound q
  | pop _ _ q => stmtPushBound q
  | load _ q => stmtPushBound q
  | branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp only [TM2.stepAux, stmtPushBound, add_zero, le_refl]
  | halt =>
    simp only [TM2.stepAux, stmtPushBound, add_zero, le_refl]

private def maxPushBound (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l => stmtPushBound (tm.m l))

lemma step_stk_length_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPushBound tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      injection h with hc
      rw [← hc]
      have hle := stepAux_stk_length_le (tm.m l) v S k
      have hsup : stmtPushBound (tm.m l) ≤ maxPushBound tm := by
        unfold maxPushBound
        let _ : Fintype tm.Λ := tm.ΛFin
        exact Finset.le_sup (f := fun l => stmtPushBound (tm.m l)) (Finset.mem_univ l)
      dsimp only
      omega

lemma iter_step_stk_length_le (tm : FinTM2) (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * maxPushBound tm := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at h ⊢
    subst h; exact le_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (some c >>= tm.step) = some c' at h
    rw [flip_bind_some] at h
    cases hstep : tm.step c with
    | none =>
      rw [hstep, iter_flip_bind_none] at h
      cases h
    | some c1 =>
      rw [hstep] at h
      have h1 := step_stk_length_le tm c c1 hstep k
      have h2 := ih c1 h
      have : (n + 1) * maxPushBound tm = n * maxPushBound tm + maxPushBound tm := by ring
      omega

lemma initList_stk_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split_ifs with hk
  · subst hk; simp
  · simp

lemma output_length_le_poly {f : List Bool → List Bool} (hf : TM2ComputableInPolyTime id id f)
    (s : List Bool) :
    (f s).length ≤ s.length + hf.time.eval s.length * maxPushBound hf.tm := by
  have hrun := hf.outputsFun s
  have hlen := iter_step_stk_length_le hf.tm hrun.steps
    (initList hf.tm (List.map hf.inputAlphabet.invFun s))
    (haltList hf.tm (List.map hf.outputAlphabet.invFun (f s)))
    hrun.evals_in_steps hf.tm.k₁
  have h1 : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (f s))).stk hf.tm.k₁).length =
      (f s).length := by
    simp [haltList]
  have h0 : ((initList hf.tm (List.map hf.inputAlphabet.invFun s)).stk hf.tm.k₁).length ≤ s.length := by
    have := initList_stk_length_le hf.tm (List.map hf.inputAlphabet.invFun s) hf.tm.k₁
    simpa using this
  rw [h1] at hlen
  have hstep : hrun.steps ≤ hf.time.eval s.length := by
    simpa using hrun.steps_le_m
  have hmul : hrun.steps * maxPushBound hf.tm ≤ hf.time.eval s.length * maxPushBound hf.tm :=
    Nat.mul_le_mul_right _ hstep
  omega

/-- Labels for the conditional composition machine. -/
private inductive CondLabel (Λ₁ Λ₂ : Type) : Type
  | run1 : Λ₁ → CondLabel Λ₁ Λ₂
  | dispatch : CondLabel Λ₁ Λ₂
  | toTmp : Bool → CondLabel Λ₁ Λ₂
  | fromTmp : Bool → CondLabel Λ₁ Λ₂
  | run2 : Λ₂ → CondLabel Λ₁ Λ₂

private instance instFintypeCondLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CondLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Λ₁ ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Λ₂)
    { toFun := fun
        | Sum.inl l => .run1 l
        | Sum.inr (Sum.inl ()) => .dispatch
        | Sum.inr (Sum.inr (Sum.inl b)) => .toTmp b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => .fromTmp b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => .run2 l
      invFun := fun
        | .run1 l => Sum.inl l
        | .dispatch => Sum.inr (Sum.inl ())
        | .toTmp b => Sum.inr (Sum.inr (Sum.inl b))
        | .fromTmp b => Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))
        | .run2 l => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
      left_inv := by rintro (l | ⟨⟩ | b | b | l) <;> rfl
      right_inv := by rintro (l | _ | b | b | l) <;> rfl }

section BuildMachine

variable {f g : List Bool → List Bool}
variable (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g)

private abbrev CombK (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) : Type :=
  Option (hf.tm.K ⊕ hg.tm.K)

private def combDecidableEq (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) :
    DecidableEq (CombK hf hg) := by
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  infer_instance

private abbrev CombΓ (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) :
    CombK hf hg → Type
  | none => Bool
  | some (Sum.inl k) => hf.tm.Γ k
  | some (Sum.inr k) => hg.tm.Γ k

private abbrev CombΛ (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) : Type :=
  CondLabel hf.tm.Λ hg.tm.Λ

private abbrev Combσ (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) : Type :=
  hf.tm.σ × hg.tm.σ × Option Bool

private def combInitσ : Combσ hf hg :=
  (hf.tm.initialState, hg.tm.initialState, none)

private def liftStmt1 :
    TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
    TM2.Stmt (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
  | push k fn q => push (some (Sum.inl k)) (fun v => fn v.1) (liftStmt1 q)
  | peek k fn q => peek (some (Sum.inl k)) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | pop k fn q => pop (some (Sum.inl k)) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | load fn q => load (fun v => (fn v.1, v.2)) (liftStmt1 q)
  | branch fn q₁ q₂ => branch (fun v => fn v.1) (liftStmt1 q₁) (liftStmt1 q₂)
  | goto fn => goto (fun v => CondLabel.run1 (fn v.1))
  | halt => goto (fun _ => CondLabel.dispatch)

private def liftStmt2 :
    TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
    TM2.Stmt (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
  | push k fn q => push (some (Sum.inr k)) (fun v => fn v.2.1) (liftStmt2 q)
  | peek k fn q => peek (some (Sum.inr k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | pop k fn q => pop (some (Sum.inr k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | load fn q => load (fun v => (v.1, fn v.2.1, v.2.2)) (liftStmt2 q)
  | branch fn q₁ q₂ => branch (fun v => fn v.2.1) (liftStmt2 q₁) (liftStmt2 q₂)
  | goto fn => goto (fun v => CondLabel.run2 (fn v.2.1))
  | halt => halt

private def combProg : CombΛ hf hg → TM2.Stmt (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
  | .run1 l => liftStmt1 hf hg (hf.tm.m l)
  | .dispatch =>
      pop (some (Sum.inl hf.tm.k₁))
        (fun v o => (v.1, v.2.1, o.map hf.outputAlphabet.toFun))
        (branch (fun v => v.2.2.isNone)
          (load (fun _ => combInitσ hf hg) halt)
          (branch (fun v => v.2.2.getD false)
            (load (fun _ => combInitσ hf hg) (goto (fun _ => .toTmp true)))
            (load (fun _ => combInitσ hf hg) (goto (fun _ => .toTmp false)))))
  | .toTmp tag =>
      pop (some (Sum.inl hf.tm.k₁))
        (fun v o => (v.1, v.2.1, o.map hf.outputAlphabet.toFun))
        (branch (fun v => v.2.2.isNone)
          (load (fun _ => combInitσ hf hg) (goto (fun _ => .fromTmp tag)))
          (push none (fun v => v.2.2.getD false)
            (load (fun _ => combInitσ hf hg) (goto (fun _ => .toTmp tag)))))
  | .fromTmp false =>
      pop none
        (fun v o => (v.1, v.2.1, o))
        (branch (fun v => v.2.2.isNone)
          (load (fun _ => combInitσ hf hg) halt)
          (push (some (Sum.inr hg.tm.k₁))
            (fun v => hg.outputAlphabet.invFun (v.2.2.getD false))
            (load (fun _ => combInitσ hf hg) (goto (fun _ => .fromTmp false)))))
  | .fromTmp true =>
      pop none
        (fun v o => (v.1, v.2.1, o))
        (branch (fun v => v.2.2.isNone)
          (load (fun _ => combInitσ hf hg) (goto (fun _ => .run2 hg.tm.main)))
          (push (some (Sum.inr hg.tm.k₀))
            (fun v => hg.inputAlphabet.invFun (v.2.2.getD false))
            (load (fun _ => combInitσ hf hg) (goto (fun _ => .fromTmp true)))))
  | .run2 l => liftStmt2 hf hg (hg.tm.m l)

private def combTM : FinTM2 where
  K := CombK hf hg
  kDecidableEq := combDecidableEq hf hg
  kFin := by
    letI : Fintype hf.tm.K := hf.tm.kFin
    letI : Fintype hg.tm.K := hg.tm.kFin
    infer_instance
  k₀ := some (Sum.inl hf.tm.k₀)
  k₁ := some (Sum.inr hg.tm.k₁)
  Γ := CombΓ hf hg
  Λ := CombΛ hf hg
  main := .run1 hf.tm.main
  ΛFin := by
    letI : Fintype hf.tm.Λ := hf.tm.ΛFin
    letI : Fintype hg.tm.Λ := hg.tm.ΛFin
    infer_instance
  σ := Combσ hf hg
  initialState := combInitσ hf hg
  σFin := by
    letI : Fintype hf.tm.σ := hf.tm.σFin
    letI : Fintype hg.tm.σ := hg.tm.σFin
    infer_instance
  Γk₀Fin := hf.tm.Γk₀Fin
  m := combProg hf hg

private def embedStk1 (S : ∀ k, List (hf.tm.Γ k)) : ∀ k, List (CombΓ hf hg k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

private def embedStk2 (S : ∀ k, List (hg.tm.Γ k)) : ∀ k, List (CombΓ hf hg k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k

private def embedCfg1 (c : hf.tm.Cfg) : (combTM hf hg).Cfg where
  l := match c.l with
    | some l => some (.run1 l)
    | none => some .dispatch
  var := (c.var, hg.tm.initialState, none)
  stk := embedStk1 hf hg c.stk

private def embedCfg2 (c : hg.tm.Cfg) : (combTM hf hg).Cfg where
  l := c.l.map .run2
  var := (hf.tm.initialState, c.var, none)
  stk := embedStk2 hf hg c.stk

lemma embedStk1_update (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K) (xs : List (hf.tm.Γ k)) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (embedStk1 hf hg S) (some (Sum.inl k)) xs =
    embedStk1 hf hg (@Function.update hf.tm.K (fun k => List (hf.tm.Γ k))
      hf.tm.kDecidableEq S k xs) := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  funext x
  cases x with
  | none =>
    rw [Function.update_of_ne ((Option.some_ne_none _).symm)]; rfl
  | some x =>
    cases x with
    | inl k' =>
      by_cases h : k' = k
      · subst h
        rw [Function.update_self]; dsimp only [embedStk1]; rw [Function.update_self]
      · have hne : (some (Sum.inl k') : CombK hf hg) ≠ some (Sum.inl k) := by
          intro h1; exact h (Sum.inl.inj (Option.some.inj h1))
        rw [Function.update_of_ne hne]; dsimp only [embedStk1]; rw [Function.update_of_ne h]
    | inr k' =>
      have hne : (some (Sum.inr k') : CombK hf hg) ≠ some (Sum.inl k) := by
        intro h1; cases Option.some.inj h1
      rw [Function.update_of_ne hne]; rfl

lemma embedStk2_update (S : ∀ k, List (hg.tm.Γ k)) (k : hg.tm.K) (xs : List (hg.tm.Γ k)) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (embedStk2 hf hg S) (some (Sum.inr k)) xs =
    embedStk2 hf hg (@Function.update hg.tm.K (fun k => List (hg.tm.Γ k))
      hg.tm.kDecidableEq S k xs) := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  funext x
  cases x with
  | none =>
    rw [Function.update_of_ne ((Option.some_ne_none _).symm)]; rfl
  | some x =>
    cases x with
    | inl k' =>
      have hne : (some (Sum.inl k') : CombK hf hg) ≠ some (Sum.inr k) := by
        intro h1; cases Option.some.inj h1
      rw [Function.update_of_ne hne]; rfl
    | inr k' =>
      by_cases h : k' = k
      · subst h
        rw [Function.update_self]; dsimp only [embedStk2]; rw [Function.update_self]
      · have hne : (some (Sum.inr k') : CombK hf hg) ≠ some (Sum.inr k) := by
          intro h1; exact h (Sum.inr.inj (Option.some.inj h1))
        rw [Function.update_of_ne hne]; dsimp only [embedStk2]; rw [Function.update_of_ne h]

lemma stepAux_lift1 (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
    (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) :
    @TM2.stepAux (CombK hf hg) (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
      (combDecidableEq hf hg) (liftStmt1 hf hg q) (v, hg.tm.initialState, none)
      (embedStk1 hf hg S) =
    embedCfg1 hf hg (@TM2.stepAux hf.tm.K hf.tm.Γ hf.tm.Λ hf.tm.σ hf.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
    simp only [liftStmt1, TM2.stepAux, embedStk1]
    erw [embedStk1_update hf hg S k (fn v :: S k)]
    exact ih v _
  | peek k fn q ih =>
    simp only [liftStmt1, TM2.stepAux, embedStk1]
    exact ih (fn v (S k).head?) S
  | pop k fn q ih =>
    simp only [liftStmt1, TM2.stepAux, embedStk1]
    erw [embedStk1_update hf hg S k (S k).tail]
    exact ih (fn v (S k).head?) _
  | load fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn =>
    rfl
  | halt =>
    rfl

lemma stepAux_lift2 (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ)
    (v : hg.tm.σ) (S : ∀ k, List (hg.tm.Γ k)) :
    @TM2.stepAux (CombK hf hg) (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
      (combDecidableEq hf hg) (liftStmt2 hf hg q) (hf.tm.initialState, v, none)
      (embedStk2 hf hg S) =
    embedCfg2 hf hg (@TM2.stepAux hg.tm.K hg.tm.Γ hg.tm.Λ hg.tm.σ hg.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
    simp only [liftStmt2, TM2.stepAux, embedStk2]
    erw [embedStk2_update hf hg S k (fn v :: S k)]
    exact ih v _
  | peek k fn q ih =>
    simp only [liftStmt2, TM2.stepAux, embedStk2]
    exact ih (fn v (S k).head?) S
  | pop k fn q ih =>
    simp only [liftStmt2, TM2.stepAux, embedStk2]
    erw [embedStk2_update hf hg S k (S k).tail]
    exact ih (fn v (S k).head?) _
  | load fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (fn v) S
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases fn v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto fn =>
    rfl
  | halt =>
    rfl

lemma sim1_iter (n : ℕ) (c c' : hf.tm.Cfg)
    (h : (flip bind hf.tm.step)^[n] (some c) = some c') :
    (flip bind (combTM hf hg).step)^[n] (some (embedCfg1 hf hg c)) =
      some (embedCfg1 hf hg c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind hf.tm.step)^[n] (some c >>= hf.tm.step) = some c' at h
    change (flip bind (combTM hf hg).step)^[n] (some (embedCfg1 hf hg c) >>= (combTM hf hg).step) = _
    rw [flip_bind_some] at h ⊢
    cases c with
    | mk l v S =>
      cases l with
      | none =>
        have hnone : hf.tm.step ⟨none, v, S⟩ = none := rfl
        rw [hnone, iter_flip_bind_none] at h; cases h
      | some l =>
        have hstep1 : hf.tm.step ⟨some l, v, S⟩ =
            some (@TM2.stepAux hf.tm.K hf.tm.Γ hf.tm.Λ hf.tm.σ
              hf.tm.kDecidableEq (hf.tm.m l) v S) := rfl
        rw [hstep1] at h
        have hstep : (combTM hf hg).step (embedCfg1 hf hg ⟨some l, v, S⟩) =
            some (embedCfg1 hf hg (@TM2.stepAux hf.tm.K hf.tm.Γ hf.tm.Λ hf.tm.σ
              hf.tm.kDecidableEq (hf.tm.m l) v S)) := by
          change some (@TM2.stepAux (CombK hf hg) (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
            (combDecidableEq hf hg) (liftStmt1 hf hg (hf.tm.m l)) (v, hg.tm.initialState, none)
            (embedStk1 hf hg S)) = _
          exact congrArg some (stepAux_lift1 hf hg (hf.tm.m l) v S)
        rw [hstep]
        exact ih _ h

lemma sim2_iter (n : ℕ) (c c' : hg.tm.Cfg)
    (h : (flip bind hg.tm.step)^[n] (some c) = some c') :
    (flip bind (combTM hf hg).step)^[n] (some (embedCfg2 hf hg c)) =
      some (embedCfg2 hf hg c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind hg.tm.step)^[n] (some c >>= hg.tm.step) = some c' at h
    change (flip bind (combTM hf hg).step)^[n] (some (embedCfg2 hf hg c) >>= (combTM hf hg).step) = _
    rw [flip_bind_some] at h ⊢
    cases c with
    | mk l v S =>
      cases l with
      | none =>
        have hnone : hg.tm.step ⟨none, v, S⟩ = none := rfl
        rw [hnone, iter_flip_bind_none] at h; cases h
      | some l =>
        have hstep1 : hg.tm.step ⟨some l, v, S⟩ =
            some (@TM2.stepAux hg.tm.K hg.tm.Γ hg.tm.Λ hg.tm.σ
              hg.tm.kDecidableEq (hg.tm.m l) v S) := rfl
        rw [hstep1] at h
        have hstep : (combTM hf hg).step (embedCfg2 hf hg ⟨some l, v, S⟩) =
            some (embedCfg2 hf hg (@TM2.stepAux hg.tm.K hg.tm.Γ hg.tm.Λ hg.tm.σ
              hg.tm.kDecidableEq (hg.tm.m l) v S)) := by
          change some (@TM2.stepAux (CombK hf hg) (CombΓ hf hg) (CombΛ hf hg) (Combσ hf hg)
            (combDecidableEq hf hg) (liftStmt2 hf hg (hg.tm.m l)) (hf.tm.initialState, v, none)
            (embedStk2 hf hg S)) = _
          exact congrArg some (stepAux_lift2 hf hg (hg.tm.m l) v S)
        rw [hstep]
        exact ih _ h

/-- Stack state with `xs` on `M1.k₁` (encoded via `hf.outputAlphabet.invFun`) and `ys` on `tmp`. -/
private def midStk1 (xs ys : List Bool) : ∀ k, List (CombΓ hf hg k)
  | none => ys
  | some (Sum.inl k) =>
      @dite _ (k = hf.tm.k₁) (hf.tm.kDecidableEq k hf.tm.k₁)
        (fun h => h ▸ xs.map hf.outputAlphabet.invFun) (fun _ => [])
  | some (Sum.inr _) => []

/-- Stack state with `ys` on `tmp` and `zs` on `M2.k₁` (encoded via `hg.outputAlphabet.invFun`). -/
private def midStkOut (ys zs : List Bool) : ∀ k, List (CombΓ hf hg k)
  | none => ys
  | some (Sum.inl _) => []
  | some (Sum.inr k) =>
      @dite _ (k = hg.tm.k₁) (hg.tm.kDecidableEq k hg.tm.k₁)
        (fun h => h ▸ zs.map hg.outputAlphabet.invFun) (fun _ => [])

/-- Stack state with `ys` on `tmp` and `zs` on `M2.k₀` (encoded via `hg.inputAlphabet.invFun`). -/
private def midStkIn (ys zs : List Bool) : ∀ k, List (CombΓ hf hg k)
  | none => ys
  | some (Sum.inl _) => []
  | some (Sum.inr k) =>
      @dite _ (k = hg.tm.k₀) (hg.tm.kDecidableEq k hg.tm.k₀)
        (fun h => h ▸ zs.map hg.inputAlphabet.invFun) (fun _ => [])

lemma midStk1_k1 (xs ys : List Bool) :
    midStk1 hf hg xs ys (some (Sum.inl hf.tm.k₁)) = xs.map hf.outputAlphabet.invFun := by
  let _ : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  dsimp only [midStk1]; exact dif_pos rfl

lemma midStkOut_k1 (ys zs : List Bool) :
    midStkOut hf hg ys zs (some (Sum.inr hg.tm.k₁)) = zs.map hg.outputAlphabet.invFun := by
  let _ : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  dsimp only [midStkOut]; exact dif_pos rfl

lemma midStkIn_k0 (ys zs : List Bool) :
    midStkIn hf hg ys zs (some (Sum.inr hg.tm.k₀)) = zs.map hg.inputAlphabet.invFun := by
  let _ : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  dsimp only [midStkIn]; exact dif_pos rfl

lemma update_midStk1_k1 (xs xs' ys : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStk1 hf hg xs ys) (some (Sum.inl hf.tm.k₁))
      (xs'.map hf.outputAlphabet.invFun) =
    midStk1 hf hg xs' ys := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  funext k
  cases k with
  | none => rw [Function.update_of_ne ((Option.some_ne_none _).symm)]; rfl
  | some k =>
    cases k with
    | inl k =>
      by_cases h : k = hf.tm.k₁
      · subst h; rw [Function.update_self]; exact (midStk1_k1 hf hg xs' ys).symm
      · have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inl hf.tm.k₁) := by
          intro h1; exact h (Sum.inl.inj (Option.some.inj h1))
        rw [Function.update_of_ne hne]; dsimp only [midStk1]; rw [dif_neg h, dif_neg h]
    | inr k =>
      have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inl hf.tm.k₁) := by
        intro h1; cases Option.some.inj h1
      rw [Function.update_of_ne hne]; rfl

lemma update_midStk1_none (xs ys ys' : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStk1 hf hg xs ys) none ys' =
    midStk1 hf hg xs ys' := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  funext k
  cases k with
  | none => rw [Function.update_self]; rfl
  | some k => rw [Function.update_of_ne (Option.some_ne_none k)]; cases k <;> rfl

lemma update_midStkOut_none (ys ys' zs : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStkOut hf hg ys zs) none ys' =
    midStkOut hf hg ys' zs := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  funext k
  cases k with
  | none => rw [Function.update_self]; rfl
  | some k => rw [Function.update_of_ne (Option.some_ne_none k)]; cases k <;> rfl

lemma update_midStkOut_k1 (ys zs zs' : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStkOut hf hg ys zs) (some (Sum.inr hg.tm.k₁))
      (zs'.map hg.outputAlphabet.invFun) =
    midStkOut hf hg ys zs' := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  funext k
  cases k with
  | none => rw [Function.update_of_ne ((Option.some_ne_none _).symm)]; rfl
  | some k =>
    cases k with
    | inl k =>
      have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
        intro h1; cases Option.some.inj h1
      rw [Function.update_of_ne hne]; rfl
    | inr k =>
      by_cases h : k = hg.tm.k₁
      · subst h; rw [Function.update_self]; exact (midStkOut_k1 hf hg ys zs').symm
      · have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
          intro h1; exact h (Sum.inr.inj (Option.some.inj h1))
        rw [Function.update_of_ne hne]; dsimp only [midStkOut]; rw [dif_neg h, dif_neg h]

lemma update_midStkIn_none (ys ys' zs : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStkIn hf hg ys zs) none ys' =
    midStkIn hf hg ys' zs := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  funext k
  cases k with
  | none => rw [Function.update_self]; rfl
  | some k => rw [Function.update_of_ne (Option.some_ne_none k)]; cases k <;> rfl

lemma update_midStkIn_k0 (ys zs zs' : List Bool) :
    @Function.update (CombK hf hg) (fun k => List (CombΓ hf hg k))
      (combDecidableEq hf hg) (midStkIn hf hg ys zs) (some (Sum.inr hg.tm.k₀))
      (zs'.map hg.inputAlphabet.invFun) =
    midStkIn hf hg ys zs' := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  funext k
  cases k with
  | none => rw [Function.update_of_ne ((Option.some_ne_none _).symm)]; rfl
  | some k =>
    cases k with
    | inl k =>
      have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₀) := by
        intro h1; cases Option.some.inj h1
      rw [Function.update_of_ne hne]; rfl
    | inr k =>
      by_cases h : k = hg.tm.k₀
      · subst h; rw [Function.update_self]; exact (midStkIn_k0 hf hg ys zs').symm
      · have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₀) := by
          intro h1; exact h (Sum.inr.inj (Option.some.inj h1))
        rw [Function.update_of_ne hne]; dsimp only [midStkIn]; rw [dif_neg h, dif_neg h]

private def toTmp_loop (tag : Bool) (xs ys : List Bool) :
    EvalsToInTime (combTM hf hg).step
      ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg xs ys⟩
      (some ⟨some (.fromTmp tag), combInitσ hf hg, midStk1 hf hg [] (xs.reverse ++ ys)⟩)
      (xs.length + 1) := by
  induction xs generalizing ys with
  | nil =>
    have hstep : (combTM hf hg).step
        ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg [] ys⟩ =
        some ⟨some (.fromTmp tag), combInitσ hf hg, midStk1 hf hg [] ([].reverse ++ ys)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStk1_k1,
        List.map_nil, List.head?_nil, List.tail_nil, Option.map_none, Option.isNone_none, cond_true,
        List.reverse_nil, List.nil_append]
      have hupd := update_midStk1_k1 hf hg [] [] ys
      simp only [List.map_nil] at hupd
      exact congrArg (fun S => some (⟨some (.fromTmp tag), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg)) hupd
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b xs ih =>
    have hstep : (combTM hf hg).step
        ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg (b :: xs) ys⟩ =
        some ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg xs (b :: ys)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStk1_k1,
        List.map_cons, List.head?_cons, List.tail_cons, Option.map_some, Equiv.toFun_as_coe,
        Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.isNone_some, cond_false,
        Option.getD_some]
      erw [update_midStk1_k1 hf hg (b :: xs) xs ys]
      have hupd2 := update_midStk1_none hf hg xs ys (b :: ys)
      exact congrArg (fun S => some (⟨some (.toTmp tag), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg)) hupd2
    have h1 : EvalsToInTime (combTM hf hg).step
        ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg (b :: xs) ys⟩
        (some ⟨some (.toTmp tag), combInitσ hf hg, midStk1 hf hg xs (b :: ys)⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have h2 := ih (b :: ys)
    have ht := EvalsToInTime.trans (combTM hf hg).step 1 (xs.length + 1) _ _ _ h1 h2
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

private def fromTmpFalse_loop (ys zs : List Bool) :
    EvalsToInTime (combTM hf hg).step
      ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg ys zs⟩
      (some ⟨none, combInitσ hf hg, midStkOut hf hg [] (ys.reverse ++ zs)⟩)
      (ys.length + 1) := by
  induction ys generalizing zs with
  | nil =>
    have hstep : (combTM hf hg).step
        ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg [] zs⟩ =
        some ⟨none, combInitσ hf hg, midStkOut hf hg [] ([].reverse ++ zs)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStkOut,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      exact congrArg (fun S => some (⟨none, combInitσ hf hg, S⟩ : (combTM hf hg).Cfg)) (update_midStkOut_none hf hg [] [] zs)
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : (combTM hf hg).step
        ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg (b :: ys) zs⟩ =
        some ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg ys (b :: zs)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStkOut,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [update_midStkOut_none hf hg (b :: ys) ys zs]
      rw [midStkOut_k1]
      have hupd2 := update_midStkOut_k1 hf hg ys zs (b :: zs)
      simp only [List.map_cons] at hupd2
      exact congrArg (fun S => some (⟨some (.fromTmp false), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg)) hupd2
    have h1 : EvalsToInTime (combTM hf hg).step
        ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg (b :: ys) zs⟩
        (some ⟨some (.fromTmp false), combInitσ hf hg, midStkOut hf hg ys (b :: zs)⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have h2 := ih (b :: zs)
    have ht := EvalsToInTime.trans (combTM hf hg).step 1 (ys.length + 1) _ _ _ h1 h2
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

private def fromTmpTrue_loop (ys zs : List Bool) :
    EvalsToInTime (combTM hf hg).step
      ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg ys zs⟩
      (some ⟨some (.run2 hg.tm.main), combInitσ hf hg, midStkIn hf hg [] (ys.reverse ++ zs)⟩)
      (ys.length + 1) := by
  induction ys generalizing zs with
  | nil =>
    have hstep : (combTM hf hg).step
        ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg [] zs⟩ =
        some ⟨some (.run2 hg.tm.main), combInitσ hf hg, midStkIn hf hg [] ([].reverse ++ zs)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStkIn,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      exact congrArg (fun S => some (⟨some (.run2 hg.tm.main), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg))
        (update_midStkIn_none hf hg [] [] zs)
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : (combTM hf hg).step
        ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg (b :: ys) zs⟩ =
        some ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg ys (b :: zs)⟩ := by
      simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStkIn,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [update_midStkIn_none hf hg (b :: ys) ys zs]
      rw [midStkIn_k0]
      have hupd2 := update_midStkIn_k0 hf hg ys zs (b :: zs)
      simp only [List.map_cons] at hupd2
      exact congrArg (fun S => some (⟨some (.fromTmp true), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg)) hupd2
    have h1 : EvalsToInTime (combTM hf hg).step
        ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg (b :: ys) zs⟩
        (some ⟨some (.fromTmp true), combInitσ hf hg, midStkIn hf hg ys (b :: zs)⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have h2 := ih (b :: zs)
    have ht := EvalsToInTime.trans (combTM hf hg).step 1 (ys.length + 1) _ _ _ h1 h2
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private noncomputable def condCompTime : Polynomial ℕ :=
  let lenPoly : Polynomial ℕ := Polynomial.X + Polynomial.C (maxPushBound hf.tm) * hf.time
  hf.time + Polynomial.C 3 + Polynomial.C 2 * lenPoly + hg.time.comp lenPoly

theorem tm2_cond_comp (hf : TM2ComputableInPolyTime id id f) (hg : TM2ComputableInPolyTime id id g) :
    Nonempty (TM2ComputableInPolyTime id id
      (fun s : List Bool =>
        match f s with
        | false :: rest => rest
        | true :: rest => g rest
        | [] => [])) := by
  let _ : DecidableEq (CombK hf hg) := combDecidableEq hf hg
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  refine ⟨{
    tm := combTM hf hg
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := condCompTime hf hg
    outputsFun := fun s => ?_
  }⟩
  have hrun1 := hf.outputsFun s
  simp only [id_eq] at hrun1
  have hinit1 : initList (combTM hf hg) (List.map hf.inputAlphabet.invFun s) =
      embedCfg1 hf hg (initList hf.tm (List.map hf.inputAlphabet.invFun s)) := by
    simp only [initList, embedCfg1, combTM]
    congr 1; funext k
    cases k with
    | none => erw [dif_neg ((Option.some_ne_none _).symm)]; rfl
    | some k =>
      cases k with
      | inl k =>
        dsimp only [embedStk1, CombΓ]
        by_cases hk : k = hf.tm.k₀
        · subst hk; erw [dif_pos rfl, dif_pos rfl]
        · have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inl hf.tm.k₀) := by
            intro h1; exact hk (Sum.inl.inj (Option.some.inj h1))
          erw [dif_neg hne, dif_neg hk]
      | inr k =>
        have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inl hf.tm.k₀) := by
          intro h1; cases Option.some.inj h1
        erw [dif_neg hne]; rfl
  have hphase1 : EvalsToInTime (combTM hf hg).step
      (initList (combTM hf hg) (List.map hf.inputAlphabet.invFun s))
      (some ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (f s) []⟩)
      (hf.time.eval s.length) := by
    rw [hinit1]
    have hsim := sim1_iter hf hg hrun1.steps _ _ hrun1.evals_in_steps
    have heq : embedCfg1 hf hg (haltList hf.tm (List.map hf.outputAlphabet.invFun (f s))) =
        ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (f s) []⟩ := by
      simp only [embedCfg1, haltList, combInitσ]
      congr 1; funext k
      cases k with
      | none => rfl
      | some k =>
        cases k with
        | inl k =>
          dsimp only [embedStk1, midStk1, CombΓ]
          by_cases hk : k = hf.tm.k₁
          · subst hk; rw [dif_pos rfl, dif_pos rfl]; rfl
          · rw [dif_neg hk, dif_neg hk]
        | inr k => rfl
    rw [heq] at hsim
    exact ⟨⟨hrun1.steps, hsim⟩, hrun1.steps_le_m⟩
  have hlenBound : (f s).length ≤
      (Polynomial.X + Polynomial.C (maxPushBound hf.tm) * hf.time).eval s.length := by
    have h := output_length_le_poly hf s
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Nat.mul_comm]
    exact h
  have htimeEq : (condCompTime hf hg).eval s.length =
      hf.time.eval s.length + 3 +
        2 * (Polynomial.X + Polynomial.C (maxPushBound hf.tm) * hf.time).eval s.length +
        hg.time.eval ((Polynomial.X + Polynomial.C (maxPushBound hf.tm) * hf.time).eval s.length) := by
    simp [condCompTime, Polynomial.eval_comp]
  cases hfs : f s with
  | nil =>
    rw [hfs] at hphase1
    have hdisp : EvalsToInTime (combTM hf hg).step
        ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg [] []⟩
        (some (haltList (combTM hf hg) (List.map hg.outputAlphabet.invFun []))) 1 := by
      have hstep : (combTM hf hg).step
          ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg [] []⟩ =
          some (haltList (combTM hf hg) (List.map hg.outputAlphabet.invFun [])) := by
        simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStk1_k1,
          List.map_nil, List.head?_nil, List.tail_nil, Option.map_none, Option.isNone_none, cond_true]
        have hupd := update_midStk1_k1 hf hg [] [] []
        simp only [List.map_nil] at hupd
        erw [hupd]
        congr 1
        simp only [haltList]
        congr 1; funext k
        cases k with
        | none => erw [dif_neg ((Option.some_ne_none _).symm)]; rfl
        | some k =>
          cases k with
          | inl k =>
            have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
              intro h1; cases Option.some.inj h1
            dsimp only [midStk1, CombΓ]
            erw [dif_neg hne]
            by_cases hk : k = hf.tm.k₁
            · subst hk; rw [dif_pos rfl]; rfl
            · rw [dif_neg hk]
          | inr k =>
            dsimp only [midStk1, CombΓ]
            by_cases hk : k = hg.tm.k₁
            · subst hk; erw [dif_pos rfl]; rfl
            · have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
                intro h1; exact hk (Sum.inr.inj (Option.some.inj h1))
              erw [dif_neg hne]
      exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have htot := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ hphase1 hdisp
    exact ⟨htot.toEvalsTo, by
      have := htot.steps_le_m
      simp only [id_eq] at *
      rw [htimeEq]; omega⟩
  | cons tag rest =>
    rw [hfs] at hphase1 hlenBound
    cases tag with
    | false =>
      have hdisp : EvalsToInTime (combTM hf hg).step
          ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (false :: rest) []⟩
          (some ⟨some (.toTmp false), combInitσ hf hg, midStk1 hf hg rest []⟩) 1 := by
        have hstep : (combTM hf hg).step
            ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (false :: rest) []⟩ =
            some ⟨some (.toTmp false), combInitσ hf hg, midStk1 hf hg rest []⟩ := by
          simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStk1_k1,
            List.map_cons, List.head?_cons, List.tail_cons, Option.map_some, Equiv.toFun_as_coe,
            Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.isNone_some, cond_false,
            Option.getD_some]
          exact congrArg (fun S => some (⟨some (.toTmp false), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg))
            (update_midStk1_k1 hf hg (false :: rest) rest [])
        exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
      have hloop1 := toTmp_loop hf hg false rest []
      have heqMid : midStk1 hf hg [] (rest.reverse ++ []) = midStkOut hf hg rest.reverse [] := by
        funext k
        cases k with
        | none => change rest.reverse ++ [] = rest.reverse; exact List.append_nil _
        | some k =>
          cases k with
          | inl k =>
            dsimp only [midStk1, midStkOut, CombΓ]
            by_cases hk : k = hf.tm.k₁
            · subst hk; rw [dif_pos rfl]; rfl
            · rw [dif_neg hk]
          | inr k =>
            dsimp only [midStk1, midStkOut, CombΓ]
            by_cases hk : k = hg.tm.k₁
            · subst hk; rw [dif_pos rfl]; rfl
            · rw [dif_neg hk]
      rw [heqMid] at hloop1
      have hloop2 := fromTmpFalse_loop hf hg rest.reverse []
      have heqHalt : (⟨none, combInitσ hf hg, midStkOut hf hg [] (rest.reverse.reverse ++ [])⟩ :
          (combTM hf hg).Cfg) =
          haltList (combTM hf hg) (List.map hg.outputAlphabet.invFun rest) := by
        simp only [haltList, combTM, List.reverse_reverse, List.append_nil]
        congr 1; funext k
        cases k with
        | none => erw [dif_neg ((Option.some_ne_none _).symm)]; rfl
        | some k =>
          cases k with
          | inl k =>
            have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
              intro h1; cases Option.some.inj h1
            dsimp only [midStkOut, CombΓ]
            erw [dif_neg hne]
          | inr k =>
            dsimp only [midStkOut, CombΓ]
            by_cases hk : k = hg.tm.k₁
            · subst hk; erw [dif_pos rfl, dif_pos rfl]; rfl
            · have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
                intro h1; exact hk (Sum.inr.inj (Option.some.inj h1))
              erw [dif_neg hk, dif_neg hne]
      rw [heqHalt] at hloop2
      have h12 := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ hphase1 hdisp
      have h123 := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ h12 hloop1
      have htot := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ h123 hloop2
      exact ⟨htot.toEvalsTo, by
        have := htot.steps_le_m
        simp only [List.length_reverse, List.length_cons, id_eq] at this hlenBound ⊢
        rw [htimeEq]; omega⟩
    | true =>
      have hdisp : EvalsToInTime (combTM hf hg).step
          ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (true :: rest) []⟩
          (some ⟨some (.toTmp true), combInitσ hf hg, midStk1 hf hg rest []⟩) 1 := by
        have hstep : (combTM hf hg).step
            ⟨some .dispatch, combInitσ hf hg, midStk1 hf hg (true :: rest) []⟩ =
            some ⟨some (.toTmp true), combInitσ hf hg, midStk1 hf hg rest []⟩ := by
          simp only [FinTM2.step, TM2.step, combTM, combProg, TM2.stepAux, midStk1_k1,
            List.map_cons, List.head?_cons, List.tail_cons, Option.map_some, Equiv.toFun_as_coe,
            Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.isNone_some, cond_false,
            Option.getD_some, cond_true]
          exact congrArg (fun S => some (⟨some (.toTmp true), combInitσ hf hg, S⟩ : (combTM hf hg).Cfg))
            (update_midStk1_k1 hf hg (true :: rest) rest [])
        exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
      have hloop1 := toTmp_loop hf hg true rest []
      have heqMid : midStk1 hf hg [] (rest.reverse ++ []) = midStkIn hf hg rest.reverse [] := by
        funext k
        cases k with
        | none => change rest.reverse ++ [] = rest.reverse; exact List.append_nil _
        | some k =>
          cases k with
          | inl k =>
            dsimp only [midStk1, midStkIn, CombΓ]
            by_cases hk : k = hf.tm.k₁
            · subst hk; rw [dif_pos rfl]; rfl
            · rw [dif_neg hk]
          | inr k =>
            dsimp only [midStk1, midStkIn, CombΓ]
            by_cases hk : k = hg.tm.k₀
            · subst hk; rw [dif_pos rfl]; rfl
            · rw [dif_neg hk]
      rw [heqMid] at hloop1
      have hloop2 := fromTmpTrue_loop hf hg rest.reverse []
      have heqInit2 : (⟨some (.run2 hg.tm.main), combInitσ hf hg,
            midStkIn hf hg [] (rest.reverse.reverse ++ [])⟩ : (combTM hf hg).Cfg) =
          embedCfg2 hf hg (initList hg.tm (List.map hg.inputAlphabet.invFun rest)) := by
        simp only [embedCfg2, initList, combInitσ, List.reverse_reverse, List.append_nil]
        congr 1; funext k
        cases k with
        | none => rfl
        | some k =>
          cases k with
          | inl k => rfl
          | inr k =>
            dsimp only [midStkIn, embedStk2, CombΓ]
            by_cases hk : k = hg.tm.k₀
            · subst hk; rw [dif_pos rfl, dif_pos rfl]; rfl
            · rw [dif_neg hk, dif_neg hk]
      rw [heqInit2] at hloop2
      have hrun2 := hg.outputsFun rest
      simp only [id_eq] at hrun2
      have hphase2 : EvalsToInTime (combTM hf hg).step
          (embedCfg2 hf hg (initList hg.tm (List.map hg.inputAlphabet.invFun rest)))
          (some (haltList (combTM hf hg) (List.map hg.outputAlphabet.invFun (g rest))))
          (hg.time.eval rest.length) := by
        have hsim := sim2_iter hf hg hrun2.steps _ _ hrun2.evals_in_steps
        have heqHalt2 : embedCfg2 hf hg (haltList hg.tm (List.map hg.outputAlphabet.invFun (g rest))) =
            haltList (combTM hf hg) (List.map hg.outputAlphabet.invFun (g rest)) := by
          simp only [embedCfg2, haltList, Option.map_none, combTM, combInitσ]
          congr 1; funext k
          cases k with
          | none => erw [dif_neg ((Option.some_ne_none _).symm)]; rfl
          | some k =>
            cases k with
            | inl k =>
              have hne : (some (Sum.inl k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
                intro h1; cases Option.some.inj h1
              dsimp only [embedStk2, CombΓ]
              erw [dif_neg hne]
            | inr k =>
              dsimp only [embedStk2, CombΓ]
              by_cases hk : k = hg.tm.k₁
              · subst hk; erw [dif_pos rfl, dif_pos rfl]
              · have hne : (some (Sum.inr k) : CombK hf hg) ≠ some (Sum.inr hg.tm.k₁) := by
                  intro h1; exact hk (Sum.inr.inj (Option.some.inj h1))
                erw [dif_neg hk, dif_neg hne]
        rw [heqHalt2] at hsim
        exact ⟨⟨hrun2.steps, hsim⟩, hrun2.steps_le_m⟩
      have h12 := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ hphase1 hdisp
      have h123 := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ h12 hloop1
      have h1234 := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ h123 hloop2
      have htot := EvalsToInTime.trans (combTM hf hg).step _ _ _ _ _ h1234 hphase2
      have hgMono : hg.time.eval rest.length ≤
          hg.time.eval ((Polynomial.X + Polynomial.C (maxPushBound hf.tm) * hf.time).eval s.length) :=
        poly_mono hg.time (by simp only [List.length_cons] at hlenBound; omega)
      exact ⟨htot.toEvalsTo, by
        have := htot.steps_le_m
        simp only [List.length_reverse, List.length_cons, id_eq] at this hlenBound ⊢
        rw [htimeEq]; omega⟩

end BuildMachine

end TM2CondComp

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

def H1 : Prop :=
  ∃ h4 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id h4) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      4 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (m = 4 ∧ ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        h4 (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (5 ≤ m ∧ h4 (encode A) = true :: encode A)

def H2 : Prop :=
  ∃ f1 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f1) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let d1 : Fin m → Fin (m - 1) → Fin m := fun k i =>
        if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      5 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (∀ i j : Fin m, A i j = true →
        ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i : Fin m,
        ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k : Fin m, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
      (∃ r c : Fin m,
        matchings (fun i j => A (d1 r i) (d1 c j)) = 1 ∧
        f1 (encode A) = false :: encode (fun (i j : Fin (m + 1)) =>
          if hi : i.1 < m then
            if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else decide (i.1 = r.1)
          else if _ : j.1 < m then decide (j.1 = c.1) else true)) ∨
      ((∀ r c : Fin m, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) ∧
        f1 (encode A) = true :: encode A)

def H3 : Prop :=
  ∃ f2 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f2) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m :=
        if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      let d2 (a b : Fin m) (i : Fin (m - 2)) : Fin m :=
        if _ : i.1 < min a.1 b.1 then ⟨i.1, by omega⟩
        else if _ : i.1 + 1 < max a.1 b.1 then ⟨i.1 + 1, by omega⟩
        else ⟨i.1 + 2, by omega⟩
      let R (r1 r2 c cp : Fin m) : Prop :=
        r1 ≠ r2 ∧ c ≠ cp ∧ A r2 cp = true ∧ A r2 c = true ∧ A r1 c = false ∧
        (∀ j, j ≠ c → j ≠ cp → A r2 j = A r1 j) ∧
        matchings (fun i j => A (d2 r1 r2 i) (d2 c cp j)) = 1
      let C (r rp c1 c2 : Fin m) : Prop :=
        c1 ≠ c2 ∧ r ≠ rp ∧ A rp c2 = true ∧ A r c2 = true ∧ A r c1 = false ∧
        (∀ i, i ≠ r → i ≠ rp → A i c2 = A i c1) ∧
        matchings (fun i j => A (d2 r rp i) (d2 c1 c2 j)) = 1
      let g (dr dc ar ac i j : Fin (m + 1)) : Bool :=
        if hi : i.1 < m then
          if hj : j.1 < m then
            if i.1 = dr.1 ∧ j.1 = dc.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (i.1 = ar.1)
        else if _ : j.1 < m then decide (j.1 = ac.1) else true
      5 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
      (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
      (∃ r1 r2 c cp, R r1 r2 c cp ∧ f2 (encode A) = false :: encode (g r2.castSucc cp.castSucc r1.castSucc cp.castSucc)) ∨
      (∃ r rp c1 c2, C r rp c1 c2 ∧ f2 (encode A) = false :: encode (g rp.castSucc c2.castSucc rp.castSucc c1.castSucc)) ∨
      ((∀ r1 r2 c cp, ¬ R r1 r2 c cp) ∧ (∀ r rp c1 c2, ¬ C r rp c1 c2) ∧ f2 (encode A) = true :: encode A)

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
      5 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
      (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
      (∀ r1 r2 c cp, ¬ (r1 ≠ r2 ∧ c ≠ cp ∧ A r2 cp = true ∧ A r2 c = true ∧ A r1 c = false ∧
        (∀ j, j ≠ c → j ≠ cp → A r2 j = A r1 j) ∧
        matchings (fun i j => A (d2 r1 r2 i) (d2 c cp j)) = 1)) →
      (∀ r rp c1 c2, ¬ (c1 ≠ c2 ∧ r ≠ rp ∧ A rp c2 = true ∧ A r c2 = true ∧ A r c1 = false ∧
        (∀ i, i ≠ r → i ≠ rp → A i c2 = A i c1) ∧
        matchings (fun i j => A (d2 r rp i) (d2 c1 c2 j)) = 1)) →
      ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        step (encode A) = encode B ∧ matchings B = matchings A + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1.H2 := by
  rintro ⟨h4, ⟨hh4_tm⟩, hh4_spec⟩ ⟨f1, ⟨hf1_tm⟩, hf1_spec⟩
    ⟨f2, ⟨hf2_tm⟩, hf2_spec⟩ ⟨step, ⟨hstep_tm⟩, hstep_spec⟩
  have ⟨h34_tm⟩ := tm2_cond_comp hf2_tm hstep_tm
  have ⟨h234_tm⟩ := tm2_cond_comp hf1_tm h34_tm
  have hfull_tm := tm2_cond_comp hh4_tm h234_tm
  refine ⟨condComp h4 (condComp f1 (condComp f2 step)), hfull_tm, ?_⟩
  intro m A hm4 hdiag hm2 hcov hmove hmin
  rcases hh4_spec m A hm4 hdiag hm2 with
    ⟨_, l', r', B, hh4_eq, hmB⟩ | ⟨hm5, hh4_eq⟩
  · refine ⟨l', r', B, ?_, hmB⟩
    simp [condComp, hh4_eq]
  · rcases hf1_spec m A hm5 hdiag hm2 hcov hmove hmin with
      ⟨r, c, hunit, hf1_eq⟩ | ⟨hno1, hf1_eq⟩
    · refine ⟨m + 1, m + 1, addVertexGadget A r c, ?_, ?_⟩
      · simp only [condComp, hh4_eq, hf1_eq]; rfl
      · rw [matchings_addVertexGadget A r c]
        exact congrArg (matchings A + ·) hunit
    · rcases hf2_spec m A hm5 hdiag hm2 hcov hmove hmin hno1 with
        ⟨r1, r2, c, cp, ⟨hr, hc, h2cp, h2c, h1c, heq, hunit⟩, hf2_eq⟩ |
        ⟨r, rp, c1, c2, ⟨hc, hr, hrpc2, hrc2, hrc1, heq, hunit⟩, hf2_eq⟩ |
        ⟨hnorow, hnocol, hf2_eq⟩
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
          simp only [condComp, hh4_eq, hf1_eq, hf2_eq]
        · rw [matchings_rowDiffGadget A hr hc h2cp h2c h1c heq]
          exact congrArg (matchings A + ·) hunit
      · refine ⟨m + 1, m + 1, colDiffGadget A rp c1 c2, ?_, ?_⟩
        · have hmat : colDiffGadget A rp c1 c2 =
              (fun (i j : Fin (m + 1)) =>
                if hi : i.1 < m then
                  if hj : j.1 < m then
                    if i.1 = rp.castSucc.1 ∧ j.1 = c2.castSucc.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                  else decide (i.1 = rp.castSucc.1)
                else if _ : j.1 < m then decide (j.1 = c1.castSucc.1) else true) := by
            rw [colDiffGadget_eq_inline]
            funext i j
            simp [Fin.ext_iff]
          rw [hmat]
          simp only [condComp, hh4_eq, hf1_eq, hf2_eq]
        · rw [matchings_colDiffGadget A hc hr hrpc2 hrc2 hrc1 heq]
          exact congrArg (matchings A + ·) hunit
      · obtain ⟨l', r', B, hstep_eq, hmB⟩ :=
          hstep_spec m A hm5 hdiag hm2 hcov hmove hmin hno1 hnorow hnocol
        refine ⟨l', r', B, ?_, hmB⟩
        simp only [condComp, hh4_eq, hf1_eq, hf2_eq, hstep_eq]

end OMA.R_mo_403860_R1_H2_R1_H2_R1
