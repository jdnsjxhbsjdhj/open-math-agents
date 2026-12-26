-- Credit: @longvvy
import OMAReductions.R_Erdos128_erdos_128_R2_H3_R6

/-!
# Proof of `Erdos128.erdos_128.R2.H3.R6.H1`

We use the 52-element automorphism group of the 13-vertex Ramsey circulant `C₁₃(±4, ±6)` to
reduce to the fundamental cone `K` minimizing the linear arc-gradient form `g₀`, split `K` into
four subcases (`K₅⁻`, `K₅⁺`, `K₆`, `K₇`), and verify exact rational Krivine LP certificates over
the 13 nonnegativity, 39 four-independent-set, and 51 symmetry inequalities.
-/

namespace Erdos128R6H1

open Finset

private inductive DTree (α : Type) where
  | nil : DTree α
  | one : α → DTree α
  | bin : DTree α → DTree α → DTree α

private def DTree.all {α : Type} (p : α → Bool) : DTree α → Bool
  | .nil => true
  | .one x => p x
  | .bin l r => l.all p && r.all p

private def DTree.sumZ {α : Type} (f : α → ℤ) : DTree α → ℤ
  | .nil => 0
  | .one x => f x
  | .bin l r => l.sumZ f + r.sumZ f

private def DTree.sumR {α : Type} (f : α → ℝ) : DTree α → ℝ
  | .nil => 0
  | .one x => f x
  | .bin l r => l.sumR f + r.sumR f

private lemma DTree.sumZ_cast {α : Type} (f : α → ℤ) :
    ∀ (t : DTree α), (t.sumZ f : ℝ) = t.sumR (fun x => (f x : ℝ))
  | .nil => by simp [DTree.sumZ, DTree.sumR]
  | .one _ => rfl
  | .bin l r => by simp [DTree.sumZ, DTree.sumR, sumZ_cast f l, sumZ_cast f r]

private lemma DTree.sumR_mul_right {α : Type} (f : α → ℝ) (c : ℝ) :
    ∀ (t : DTree α), t.sumR f * c = t.sumR (fun x => f x * c)
  | .nil => by simp [DTree.sumR]
  | .one _ => rfl
  | .bin l r => by simp [DTree.sumR, add_mul, sumR_mul_right f c l, sumR_mul_right f c r]

private lemma DTree.sumR_nonneg {α : Type} (p : α → Bool) (f : α → ℝ) :
    ∀ (t : DTree α), t.all p = true → (∀ x, p x = true → 0 ≤ f x) → 0 ≤ t.sumR f
  | .nil, _, _ => by simp [DTree.sumR]
  | .one x, h, hf => hf x h
  | .bin l r, h, hf => by
    simp only [DTree.all, Bool.and_eq_true] at h
    exact add_nonneg (sumR_nonneg p f l h.1 hf) (sumR_nonneg p f r h.2 hf)

private lemma DTree.sum_finset_comm {α ι : Type} (s : Finset ι) (f : α → ι → ℝ) :
    ∀ (t : DTree α), (∑ i ∈ s, t.sumR (fun x => f x i)) = t.sumR (fun x => ∑ i ∈ s, f x i)
  | .nil => by simp [DTree.sumR]
  | .one _ => rfl
  | .bin l r => by
    simp [DTree.sumR, Finset.sum_add_distrib, sum_finset_comm s f l, sum_finset_comm s f r]

private def all13 (p : Fin 13 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9 && p 10 && p 11 && p 12

private lemma all13_eq_true (p : Fin 13 → Bool) (h : all13 p = true) (i : Fin 13) : p i = true := by
  fin_cases i <;> simp_all [all13]

private def sum13Z (f : Fin 13 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12

private lemma sum13Z_eq (f : Fin 13 → ℤ) : sum13Z f = ∑ i : Fin 13, f i := by
  simp only [sum13Z, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private def adjBool (i j : Fin 13) : Bool :=
  let d := (i.val + 13 - j.val) % 13
  d == 4 || d == 6 || d == 7 || d == 9

private lemma adjBool_eq_true (i j : Fin 13) :
    adjBool i j = true ↔ ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) := by
  simp [adjBool, or_assoc]

private def stepVal (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => 1
  | 1 => 5
  | 2 => 12
  | _ => 8

private def autPerm (st : Fin 13) (k : Fin 4) (i : Fin 13) : Fin 13 :=
  ⟨(st.val + stepVal k * i.val) % 13, Nat.mod_lt _ (by omega)⟩

private def autInv (st : Fin 13) (k : Fin 4) (j : Fin 13) : Fin 13 :=
  let k' : Fin 4 := ⟨(4 - k.val) % 4, Nat.mod_lt _ (by omega)⟩
  let s' := stepVal k'
  ⟨(s' * (j.val + 13 - st.val)) % 13, Nat.mod_lt _ (by omega)⟩

private lemma autPerm_inv_left : ∀ (st : Fin 13) (k : Fin 4) (i : Fin 13),
    autInv st k (autPerm st k i) = i := by decide

private lemma autPerm_inv_right : ∀ (st : Fin 13) (k : Fin 4) (j : Fin 13),
    autPerm st k (autInv st k j) = j := by decide

private lemma autPerm_adj : ∀ (st : Fin 13) (k : Fin 4) (i j : Fin 13),
    adjBool (autPerm st k i) (autPerm st k j) = adjBool i j := by decide

private def autEquiv (st : Fin 13) (k : Fin 4) : Fin 13 ≃ Fin 13 where
  toFun := autPerm st k
  invFun := autInv st k
  left_inv := autPerm_inv_left st k
  right_inv := autPerm_inv_right st k

private def autComp (p1 p2 : Fin 13 × Fin 4) : Fin 13 × Fin 4 :=
  (⟨(p1.1.val + stepVal p1.2 * p2.1.val) % 13, Nat.mod_lt _ (by omega)⟩,
   ⟨(p1.2.val + p2.2.val) % 4, Nat.mod_lt _ (by omega)⟩)

private lemma stepVal_mul_modEq : ∀ (k1 k2 : Fin 4),
    stepVal k1 * stepVal k2 ≡
      stepVal ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by omega)⟩ [MOD 13] := by
  decide

private lemma autPerm_comp (p1 p2 : Fin 13 × Fin 4) (i : Fin 13) :
    autPerm p1.1 p1.2 (autPerm p2.1 p2.2 i) = autPerm (autComp p1 p2).1 (autComp p1 p2).2 i := by
  apply Fin.ext
  dsimp only [autPerm, autComp]
  have hm := stepVal_mul_modEq p1.2 p2.2
  change _ ≡ _ [MOD 13]
  have h1 : p1.1.val + stepVal p1.2 * ((p2.1.val + stepVal p2.2 * i.val) % 13) ≡
      p1.1.val + stepVal p1.2 * (p2.1.val + stepVal p2.2 * i.val) [MOD 13] :=
    Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
  have h2 : p1.1.val + stepVal p1.2 * (p2.1.val + stepVal p2.2 * i.val) =
      (p1.1.val + stepVal p1.2 * p2.1.val) + (stepVal p1.2 * stepVal p2.2) * i.val := by ring
  have h3 : (p1.1.val + stepVal p1.2 * p2.1.val) + (stepVal p1.2 * stepVal p2.2) * i.val ≡
      (p1.1.val + stepVal p1.2 * p2.1.val) % 13 +
        stepVal ⟨(p1.2.val + p2.2.val) % 4, Nat.mod_lt _ (by omega)⟩ * i.val [MOD 13] :=
    Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.ModEq.mul_right _ hm)
  exact h1.trans (h2 ▸ h3)

private def g0 (i : Fin 13) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => -12
  | 2 => -25
  | 3 => -38
  | 4 => -12
  | 5 => -12
  | _ => 14

private def ind4At : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0,1,2,3)
  | 1 => (0,1,2,12)
  | 2 => (0,1,3,11)
  | 3 => (0,1,11,12)
  | 4 => (0,2,3,5)
  | 5 => (0,2,5,10)
  | 6 => (0,2,10,12)
  | 7 => (0,3,5,8)
  | 8 => (0,3,8,11)
  | 9 => (0,5,8,10)
  | 10 => (0,8,10,11)
  | 11 => (0,10,11,12)
  | 12 => (1,2,3,4)
  | 13 => (1,2,4,12)
  | 14 => (1,3,4,6)
  | 15 => (1,3,6,11)
  | 16 => (1,4,6,9)
  | 17 => (1,4,9,12)
  | 18 => (1,6,9,11)
  | 19 => (1,9,11,12)
  | 20 => (2,3,4,5)
  | 21 => (2,4,5,7)
  | 22 => (2,4,7,12)
  | 23 => (2,5,7,10)
  | 24 => (2,7,10,12)
  | 25 => (3,4,5,6)
  | 26 => (3,5,6,8)
  | 27 => (3,6,8,11)
  | 28 => (4,5,6,7)
  | 29 => (4,6,7,9)
  | 30 => (4,7,9,12)
  | 31 => (5,6,7,8)
  | 32 => (5,7,8,10)
  | 33 => (6,7,8,9)
  | 34 => (6,8,9,11)
  | 35 => (7,8,9,10)
  | 36 => (7,9,10,12)
  | 37 => (8,9,10,11)
  | 38 => (9,10,11,12)
  | _ => (0, 0, 0, 0)

private def ind4Set (k : ℕ) : Finset (Fin 13) :=
  let q := ind4At k
  Finset.univ.filter fun i => i.val = q.1 ∨ i.val = q.2.1 ∨ i.val = q.2.2.1 ∨ i.val = q.2.2.2

private def adjNat (a b : ℕ) : Bool :=
  let d := (a + 13 - b) % 13
  d == 4 || d == 6 || d == 7 || d == 9

private def ind4OneOk (k : ℕ) : Bool :=
  let q := ind4At k
  !adjNat q.1 q.2.1 && !adjNat q.1 q.2.2.1 && !adjNat q.1 q.2.2.2 &&
  !adjNat q.2.1 q.2.2.1 && !adjNat q.2.1 q.2.2.2 && !adjNat q.2.2.1 q.2.2.2 &&
  !adjNat q.2.1 q.1 && !adjNat q.2.2.1 q.1 && !adjNat q.2.2.2 q.1 &&
  !adjNat q.2.2.1 q.2.1 && !adjNat q.2.2.2 q.2.1 && !adjNat q.2.2.2 q.2.2.1

private lemma ind4AllOk : ∀ k : Fin 39, ind4OneOk k.val = true := by decide

private lemma adjNat_self (a : ℕ) : adjNat a a = false := by
  simp [adjNat]

private lemma ind4_is_indep (k : ℕ) (hk : k < 39)
    (i : Fin 13) (hi : i ∈ ind4Set k) (j : Fin 13) (hj : j ∈ ind4Set k) :
    ¬ ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) := by
  have hok := ind4AllOk ⟨k, hk⟩
  simp only [ind4OneOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  simp only [ind4Set, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [← adjBool_eq_true]
  change ¬ adjNat i.val j.val = true
  rcases hi with h1 | h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2 | h2 <;>
    simp [h1, h2, adjNat_self, hok]

private def autoAt : ℕ → Fin 13 × Fin 4
  | 0 => (⟨1, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨2, by omega⟩, ⟨0, by omega⟩)
  | 2 => (⟨3, by omega⟩, ⟨0, by omega⟩)
  | 3 => (⟨4, by omega⟩, ⟨0, by omega⟩)
  | 4 => (⟨5, by omega⟩, ⟨0, by omega⟩)
  | 5 => (⟨6, by omega⟩, ⟨0, by omega⟩)
  | 6 => (⟨7, by omega⟩, ⟨0, by omega⟩)
  | 7 => (⟨8, by omega⟩, ⟨0, by omega⟩)
  | 8 => (⟨9, by omega⟩, ⟨0, by omega⟩)
  | 9 => (⟨10, by omega⟩, ⟨0, by omega⟩)
  | 10 => (⟨11, by omega⟩, ⟨0, by omega⟩)
  | 11 => (⟨12, by omega⟩, ⟨0, by omega⟩)
  | 12 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | 13 => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | 14 => (⟨2, by omega⟩, ⟨2, by omega⟩)
  | 15 => (⟨3, by omega⟩, ⟨2, by omega⟩)
  | 16 => (⟨4, by omega⟩, ⟨2, by omega⟩)
  | 17 => (⟨5, by omega⟩, ⟨2, by omega⟩)
  | 18 => (⟨6, by omega⟩, ⟨2, by omega⟩)
  | 19 => (⟨7, by omega⟩, ⟨2, by omega⟩)
  | 20 => (⟨8, by omega⟩, ⟨2, by omega⟩)
  | 21 => (⟨9, by omega⟩, ⟨2, by omega⟩)
  | 22 => (⟨10, by omega⟩, ⟨2, by omega⟩)
  | 23 => (⟨11, by omega⟩, ⟨2, by omega⟩)
  | 24 => (⟨12, by omega⟩, ⟨2, by omega⟩)
  | 25 => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | 26 => (⟨1, by omega⟩, ⟨1, by omega⟩)
  | 27 => (⟨2, by omega⟩, ⟨1, by omega⟩)
  | 28 => (⟨3, by omega⟩, ⟨1, by omega⟩)
  | 29 => (⟨4, by omega⟩, ⟨1, by omega⟩)
  | 30 => (⟨5, by omega⟩, ⟨1, by omega⟩)
  | 31 => (⟨6, by omega⟩, ⟨1, by omega⟩)
  | 32 => (⟨7, by omega⟩, ⟨1, by omega⟩)
  | 33 => (⟨8, by omega⟩, ⟨1, by omega⟩)
  | 34 => (⟨9, by omega⟩, ⟨1, by omega⟩)
  | 35 => (⟨10, by omega⟩, ⟨1, by omega⟩)
  | 36 => (⟨11, by omega⟩, ⟨1, by omega⟩)
  | 37 => (⟨12, by omega⟩, ⟨1, by omega⟩)
  | 38 => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | 39 => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | 40 => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 41 => (⟨3, by omega⟩, ⟨3, by omega⟩)
  | 42 => (⟨4, by omega⟩, ⟨3, by omega⟩)
  | 43 => (⟨5, by omega⟩, ⟨3, by omega⟩)
  | 44 => (⟨6, by omega⟩, ⟨3, by omega⟩)
  | 45 => (⟨7, by omega⟩, ⟨3, by omega⟩)
  | 46 => (⟨8, by omega⟩, ⟨3, by omega⟩)
  | 47 => (⟨9, by omega⟩, ⟨3, by omega⟩)
  | 48 => (⟨10, by omega⟩, ⟨3, by omega⟩)
  | 49 => (⟨11, by omega⟩, ⟨3, by omega⟩)
  | 50 => (⟨12, by omega⟩, ⟨3, by omega⟩)
  | _ => (0, 0)

private def Lvec (r : ℕ) (i : Fin 13) : ℤ :=
  if r < 13 then
    if i.val = r then 1 else 0
  else if r < 52 then
    let q := ind4At (r - 13)
    if i.val = q.1 ∨ i.val = q.2.1 ∨ i.val = q.2.2.1 ∨ i.val = q.2.2.2 then -2 else 1
  else if r < 103 then
    let p := autoAt (r - 52)
    g0 (autInv p.1 p.2 i) - g0 i
  else if r = 103 then
    if i.val < 5 then -1 else 1
  else if r = 104 then
    if i.val < 6 then 1 else -1
  else if r = 105 then
    if i.val < 6 then -1 else 1
  else if r = 106 then
    if i.val < 7 then 1 else -1
  else if r = 107 then
    if i.val < 7 then -1 else 1
  else if r = 108 then
    if i.val < 8 then 1 else -1
  else if r = 109 then
    if i.val = 1 ∨ i.val = 5 then 7 else -2
  else if r = 110 then
    if i.val = 1 ∨ i.val = 5 then -7 else 2
  else 0

private lemma Lvec_103 (i : Fin 13) : Lvec 103 i = if i.val < 5 then -1 else 1 := rfl
private lemma Lvec_104 (i : Fin 13) : Lvec 104 i = if i.val < 6 then 1 else -1 := rfl
private lemma Lvec_105 (i : Fin 13) : Lvec 105 i = if i.val < 6 then -1 else 1 := rfl
private lemma Lvec_106 (i : Fin 13) : Lvec 106 i = if i.val < 7 then 1 else -1 := rfl
private lemma Lvec_107 (i : Fin 13) : Lvec 107 i = if i.val < 7 then -1 else 1 := rfl
private lemma Lvec_108 (i : Fin 13) : Lvec 108 i = if i.val < 8 then 1 else -1 := rfl
private lemma Lvec_109 (i : Fin 13) : Lvec 109 i = if i.val = 1 ∨ i.val = 5 then 7 else -2 := rfl
private lemma Lvec_110 (i : Fin 13) : Lvec 110 i = if i.val = 1 ∨ i.val = 5 then -7 else 2 := rfl

private def Lform (r : ℕ) (w : Fin 13 → ℝ) : ℝ :=
  ∑ i : Fin 13, (Lvec r i : ℝ) * w i

private lemma Lform_base_nonneg (w : Fin 13 → ℝ)
    (hw0 : ∀ i, 0 ≤ w i)
    (hwind : ∀ I : Finset (Fin 13),
      (∀ i ∈ I, ∀ j ∈ I, ¬ ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ))) →
      3 * (∑ i ∈ I, w i) ≤ ∑ j, w j)
    (hwsym : ∀ (st : Fin 13) (k : Fin 4),
      ∑ i : Fin 13, (g0 i : ℝ) * w i ≤ ∑ i : Fin 13, (g0 i : ℝ) * w (autPerm st k i))
    (r : ℕ) (hr : r < 103) :
    0 ≤ Lform r w := by
  unfold Lform Lvec
  by_cases h1 : r < 13
  · simp only [h1, ↓reduceIte]
    have hsum : (∑ i : Fin 13, ((if i.val = r then (1 : ℤ) else 0 : ℤ) : ℝ) * w i) =
        w ⟨r, h1⟩ := by
      rw [Finset.sum_eq_single ⟨r, h1⟩]
      · simp
      · intro i _ hne
        have : i.val ≠ r := fun h => hne (Fin.ext h)
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum]; exact hw0 _
  · by_cases h2 : r < 52
    · simp only [h1, h2, ↓reduceIte]
      have hI := hwind (ind4Set (r - 13)) (ind4_is_indep (r - 13) (by omega))
      set q := ind4At (r - 13)
      have hrew : (∑ i : Fin 13,
          ((if i.val = q.1 ∨ i.val = q.2.1 ∨ i.val = q.2.2.1 ∨ i.val = q.2.2.2
            then (-2 : ℤ) else 1 : ℤ) : ℝ) * w i) =
          (∑ j : Fin 13, w j) - 3 * (∑ i ∈ ind4Set (r - 13), w i) := by
        have hsub : ∑ i ∈ ind4Set (r - 13), w i =
            ∑ i : Fin 13, if i.val = q.1 ∨ i.val = q.2.1 ∨ i.val = q.2.2.1 ∨ i.val = q.2.2.2
              then w i else 0 := by
          rw [ind4Set, Finset.sum_filter]
        rw [hsub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> push_cast <;> ring
      rw [hrew]; linarith
    · simp only [h1, h2, hr, ↓reduceIte]
      set p := autoAt (r - 52)
      have hchg : (∑ i : Fin 13, (g0 (autInv p.1 p.2 i) : ℝ) * w i) =
          ∑ i : Fin 13, (g0 i : ℝ) * w (autPerm p.1 p.2 i) := by
        refine Fintype.sum_equiv (autEquiv p.1 p.2).symm _ _ fun i => ?_
        simp [autEquiv, autPerm_inv_right]
      have hrew : (∑ i : Fin 13, ((g0 (autInv p.1 p.2 i) - g0 i : ℤ) : ℝ) * w i) =
          (∑ i : Fin 13, (g0 (autInv p.1 p.2 i) : ℝ) * w i) - ∑ i : Fin 13, (g0 i : ℝ) * w i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; push_cast; ring
      rw [hrew, hchg]
      linarith [hwsym p.1 p.2]

-- Generic linear certificate engine (pure `BEq ℤ` + `DTree`, verified by `rfl`!)
private def linCheck (D : ℕ) (target : Fin 13 → ℤ) (terms : DTree (ℕ × ℕ)) : Bool :=
  all13 fun i =>
    ((D : ℤ) * target i) == terms.sumZ (fun t => (t.2 : ℤ) * Lvec t.1 i)

private lemma lin_nonneg_of_cert (D : ℕ) (hD : 0 < D) (target : Fin 13 → ℤ)
    (terms : DTree (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (w : Fin 13 → ℝ)
    (hcheck : linCheck D target terms = true)
    (hall : terms.all p = true)
    (hpos : ∀ t, p t = true → 0 ≤ Lform t.1 w) :
    0 ≤ ∑ i : Fin 13, (target i : ℝ) * w i := by
  have heq : ∀ i : Fin 13, (D : ℤ) * target i = terms.sumZ (fun t => (t.2 : ℤ) * Lvec t.1 i) :=
    fun i => beq_iff_eq.mp (all13_eq_true _ hcheck i)
  have hsum_eq : (D : ℝ) * (∑ i : Fin 13, (target i : ℝ) * w i) =
      terms.sumR (fun t => (t.2 : ℝ) * Lform t.1 w) := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : Fin 13, (D : ℝ) * ((target i : ℝ) * w i) =
        terms.sumR (fun t => (t.2 : ℝ) * ((Lvec t.1 i : ℝ) * w i)) := by
      intro i
      have hi : ((D : ℤ) * target i : ℝ) =
          (terms.sumZ (fun t => (t.2 : ℤ) * Lvec t.1 i) : ℝ) := by exact_mod_cast heq i
      have hmul : (D : ℝ) * ((target i : ℝ) * w i) = ((D : ℤ) * target i : ℝ) * w i := by
        push_cast; ring
      rw [hmul, hi, DTree.sumZ_cast, DTree.sumR_mul_right]
      congr 1; funext t; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, DTree.sum_finset_comm]
    congr 1; funext t; rw [Lform, Finset.mul_sum]
  have hrhs : 0 ≤ terms.sumR (fun t => (t.2 : ℝ) * Lform t.1 w) :=
    DTree.sumR_nonneg p _ terms hall fun t ht => mul_nonneg (Nat.cast_nonneg _) (hpos t ht)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  nlinarith

-- Generic Krivine quadratic certificate engine (pure `BEq ℤ` + `DTree`, verified by `rfl`!)
private def quadCheckRow (D : ℕ) (Q : Fin 13 → Fin 13 → ℤ) (terms : DTree (ℕ × ℕ × ℕ)) (i : Fin 13) : Bool :=
  all13 fun j =>
    ((D : ℤ) * (Q i j + Q j i)) ==
      terms.sumZ (fun t => (t.2.2 : ℤ) * (Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i))

private def quadCheck (D : ℕ) (Q : Fin 13 → Fin 13 → ℤ) (terms : DTree (ℕ × ℕ × ℕ)) : Bool :=
  all13 (quadCheckRow D Q terms)

private lemma quad_nonneg_of_cert (D : ℕ) (hD : 0 < D) (Q : Fin 13 → Fin 13 → ℤ)
    (terms : DTree (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → Bool) (w : Fin 13 → ℝ)
    (hcheck : quadCheck D Q terms = true)
    (hall : terms.all p = true)
    (hpos : ∀ t, p t = true → 0 ≤ Lform t.1 w ∧ 0 ≤ Lform t.2.1 w) :
    0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j := by
  have heq : ∀ i j : Fin 13, (D : ℤ) * (Q i j + Q j i) =
      terms.sumZ (fun t => (t.2.2 : ℤ) * (Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i)) :=
    fun i j => beq_iff_eq.mp (all13_eq_true _ (all13_eq_true _ hcheck i) j)
  have hsymQ : (∑ i : Fin 13, ∑ j : Fin 13, ((Q i j + Q j i : ℤ) : ℝ) * w i * w j) =
      2 * ∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j := by
    have hswap : (∑ i : Fin 13, ∑ j : Fin 13, (Q j i : ℝ) * w i * w j) =
        ∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    calc (∑ i : Fin 13, ∑ j : Fin 13, ((Q i j + Q j i : ℤ) : ℝ) * w i * w j)
        = (∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j) +
          (∑ i : Fin 13, ∑ j : Fin 13, (Q j i : ℝ) * w i * w j) := by
            simp_rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; push_cast; ring
      _ = 2 * ∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j := by rw [hswap]; ring
  have hterm : ∀ r s : ℕ,
      (∑ i : Fin 13, ∑ j : Fin 13, ((Lvec r i * Lvec s j + Lvec r j * Lvec s i : ℤ) : ℝ) * w i * w j) =
      2 * (Lform r w * Lform s w) := by
    intro r s
    have hprod1 : (∑ i : Fin 13, ∑ j : Fin 13, (Lvec r i : ℝ) * (Lvec s j : ℝ) * w i * w j) =
        Lform r w * Lform s w := by
      unfold Lform
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hprod2 : (∑ i : Fin 13, ∑ j : Fin 13, (Lvec r j : ℝ) * (Lvec s i : ℝ) * w i * w j) =
        Lform r w * Lform s w := by
      rw [Finset.sum_comm, ← hprod1]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    calc (∑ i : Fin 13, ∑ j : Fin 13, ((Lvec r i * Lvec s j + Lvec r j * Lvec s i : ℤ) : ℝ) * w i * w j)
        = (∑ i : Fin 13, ∑ j : Fin 13, (Lvec r i : ℝ) * (Lvec s j : ℝ) * w i * w j) +
          (∑ i : Fin 13, ∑ j : Fin 13, (Lvec r j : ℝ) * (Lvec s i : ℝ) * w i * w j) := by
            simp_rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; push_cast; ring
      _ = 2 * (Lform r w * Lform s w) := by rw [hprod1, hprod2]; ring
  have hmain : (D : ℝ) * (2 * ∑ i : Fin 13, ∑ j : Fin 13, (Q i j : ℝ) * w i * w j) =
      terms.sumR (fun t => 2 * ((t.2.2 : ℝ) * (Lform t.1 w * Lform t.2.1 w))) := by
    rw [← hsymQ, Finset.mul_sum]
    have h1 : ∀ i j : Fin 13,
        (D : ℝ) * (((Q i j + Q j i : ℤ) : ℝ) * w i * w j) =
        terms.sumR (fun t => (t.2.2 : ℝ) *
          (((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j)) := by
      intro i j
      have hij : ((D : ℤ) * (Q i j + Q j i) : ℝ) =
          (terms.sumZ (fun t => (t.2.2 : ℤ) *
            (Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i)) : ℝ) := by exact_mod_cast heq i j
      have hmul : (D : ℝ) * (((Q i j + Q j i : ℤ) : ℝ) * w i * w j) =
          ((D : ℤ) * (Q i j + Q j i) : ℝ) * (w i * w j) := by push_cast; ring
      rw [hmul, hij, DTree.sumZ_cast, DTree.sumR_mul_right]
      congr 1; funext t; push_cast; ring
    have h2 : (∑ i : Fin 13, (D : ℝ) * ∑ j : Fin 13, ((Q i j + Q j i : ℤ) : ℝ) * w i * w j) =
        ∑ i : Fin 13, ∑ j : Fin 13, terms.sumR (fun t => (t.2.2 : ℝ) *
          (((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => h1 i j
    rw [h2]
    have h3 : (∑ i : Fin 13, ∑ j : Fin 13, terms.sumR (fun t => (t.2.2 : ℝ) *
          (((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j))) =
        terms.sumR (fun t => ∑ i : Fin 13, ∑ j : Fin 13, (t.2.2 : ℝ) *
          (((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j)) := by
      simp_rw [DTree.sum_finset_comm]
    rw [h3]
    congr 1; funext t
    have hpull : (∑ i : Fin 13, ∑ j : Fin 13, (t.2.2 : ℝ) *
        (((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j)) =
        (t.2.2 : ℝ) * ∑ i : Fin 13, ∑ j : Fin 13,
          ((Lvec t.1 i * Lvec t.2.1 j + Lvec t.1 j * Lvec t.2.1 i : ℤ) : ℝ) * w i * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    rw [hpull, hterm]; ring
  have hrhs : 0 ≤ terms.sumR (fun t => 2 * ((t.2.2 : ℝ) * (Lform t.1 w * Lform t.2.1 w))) :=
    DTree.sumR_nonneg p _ terms hall fun t ht => by
      obtain ⟨h1, h2⟩ := hpos t ht
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h1 h2))
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  nlinarith

-- Linear & quadratic form builders for an arc with full set `full` and partial vertex `p`
private def M2Entry (full : Fin 13 → Bool) (p : Fin 13) (a i : Fin 13) : ℤ :=
  if a = p then (if full i then -1 else 1)
  else if full a && a == i then 2 else 0

private def QArc (full : Fin 13 → Bool) (p : Fin 13) (i j : Fin 13) : ℤ :=
  24 - 169 * sum13Z fun a => sum13Z fun b =>
    (if adjBool a b then (1 : ℤ) else 0) * M2Entry full p a i * M2Entry full p b j

private lemma arc_quad_identity (full : Fin 13 → Bool) (p : Fin 13)
    (w : Fin 13 → ℝ) :
    let x : Fin 13 → ℝ := fun a =>
      if a = p then (∑ i : Fin 13, w i) / 2 - ∑ i : Fin 13, (if full i then w i else 0)
      else if full a then w a else 0
    4 * (6 * (∑ i : Fin 13, w i) ^ 2 -
      169 * ∑ a : Fin 13, ∑ b : Fin 13,
        if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0) =
      ∑ i : Fin 13, ∑ j : Fin 13, (QArc full p i j : ℝ) * w i * w j := by
  intro x
  have h2x : ∀ a : Fin 13, 2 * x a = ∑ i : Fin 13, (M2Entry full p a i : ℝ) * w i := by
    intro a
    dsimp only [x, M2Entry]
    by_cases hap : a = p
    · subst hap
      simp only [↓reduceIte]
      have hrew : 2 * ((∑ i : Fin 13, w i) / 2 - ∑ i : Fin 13, if full i = true then w i else 0) =
          ∑ i : Fin 13, ((if full i = true then (-1 : ℤ) else 1 : ℤ) : ℝ) * w i := by
        have : 2 * ((∑ i : Fin 13, w i) / 2 - ∑ i : Fin 13, if full i = true then w i else 0) =
            (∑ i : Fin 13, w i) - 2 * ∑ i : Fin 13, if full i = true then w i else 0 := by ring
        rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> push_cast <;> ring
      exact hrew
    · simp only [hap, ↓reduceIte]
      by_cases hfa : full a = true
      · simp only [hfa, ↓reduceIte, Bool.true_and]
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hne
          have hbeq : (a == i) = false := beq_false_of_ne hne.symm
          simp [hbeq]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · simp [hfa]
  have hS2 : (∑ i : Fin 13, ∑ j : Fin 13, (24 : ℝ) * w i * w j) =
      24 * (∑ i : Fin 13, w i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hQ2 : (∑ i : Fin 13, ∑ j : Fin 13,
      ((∑ a : Fin 13, ∑ b : Fin 13, (if adjBool a b then (1 : ℤ) else 0) *
        M2Entry full p a i * M2Entry full p b j : ℤ) : ℝ) * w i * w j) =
      4 * ∑ a : Fin 13, ∑ b : Fin 13,
        if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0 := by
    have hinner : ∀ a b : Fin 13,
        (∑ i : Fin 13, ∑ j : Fin 13,
          (if adjBool a b then (1 : ℝ) else 0) *
            (M2Entry full p a i : ℝ) * (M2Entry full p b j : ℝ) * w i * w j) =
        4 * (if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0) := by
      intro a b
      have hmul : (∑ i : Fin 13, ∑ j : Fin 13,
          (if adjBool a b then (1 : ℝ) else 0) *
            (M2Entry full p a i : ℝ) * (M2Entry full p b j : ℝ) * w i * w j) =
          (if adjBool a b then (1 : ℝ) else 0) * (2 * x a) * (2 * x b) := by
        rw [h2x a, h2x b, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hmul]
      have hiff := adjBool_eq_true a b
      by_cases hab : adjBool a b = true
      · have hab' := hiff.mp hab
        simp [hab, hab']; ring
      · have hab' : ¬ ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) := fun h => hab (hiff.mpr h)
        simp [hab, hab']
    let F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ := fun i j a b =>
      (if adjBool a b then (1 : ℝ) else 0) *
        (M2Entry full p a i : ℝ) * (M2Entry full p b j : ℝ) * w i * w j
    have hswap4 : (∑ i : Fin 13, ∑ j : Fin 13, ∑ a : Fin 13, ∑ b : Fin 13, F i j a b) =
        ∑ a : Fin 13, ∑ b : Fin 13, ∑ i : Fin 13, ∑ j : Fin 13, F i j a b := by
      calc (∑ i : Fin 13, ∑ j : Fin 13, ∑ a : Fin 13, ∑ b : Fin 13, F i j a b)
          = ∑ i : Fin 13, ∑ a : Fin 13, ∑ j : Fin 13, ∑ b : Fin 13, F i j a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin 13, ∑ i : Fin 13, ∑ j : Fin 13, ∑ b : Fin 13, F i j a b := Finset.sum_comm
        _ = ∑ a : Fin 13, ∑ i : Fin 13, ∑ b : Fin 13, ∑ j : Fin 13, F i j a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin 13, ∑ b : Fin 13, ∑ i : Fin 13, ∑ j : Fin 13, F i j a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc (∑ i : Fin 13, ∑ j : Fin 13,
            ((∑ a : Fin 13, ∑ b : Fin 13, (if adjBool a b then (1 : ℤ) else 0) *
              M2Entry full p a i * M2Entry full p b j : ℤ) : ℝ) * w i * w j)
        = ∑ i : Fin 13, ∑ j : Fin 13, ∑ a : Fin 13, ∑ b : Fin 13, F i j a b := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          push_cast
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a : Fin 13, ∑ b : Fin 13, ∑ i : Fin 13, ∑ j : Fin 13, F i j a b := hswap4
      _ = ∑ a : Fin 13, ∑ b : Fin 13,
            4 * (if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact hinner a b
      _ = 4 * ∑ a : Fin 13, ∑ b : Fin 13,
            if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
  have hQsplit : (∑ i : Fin 13, ∑ j : Fin 13, (QArc full p i j : ℝ) * w i * w j) =
      (∑ i : Fin 13, ∑ j : Fin 13, (24 : ℝ) * w i * w j) -
      169 * (∑ i : Fin 13, ∑ j : Fin 13,
        ((∑ a : Fin 13, ∑ b : Fin 13, (if adjBool a b then (1 : ℤ) else 0) *
          M2Entry full p a i * M2Entry full p b j : ℤ) : ℝ) * w i * w j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    unfold QArc
    simp_rw [sum13Z_eq]
    push_cast; ring
  rw [hQsplit, hS2, hQ2]; ring

private lemma arc_feasible (full : Fin 13 → Bool) (p : Fin 13) (hp : full p = false)
    (w : Fin 13 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hlo : ∑ i : Fin 13, (if full i then w i else 0) ≤ (∑ i : Fin 13, w i) / 2)
    (hhi : (∑ i : Fin 13, w i) / 2 ≤ (∑ i : Fin 13, (if full i then w i else 0)) + w p) :
    let x : Fin 13 → ℝ := fun a =>
      if a = p then (∑ i : Fin 13, w i) / 2 - ∑ i : Fin 13, (if full i then w i else 0)
      else if full a then w a else 0
    (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i : Fin 13, x i) = (∑ i : Fin 13, w i) / 2 := by
  intro x
  refine ⟨fun a => ?_, ?_⟩
  · dsimp only [x]
    by_cases hap : a = p
    · subst hap; simp only [↓reduceIte]; constructor <;> linarith
    · simp only [hap, ↓reduceIte]
      by_cases hfa : full a = true
      · simp [hfa, hw0 a]
      · simp [hfa, hw0 a]
  · have hsplit : ∑ a : Fin 13, x a = x p + ∑ a ∈ Finset.univ.erase p, x a :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
    have herase : ∑ a ∈ Finset.univ.erase p, x a =
        ∑ a : Fin 13, if full a = true then w a else 0 := by
      have h1 : ∑ a ∈ Finset.univ.erase p, x a =
          ∑ a ∈ Finset.univ.erase p, if full a = true then w a else 0 := by
        apply Finset.sum_congr rfl; intro a ha
        have hne : a ≠ p := (Finset.mem_erase.mp ha).1
        simp [x, hne]
      rw [h1]
      have h2 := Finset.add_sum_erase Finset.univ (fun a => if full a = true then w a else 0)
        (Finset.mem_univ p)
      simp only [hp, Bool.false_eq_true, ↓reduceIte, zero_add] at h2
      exact h2
    rw [hsplit, herase]
    simp only [x, ↓reduceIte]; ring

-- Exact rational certificates as balanced `DTree`s!
private def tLinS5 : DTree (ℕ × ℕ) := .bin (.bin (.bin (.one (6,3)) (.one (11,3))) (.bin (.one (13,3)) (.one (16,1)))) (.bin (.bin (.one (23,2)) (.one (26,1))) (.bin (.one (27,1)) (.bin (.one (33,2)) (.one (42,2)))))
private def tLinS8 : DTree (ℕ × ℕ) := .bin (.bin (.one (6,3)) (.bin (.one (23,1)) (.one (26,1)))) (.bin (.one (39,1)) (.bin (.one (46,1)) (.one (51,2))))
private def tLinAltLo : DTree (ℕ × ℕ) := .bin (.bin (.bin (.one (13,1)) (.one (16,2))) (.bin (.one (17,1)) (.one (20,2)))) (.bin (.bin (.one (26,2)) (.one (28,2))) (.bin (.one (32,2)) (.bin (.one (36,2)) (.one (109,1)))))
private def tLinAltHi : DTree (ℕ × ℕ) := .bin (.bin (.one (20,2)) (.one (29,2))) (.bin (.one (36,2)) (.one (104,3)))

private lemma check_linS5 : linCheck 6 (fun i => if i.val < 5 then -1 else 1) tLinS5 = true := rfl
private lemma check_linS8 : linCheck 3 (fun i => if i.val < 8 then 1 else -1) tLinS8 = true := rfl
private lemma check_linAltLo : linCheck 6
    (fun i => if i.val = 11 ∨ i.val = 12 ∨ i.val < 4 then -1 else 1) tLinAltLo = true := rfl
private lemma check_linAltHi : linCheck 3
    (fun i => if i.val = 11 ∨ i.val = 12 ∨ i.val < 5 then 1 else -1) tLinAltHi = true := rfl

private lemma linS5_idx : tLinS5.all (fun t => t.1 < 103) = true := rfl
private lemma linS8_idx : tLinS8.all (fun t => t.1 < 103) = true := rfl
private lemma linAltLo_idx : tLinAltLo.all (fun t => t.1 < 103 || t.1 == 103 || t.1 == 104 || t.1 == 109) = true := rfl
private lemma linAltHi_idx : tLinAltHi.all (fun t => t.1 < 103 || t.1 == 103 || t.1 == 104 || t.1 == 109) = true := rfl

private def full5 (i : Fin 13) : Bool := decide (i.val < 5)
private def full6 (i : Fin 13) : Bool := decide (i.val < 6)
private def full7 (i : Fin 13) : Bool := decide (i.val < 7)
private def fullAlt (i : Fin 13) : Bool := decide (i.val = 11 ∨ i.val = 12 ∨ i.val < 4)

private def tK5n : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (0,15,322089290300558639235181428)) (.one (0,30,1735218996296029330999595904))) (.bin (.one (0,34,524423882968670642484801456)) (.bin (.one (0,53,17841954752975937927574152)) (.one (0,80,2269256809843070924418648))))) (.bin (.bin (.one (1,53,87038693509505573136407724)) (.bin (.one (1,80,91288187826169970546653968)) (.one (1,89,9251929963391092685748720)))) (.bin (.one (1,97,19402332970262782578238224)) (.bin (.one (4,15,1362648328729252490605268628)) (.one (4,30,286514041983938303060623968)))))) (.bin (.bin (.bin (.one (4,53,76013241953395069025552700)) (.one (4,80,3845763352347794838004284))) (.bin (.one (4,92,120354281742194561120447700)) (.bin (.one (5,89,90829694576315891628164160)) (.one (6,70,116619824841126066682373988))))) (.bin (.bin (.one (9,30,16067329541474702357030112)) (.bin (.one (9,34,332650261866372560243709576)) (.one (9,70,267016737361290653589858900)))) (.bin (.one (11,15,238819432123308837711351792)) (.bin (.one (11,30,360929612677084325182303944)) (.one (12,15,258985438834469398946011416))))))) (.bin (.bin (.bin (.bin (.one (12,89,3779544525960955895330184)) (.one (13,62,75088858191986841475888584))) (.bin (.one (15,25,78983402318876856172763144)) (.bin (.one (15,27,50597694748342408025866104)) (.one (15,48,33045761525010352068290392))))) (.bin (.bin (.one (15,110,215407317039025687774819504)) (.bin (.one (17,72,6264731949849508583863968)) (.one (20,110,13645141626169755974415728)))) (.bin (.one (21,32,197593493086582705091037240)) (.bin (.one (21,104,392459784857077216080500712)) (.one (22,28,123720211323353084624175056)))))) (.bin (.bin (.bin (.one (22,110,42624904294112274286314604)) (.one (23,26,145941080738030314442653376))) (.bin (.one (23,45,141171738243221024785624568)) (.bin (.one (23,70,16194189247458927846809652)) (.one (23,104,4926741571105060559348808))))) (.bin (.bin (.one (24,32,222567263166923933691606888)) (.bin (.one (24,45,28904012353633501362611008)) (.one (24,104,299803597268567982755060064)))) (.bin (.one (25,25,479063496504712964089324248)) (.bin (.one (25,45,173096330655447319490223828)) (.one (25,68,4466477469683809065085476)))))))) (.bin (.bin (.bin (.bin (.bin (.one (25,70,9562542089757325493521158)) (.one (25,93,16559716648147437403504284))) (.bin (.one (25,110,157002106700192688752703795)) (.bin (.one (26,34,5328171907725233484411000)) (.one (26,70,4781421478885207337106204))))) (.bin (.bin (.one (26,100,1783415751098106490128624)) (.bin (.one (27,29,157046907311551445663517016)) (.one (29,29,33214704259050885334630464)))) (.bin (.one (30,110,151212376308625712592746312)) (.bin (.one (32,33,75914995414202929680584044)) (.one (32,43,32846058233850977142507168)))))) (.bin (.bin (.bin (.one (32,71,28322950994676088243415280)) (.one (32,88,582617107357773436863888))) (.bin (.one (33,70,20322492816071355551980302)) (.bin (.one (33,72,1422032932996434305427528)) (.one (33,90,1193400312830492209196064))))) (.bin (.bin (.one (33,104,667652052396393490479463956)) (.bin (.one (33,110,135525241715230486067888485)) (.one (34,39,28904012353633501362611008)))) (.bin (.one (34,45,2503360047479529217827432)) (.bin (.one (34,70,9202582517063186760293268)) (.one (34,110,55846056765015431421228956))))))) (.bin (.bin (.bin (.bin (.one (37,80,4765803607857772584417960)) (.one (39,53,3054430243974553804345188))) (.bin (.one (39,92,6755000021894405006469384)) (.bin (.one (41,110,82313996418734186057861936)) (.one (42,62,5092314051364651555003320))))) (.bin (.bin (.one (42,110,29283471673355737499174032)) (.bin (.one (43,45,44467756413340880093558240)) (.one (43,62,3103815118975531899838392)))) (.bin (.one (43,104,610775441121663280777576080)) (.bin (.one (43,110,108399893822655098862103152)) (.one (45,69,10332717895432655900764080)))))) (.bin (.bin (.bin (.one (45,103,743589016260786162053923440)) (.bin (.one (49,53,833480676237881636183940)) (.one (50,100,1783415751098106490128624)))) (.bin (.one (51,53,2136106242834613629986712)) (.bin (.one (51,80,1244398367285560384922400)) (.one (52,110,14797089227797581972348477))))) (.bin (.bin (.one (62,103,30399344512291460800525752)) (.bin (.one (69,110,39033423045918473759476263)) (.one (71,104,127182560420474391150794520)))) (.bin (.one (89,103,5742529770178208558343600)) (.bin (.one (92,104,82541179329290958824895348)) (.one (92,110,23877963243631774574690352))))))))
private def tK5p : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (0,29,71443293484637120999433)) (.one (0,33,25474001413594258540002))) (.bin (.one (0,45,302119359397512385103622)) (.bin (.one (0,70,5855133300094783644498)) (.one (0,97,4121689363431021484479))))) (.bin (.bin (.one (1,33,106421839278546308418681)) (.bin (.one (2,31,57726646396616137805397)) (.one (2,33,565084389240486649613859)))) (.bin (.one (2,97,1889726311520858082753)) (.bin (.one (2,104,157821198269932647330543)) (.one (2,109,132323178021058503282258)))))) (.bin (.bin (.bin (.one (3,109,36755599892713085773857)) (.one (4,33,314500011757846437070899))) (.bin (.one (4,109,67518344793981779349951)) (.bin (.one (5,33,207599154724541157419244)) (.one (5,109,63750496645966724116458))))) (.bin (.bin (.one (6,33,35662053401191712197053)) (.bin (.one (6,109,1365282545823007700304)) (.one (7,33,22934770663015639036440)))) (.bin (.one (8,89,4718647817696342495628)) (.bin (.one (9,33,16281978961919225860461)) (.one (9,53,31842840390898200021540))))))) (.bin (.bin (.bin (.bin (.one (9,109,72406502297151926671794)) (.one (11,29,69117809977684300781013))) (.bin (.one (11,31,57446716733688065308044)) (.bin (.one (11,33,96217948414329475175793)) (.one (11,45,428690689391202379362195))))) (.bin (.bin (.one (11,89,16874565107751343820997)) (.bin (.one (11,97,17626741093020612711483)) (.one (11,109,111266500028932337328252)))) (.bin (.one (12,33,240691664604986036197080)) (.bin (.one (12,39,28684374127238676935595)) (.one (12,104,126378366534168399676233)))))) (.bin (.bin (.bin (.one (14,34,10884743769844749317266)) (.bin (.one (15,15,129397124349947980863961)) (.one (15,16,16257594989155344675682)))) (.bin (.one (15,32,54065623821813309291508)) (.bin (.one (15,90,9257293670251322769372)) (.one (16,16,670910584485434771907))))) (.bin (.bin (.one (16,32,14748141997061792203690)) (.bin (.one (16,53,1618912523083609333125)) (.one (16,80,8199957817928018439297)))) (.bin (.one (20,36,74295726153315971710367)) (.bin (.one (20,47,25648037099992324645095)) (.one (23,32,54996822193986225801859)))))))) (.bin (.bin (.bin (.bin (.bin (.one (25,29,78828556850825308503964)) (.one (26,53,133759198450183284927))) (.bin (.one (26,89,6108297899646149379627)) (.bin (.one (27,31,11294885847428099959757)) (.one (27,34,5809334731854222519912))))) (.bin (.bin (.one (27,36,51771076116716612997835)) (.bin (.one (27,45,11696874586565675195715)) (.one (28,53,2398802449286149846680)))) (.bin (.one (29,29,26368196746716792487169)) (.bin (.one (29,39,228378448317687275875189)) (.one (29,46,2896536603882143267422)))))) (.bin (.bin (.bin (.one (29,49,97244882724495571876616)) (.one (30,31,1105740564769932801684))) (.bin (.one (30,34,56770790957799921005900)) (.bin (.one (30,89,137249435774643078276)) (.one (31,49,161930598004280708911984))))) (.bin (.bin (.one (32,53,5380959422637257031690)) (.bin (.one (32,59,560778340500252658992)) (.one (32,67,2269979706636981178359)))) (.bin (.one (32,71,5239134023730290722935)) (.bin (.one (32,100,4345387008636774671766)) (.one (34,38,34803601620614440953911))))))) (.bin (.bin (.bin (.bin (.one (34,39,42416474681268899776344)) (.one (34,49,94691227136150089973684))) (.bin (.one (36,48,33909714849846242695470)) (.bin (.one (37,80,5088710245362397960917)) (.one (38,50,559722107275040083959))))) (.bin (.bin (.one (39,45,45937104175324705025228)) (.bin (.one (39,46,7179952090002983309291)) (.one (39,47,28041639680858596985816)))) (.bin (.one (39,50,46461658807637747486696)) (.bin (.one (39,74,1831884833610722819409)) (.one (39,97,2775315484233621805827)))))) (.bin (.bin (.bin (.one (40,53,491103655231421542908)) (.bin (.one (40,80,3560213958193058603424)) (.one (42,104,79796867877002563573416)))) (.bin (.one (45,48,28254271924703172744357)) (.bin (.one (45,49,45528779849831958140487)) (.one (45,70,11173819615548209379669))))) (.bin (.bin (.one (48,48,23002937861848924096936)) (.bin (.one (49,50,55139232719098358581712)) (.one (49,89,252460190568066812409)))) (.bin (.one (49,97,2209875959118806960124)) (.bin (.one (50,70,14709085863743630460426)) (.one (70,70,57210758616868016328))))))))
private def tK6 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (13,62,22610919267206656245572237170955927208448572)) (.one (13,74,774641438000725542819335663071432658876036))) (.bin (.one (13,89,10974070516367345216819109847448438251454114)) (.bin (.one (15,74,3118874903856459555495459310375023933798598)) (.one (15,98,14542150187224815313431249554729654697098476))))) (.bin (.bin (.one (17,53,20426812893719640736477166911792552349892456)) (.bin (.one (17,55,4571110846113654980592209231723828798081008)) (.one (17,62,4466634184780662469357091779653914997546748)))) (.bin (.one (17,80,36617056776113992370364393993662022089934444)) (.bin (.one (19,62,3193285390621625096051813526838448345028924)) (.one (19,89,2132543259415385799219025272097652181320060)))))) (.bin (.bin (.bin (.one (20,98,4868963059166721873846169560611264504919284)) (.one (21,68,14051582980599427794804789131009403451365040))) (.bin (.one (21,97,6353325051809262397115632919962632341104888)) (.bin (.one (25,68,4279762310341014577758688790565474959131056)) (.one (25,89,8013788039355151335390069827956120950701548))))) (.bin (.bin (.one (27,74,6573639800979553273458178941339588310491016)) (.bin (.one (30,86,2754203164217323683874895181807784009246068)) (.one (31,92,291595801580745392893223630070758408796020)))) (.bin (.one (32,52,29327545344103725589852119472036526474641744)) (.bin (.one (32,58,4617361870543771007670439148022053730506138)) (.one (32,59,13163179584978997414963192581411348223912526))))))) (.bin (.bin (.bin (.bin (.one (32,76,17964827230589949073998567348217459308205762)) (.one (32,87,15850591963515301721920417815901909233558038))) (.bin (.one (32,88,1614237759928462608581476489041735674887028)) (.bin (.one (32,95,20636414946896791414357102427821641122814276)) (.one (32,99,9242109777157603075259909446592887142485276))))) (.bin (.bin (.one (33,89,2114667235594409854057206048381204818635546)) (.bin (.one (33,97,4819967392033168089103596463084205785854056)) (.one (34,63,234931755305531894193972504365612002911960)))) (.bin (.one (34,69,1273121440426589938810429991474177467743374)) (.bin (.one (35,89,2757998685900875104568971436920069287682670)) (.one (36,59,462532132875632338277979860664758596882890)))))) (.bin (.bin (.bin (.one (36,69,3558704988811478032122194621896555125624960)) (.bin (.one (36,76,300765371473078081353877055995479063702800)) (.one (36,79,2258090755068183283567138512684849094438240)))) (.bin (.one (36,88,2511855589282460270391566032735049285964976)) (.bin (.one (36,96,1938145663199577068231055431421152153841412)) (.one (36,99,1571545516671559397719204469175342124252232))))) (.bin (.bin (.one (36,100,10515921383873303577914930775497171183592260)) (.bin (.one (39,65,4377026166960693187397681078644421806954792)) (.one (39,70,19831438416530014269360102883172859501480408)))) (.bin (.one (39,88,9003924651222197674008186797882358516216208)) (.bin (.one (39,90,1821698307540809557815762738024208378437824)) (.one (39,96,17268767571529280150791768630961546162475532)))))))) (.bin (.bin (.bin (.bin (.bin (.one (39,100,2176101176913333344473212214835957889911672)) (.one (40,62,895103523354214744849137450818000150798916))) (.bin (.one (40,72,3052331362151622225206677282948580891493424)) (.bin (.one (40,89,72187172555680953210270228420336959613150)) (.one (40,97,2653250581843078603885908208410127564140392))))) (.bin (.bin (.one (43,89,2275348977387118962740498952047012486431788)) (.bin (.one (43,97,417611625583909214606782213146985076269624)) (.one (44,69,1095024851606680018526443227661611854097116)))) (.bin (.one (45,57,1773847876901007357772019065933486461762300)) (.bin (.one (45,58,18874662288932680315641056473201002638163208)) (.one (45,69,30041809327485320288183978772187274507494102)))))) (.bin (.bin (.bin (.one (45,70,16339304845516853446148226119632907813024152)) (.one (45,75,7677934306731320011515170418353996374047140))) (.bin (.one (45,78,17252184857853876549975925461692857978003668)) (.bin (.one (45,87,18502142408391204222722457110759974821829744)) (.one (45,90,5805943648934066701096585233276315981359580))))) (.bin (.bin (.one (45,99,4546413197077563805536314618098734984371584)) (.bin (.one (46,89,1697256554694635807736183182179273123973806)) (.one (47,53,6652359020508479425361184751388361223700672)))) (.bin (.one (49,62,13509305301917080209674558830363889553223900)) (.bin (.one (49,72,3304542213810587427152290151232025232631632)) (.one (49,74,1513556093022050135867973781353741897688146))))))) (.bin (.bin (.bin (.bin (.one (49,76,57433147806016645700193922389298524663268)) (.one (49,81,6063201639682137493417490355906193258588760))) (.bin (.one (49,85,10718564092367748931793419375945677126231272)) (.bin (.one (49,101,1123398778761984325849651040805082060948452)) (.one (51,72,5902114512954369167491625640222588700964288))))) (.bin (.bin (.one (53,69,464672494861661066677188664132904338154826)) (.bin (.one (53,94,552871131013500730210248759136892029055664)) (.one (56,70,1836972309834609647493825069396988166699688)))) (.bin (.one (58,70,4890139624279753055269514498168445210879072)) (.bin (.one (62,69,2587527389681910055455283471908879314424204)) (.one (62,95,249209736257859225699008717917195260267840)))))) (.bin (.bin (.bin (.one (68,70,1579997483670130527101551559767053050248008)) (.bin (.one (69,89,4185781068896041324455902311442137008112026)) (.one (69,97,3115305918388480864934945629392387066210792)))) (.bin (.one (69,105,11485032862469542407008135305090207555044312)) (.bin (.one (70,70,6952864631906610397130162912520777566578536)) (.one (70,86,4198295462909287117581899327905998122608068))))) (.bin (.bin (.one (70,94,5843260823099465512025830481520161625176424)) (.bin (.one (72,78,269656953021479646772988048427455403303324)) (.one (72,87,452763604324589448213922680435735575153004)))) (.bin (.one (81,92,613747228946198735873838179083750996781232)) (.bin (.one (86,105,7115779941735936082006047243072914263487604)) (.one (94,105,25866573116559432573216418350329119064422968))))))))
private def tK7 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (0,50,761228342374324529779577412)) (.one (0,58,27798435005896977654380148))) (.bin (.one (0,83,19762826757477642552732408)) (.bin (.one (0,87,26586057471495565121448084)) (.one (0,90,21320149310019376476591672))))) (.bin (.bin (.one (0,91,18581931623788671430657872)) (.bin (.one (0,99,47514864686528491320067740)) (.one (1,32,1777486192615405286420397576)))) (.bin (.one (1,45,742020851166591111405606732)) (.bin (.one (1,51,39023069293653393573894204)) (.one (1,76,13416778591532121819587652)))))) (.bin (.bin (.bin (.one (1,83,32254191980504112625751628)) (.one (1,94,59342068981932949631909412))) (.bin (.one (2,107,158128337938178232876316104)) (.bin (.one (3,21,479413315794032357930673624)) (.one (3,58,12988987756741369257563484))))) (.bin (.bin (.one (3,76,42069223888297016223812220)) (.bin (.one (3,87,26877346043341080884876604)) (.one (4,15,102108674775563505309547326)))) (.bin (.one (4,21,72811393363278880786574826)) (.bin (.one (4,49,4224183640531317751106364)) (.one (4,78,13717570579487075571203466))))))) (.bin (.bin (.bin (.bin (.one (4,88,33292522968569929253727486)) (.one (4,99,6990402444408065274323940))) (.bin (.one (6,40,596254654268061962834750232)) (.bin (.one (6,47,346361518018731834414614052)) (.one (6,69,25745310431932642433716860))))) (.bin (.bin (.one (6,94,105545133516057805738384632)) (.bin (.one (7,76,27981499333581948875820372)) (.one (8,49,20960619780876589415137536)))) (.bin (.one (8,76,153925605840614804455428)) (.bin (.one (8,83,3793817132164392077764656)) (.one (9,76,1851997451485991239436760)))))) (.bin (.bin (.bin (.one (10,37,14078474196085053671278752)) (.bin (.one (10,87,8353434851987517465076332)) (.one (10,99,11377419160412667328899660)))) (.bin (.one (11,107,436993569109031089093312608)) (.bin (.one (13,13,193734706980889601398159912)) (.one (13,62,5307981303992019004653288))))) (.bin (.bin (.one (15,31,6710481701906882511292824)) (.bin (.one (15,46,46787312940424716016532188)) (.one (15,69,4778203552584664495346352)))) (.bin (.one (15,107,441803017753549761024632124)) (.bin (.one (17,20,215730539155033280280922500)) (.one (18,20,789832205645290926830140)))))))) (.bin (.bin (.bin (.bin (.bin (.one (18,21,156486127465047370082762800)) (.one (18,49,197854358643447639601142012))) (.bin (.one (19,45,1235687718134923391719524)) (.bin (.one (21,36,5469656853815493785538664)) (.one (21,47,100778354732097490240776724))))) (.bin (.bin (.one (21,69,6791090103940860324844848)) (.bin (.one (21,77,818390916527716888744596)) (.one (23,32,3576497539171399773046844)))) (.bin (.one (24,32,7422295938189858406068908)) (.bin (.one (25,25,67613665740662173520635520)) (.one (25,26,69577927949127029965104676)))))) (.bin (.bin (.bin (.one (27,48,56613832683534794502633916)) (.bin (.one (27,68,15496458618826536463224372)) (.one (28,70,24664361947859899823636052)))) (.bin (.one (28,93,5032436706913153460441220)) (.bin (.one (29,48,58477720427729325831227028)) (.one (32,69,54172519357127473498239420))))) (.bin (.bin (.one (33,33,104354460835348220941745756)) (.bin (.one (33,35,42050918038164929433377396)) (.one (33,50,92926550712393370592879584)))) (.bin (.one (34,37,1450136662390087439682668)) (.bin (.one (34,40,233809310757513348992732)) (.one (34,51,11121105356243556044146412))))))) (.bin (.bin (.bin (.bin (.one (35,50,92447902953638559992480036)) (.one (37,71,13819252854946941682238556))) (.bin (.one (39,53,4910972957460104577467880)) (.bin (.one (39,70,36746763884949322848253272)) (.one (40,45,65422606646386661288324604))))) (.bin (.bin (.one (40,70,5611260040172909792019480)) (.bin (.one (40,71,8979904739169933121073508)) (.one (40,79,731560687783406616755100)))) (.bin (.one (41,49,110637054005329672688298808)) (.bin (.one (43,47,83349565494799672357136328)) (.one (44,99,452327421534644696865864)))))) (.bin (.bin (.bin (.one (45,47,61152236195824726103118240)) (.bin (.one (45,52,10273152801860275514594784)) (.one (45,69,68356053135900803261017224)))) (.bin (.one (47,51,21886265657168627133228056)) (.bin (.one (47,99,161149394631730970343060)) (.one (48,69,7188096655654205469423024))))) (.bin (.bin (.one (49,54,1421717949323270223699516)) (.bin (.one (49,72,4935178956770948969138640)) (.one (50,51,2230871138918513105006668)))) (.bin (.one (68,68,577705911423686067272292)) (.bin (.one (70,70,1034392731655374633689568)) (.one (70,98,519868339502194256419800))))))))

private lemma check_K5n : quadCheck 23193033355619255926736055 (QArc full5 ⟨5, by omega⟩) tK5n = true := rfl
private lemma check_K5p : quadCheck 3364351271497915782642 (QArc fullAlt ⟨4, by omega⟩) tK5p = true := rfl
private lemma check_K6 : quadCheck 9725620350094322918239641894691007879138331 (QArc full6 ⟨6, by omega⟩) tK6 = true := rfl
private lemma check_K7 : quadCheck 8575693559421003137576493 (QArc full7 ⟨7, by omega⟩) tK7 = true := rfl

private lemma K5n_idx : tK5n.all (fun t =>
    (t.1 < 103 || t.1 == 103 || t.1 == 104 || t.1 == 110) &&
    (t.2.1 < 103 || t.2.1 == 103 || t.2.1 == 104 || t.2.1 == 110)) = true := rfl
private lemma K5p_idx : tK5p.all (fun t =>
    (t.1 < 103 || t.1 == 103 || t.1 == 104 || t.1 == 109) &&
    (t.2.1 < 103 || t.2.1 == 103 || t.2.1 == 104 || t.2.1 == 109)) = true := rfl
private lemma K6_idx : tK6.all (fun t =>
    (t.1 < 103 || t.1 == 105 || t.1 == 106) &&
    (t.2.1 < 103 || t.2.1 == 105 || t.2.1 == 106)) = true := rfl
private lemma K7_idx : tK7.all (fun t =>
    (t.1 < 103 || t.1 == 107 || t.1 == 108) &&
    (t.2.1 < 103 || t.2.1 == 107 || t.2.1 == 108)) = true := rfl

private lemma sum_sign_eq_sub (P : Fin 13 → Prop) [DecidablePred P] (w : Fin 13 → ℝ) :
    (∑ i : Fin 13, ((if P i then (-1 : ℤ) else 1 : ℤ) : ℝ) * w i) =
      (∑ i : Fin 13, w i) - 2 * ∑ i : Fin 13, (if P i then w i else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> push_cast <;> ring

private lemma sum_sign_eq_sub' (P : Fin 13 → Prop) [DecidablePred P] (w : Fin 13 → ℝ) :
    (∑ i : Fin 13, ((if P i then (1 : ℤ) else -1 : ℤ) : ℝ) * w i) =
      2 * (∑ i : Fin 13, (if P i then w i else 0)) - ∑ i : Fin 13, w i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> push_cast <;> ring

private lemma step_sum_lt (w : Fin 13 → ℝ) (m : ℕ) (hm : m < 13) :
    (∑ i : Fin 13, if i.val < m + 1 then w i else 0) =
      (∑ i : Fin 13, if i.val < m then w i else 0) + w ⟨m, hm⟩ := by
  have h1 : (∑ i : Fin 13, if i.val = m then w i else 0) = w ⟨m, hm⟩ := by
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hne; have : i.val ≠ m := fun h => hne (Fin.ext h); simp [this]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [← h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases hlt : i.val < m
  · have hne : i.val ≠ m := by omega
    have hlt' : i.val < m + 1 := by omega
    simp [hlt, hne, hlt']
  · by_cases heq : i.val = m
    · simp [heq]
    · have hlt' : ¬ i.val < m + 1 := by omega
      simp [hlt, heq, hlt']

private lemma solve_K5p (w : Fin 13 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hbase : ∀ r, r < 103 → 0 ≤ Lform r w)
    (hL103 : 0 ≤ Lform 103 w) (hL104 : 0 ≤ Lform 104 w) (hL109 : 0 ≤ Lform 109 w) :
    ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = (∑ i, w i) / 2 ∧
      169 * (∑ i, ∑ j, if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x i * x j else 0) ≤
        6 * (∑ i, w i) ^ 2 := by
  have hok : ∀ r, (r < 103 || r == 103 || r == 104 || r == 109) = true → 0 ≤ Lform r w := by
    intro r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    rcases hr with ((h | rfl) | rfl) | rfl
    · exact hbase r h
    · exact hL103
    · exact hL104
    · exact hL109
  have hAltLo := lin_nonneg_of_cert 6 (by omega) _ tLinAltLo _ w check_linAltLo linAltLo_idx
    fun t ht => hok t.1 ht
  have hAltHi := lin_nonneg_of_cert 3 (by omega) _ tLinAltHi _ w check_linAltHi linAltHi_idx
    fun t ht => hok t.1 ht
  have hlo' : (∑ i : Fin 13, if fullAlt i = true then w i else 0) ≤ (∑ i : Fin 13, w i) / 2 := by
    rw [sum_sign_eq_sub] at hAltLo
    have hcon : (∑ i : Fin 13, if fullAlt i = true then w i else 0) =
        ∑ i : Fin 13, if i.val = 11 ∨ i.val = 12 ∨ i.val < 4 then w i else 0 := by
      apply Finset.sum_congr rfl; intro i _; simp [fullAlt]
    linarith
  have hhi' : (∑ i : Fin 13, w i) / 2 ≤
      (∑ i : Fin 13, if fullAlt i = true then w i else 0) + w ⟨4, by omega⟩ := by
    rw [sum_sign_eq_sub'] at hAltHi
    have hcon : (∑ i : Fin 13, if i.val = 11 ∨ i.val = 12 ∨ i.val < 5 then w i else 0) =
        (∑ i : Fin 13, if fullAlt i = true then w i else 0) + w ⟨4, by omega⟩ := by
      have h1 : (∑ i : Fin 13, if i.val = 4 then w i else 0) = w ⟨4, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨4, by omega⟩]
        · simp
        · intro i _ hne; have : i.val ≠ 4 := fun h => hne (Fin.ext h); simp [this]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [← h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [fullAlt, decide_eq_true_eq]
      by_cases h4 : i.val = 4
      · simp [h4]
      · have hiff : (i.val = 11 ∨ i.val = 12 ∨ i.val < 5) ↔ (i.val = 11 ∨ i.val = 12 ∨ i.val < 4) := by omega
        simp [h4, hiff]
    linarith
  have hfeas := arc_feasible fullAlt ⟨4, by omega⟩ rfl w hw0 hlo' hhi'
  have hQ := quad_nonneg_of_cert 3364351271497915782642 (by omega) _ tK5p _ w check_K5p K5p_idx fun t ht => by
    simp only [Bool.and_eq_true] at ht
    exact ⟨hok t.1 ht.1, hok t.2.1 ht.2⟩
  have hid := arc_quad_identity fullAlt ⟨4, by omega⟩ w
  exact ⟨_, hfeas.1, hfeas.2, by linarith⟩

private lemma solve_K5n (w : Fin 13 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hbase : ∀ r, r < 103 → 0 ≤ Lform r w)
    (hS5_le : (∑ i : Fin 13, if i.val < 5 then w i else 0) ≤ (∑ i : Fin 13, w i) / 2)
    (hS6_ge : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 6 then w i else 0)
    (hL103 : 0 ≤ Lform 103 w) (hL104 : 0 ≤ Lform 104 w) (hL110 : 0 ≤ Lform 110 w) :
    ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = (∑ i, w i) / 2 ∧
      169 * (∑ i, ∑ j, if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x i * x j else 0) ≤
        6 * (∑ i, w i) ^ 2 := by
  have hok : ∀ r, (r < 103 || r == 103 || r == 104 || r == 110) = true → 0 ≤ Lform r w := by
    intro r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    rcases hr with ((h | rfl) | rfl) | rfl
    · exact hbase r h
    · exact hL103
    · exact hL104
    · exact hL110
  have hlo' : (∑ i : Fin 13, if full5 i = true then w i else 0) ≤ (∑ i : Fin 13, w i) / 2 := by
    simpa [full5] using hS5_le
  have hhi' : (∑ i : Fin 13, w i) / 2 ≤
      (∑ i : Fin 13, if full5 i = true then w i else 0) + w ⟨5, by omega⟩ := by
    have := step_sum_lt w 5 (by omega)
    have hcon : (∑ i : Fin 13, if full5 i = true then w i else 0) =
        ∑ i : Fin 13, if i.val < 5 then w i else 0 := by simp [full5]
    linarith
  have hfeas := arc_feasible full5 ⟨5, by omega⟩ rfl w hw0 hlo' hhi'
  have hQ := quad_nonneg_of_cert 23193033355619255926736055 (by omega) _ tK5n _ w check_K5n K5n_idx fun t ht => by
    simp only [Bool.and_eq_true] at ht
    exact ⟨hok t.1 ht.1, hok t.2.1 ht.2⟩
  have hid := arc_quad_identity full5 ⟨5, by omega⟩ w
  exact ⟨_, hfeas.1, hfeas.2, by linarith⟩

private lemma solve_K6 (w : Fin 13 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hbase : ∀ r, r < 103 → 0 ≤ Lform r w)
    (hS6_le : (∑ i : Fin 13, if i.val < 6 then w i else 0) ≤ (∑ i : Fin 13, w i) / 2)
    (hS7_ge : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 7 then w i else 0)
    (hL105 : 0 ≤ Lform 105 w) (hL106 : 0 ≤ Lform 106 w) :
    ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = (∑ i, w i) / 2 ∧
      169 * (∑ i, ∑ j, if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x i * x j else 0) ≤
        6 * (∑ i, w i) ^ 2 := by
  have hok : ∀ r, (r < 103 || r == 105 || r == 106) = true → 0 ≤ Lform r w := by
    intro r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    rcases hr with (h | rfl) | rfl
    · exact hbase r h
    · exact hL105
    · exact hL106
  have hlo' : (∑ i : Fin 13, if full6 i = true then w i else 0) ≤ (∑ i : Fin 13, w i) / 2 := by
    simpa [full6] using hS6_le
  have hhi' : (∑ i : Fin 13, w i) / 2 ≤
      (∑ i : Fin 13, if full6 i = true then w i else 0) + w ⟨6, by omega⟩ := by
    have := step_sum_lt w 6 (by omega)
    have hcon : (∑ i : Fin 13, if full6 i = true then w i else 0) =
        ∑ i : Fin 13, if i.val < 6 then w i else 0 := by simp [full6]
    linarith
  have hfeas := arc_feasible full6 ⟨6, by omega⟩ rfl w hw0 hlo' hhi'
  have hQ := quad_nonneg_of_cert 9725620350094322918239641894691007879138331 (by omega) _ tK6 _ w check_K6 K6_idx fun t ht => by
    simp only [Bool.and_eq_true] at ht
    exact ⟨hok t.1 ht.1, hok t.2.1 ht.2⟩
  have hid := arc_quad_identity full6 ⟨6, by omega⟩ w
  exact ⟨_, hfeas.1, hfeas.2, by linarith⟩

private lemma solve_K7 (w : Fin 13 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hbase : ∀ r, r < 103 → 0 ≤ Lform r w)
    (hS7_le : (∑ i : Fin 13, if i.val < 7 then w i else 0) ≤ (∑ i : Fin 13, w i) / 2)
    (hS8_ge : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 8 then w i else 0)
    (hL107 : 0 ≤ Lform 107 w) (hL108 : 0 ≤ Lform 108 w) :
    ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = (∑ i, w i) / 2 ∧
      169 * (∑ i, ∑ j, if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x i * x j else 0) ≤
        6 * (∑ i, w i) ^ 2 := by
  have hok : ∀ r, (r < 103 || r == 107 || r == 108) = true → 0 ≤ Lform r w := by
    intro r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    rcases hr with (h | rfl) | rfl
    · exact hbase r h
    · exact hL107
    · exact hL108
  have hlo' : (∑ i : Fin 13, if full7 i = true then w i else 0) ≤ (∑ i : Fin 13, w i) / 2 := by
    simpa [full7] using hS7_le
  have hhi' : (∑ i : Fin 13, w i) / 2 ≤
      (∑ i : Fin 13, if full7 i = true then w i else 0) + w ⟨7, by omega⟩ := by
    have := step_sum_lt w 7 (by omega)
    have hcon : (∑ i : Fin 13, if full7 i = true then w i else 0) =
        ∑ i : Fin 13, if i.val < 7 then w i else 0 := by simp [full7]
    linarith
  have hfeas := arc_feasible full7 ⟨7, by omega⟩ rfl w hw0 hlo' hhi'
  have hQ := quad_nonneg_of_cert 8575693559421003137576493 (by omega) _ tK7 _ w check_K7 K7_idx fun t ht => by
    simp only [Bool.and_eq_true] at ht
    exact ⟨hok t.1 ht.1, hok t.2.1 ht.2⟩
  have hid := arc_quad_identity full7 ⟨7, by omega⟩ w
  exact ⟨_, hfeas.1, hfeas.2, by linarith⟩

private lemma solve_on_K (w : Fin 13 → ℝ)
    (hw0 : ∀ i, 0 ≤ w i)
    (hwind : ∀ I : Finset (Fin 13),
      (∀ i ∈ I, ∀ j ∈ I, ¬ ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ))) →
      3 * (∑ i ∈ I, w i) ≤ ∑ j, w j)
    (hwsym : ∀ (st : Fin 13) (k : Fin 4),
      ∑ i : Fin 13, (g0 i : ℝ) * w i ≤ ∑ i : Fin 13, (g0 i : ℝ) * w (autPerm st k i)) :
    ∃ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i, x i) = (∑ i, w i) / 2 ∧
      169 * (∑ i, ∑ j, if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x i * x j else 0) ≤
        6 * (∑ i, w i) ^ 2 := by
  have hbase : ∀ r, r < 103 → 0 ≤ Lform r w := Lform_base_nonneg w hw0 hwind hwsym
  have hL103 : 0 ≤ Lform 103 w := by
    have h := lin_nonneg_of_cert 6 (by omega) _ tLinS5 _ w check_linS5 linS5_idx fun t ht =>
      hbase t.1 (of_decide_eq_true ht)
    simpa only [Lform, Lvec_103] using h
  have hL108 : 0 ≤ Lform 108 w := by
    have h := lin_nonneg_of_cert 3 (by omega) _ tLinS8 _ w check_linS8 linS8_idx fun t ht =>
      hbase t.1 (of_decide_eq_true ht)
    simpa only [Lform, Lvec_108] using h
  have hS5_le : (∑ i : Fin 13, if i.val < 5 then w i else 0) ≤ (∑ i : Fin 13, w i) / 2 := by
    have h : 0 ≤ (∑ i : Fin 13, w i) - 2 * ∑ i : Fin 13, if i.val < 5 then w i else 0 := by
      rw [← sum_sign_eq_sub]; simpa only [Lform, Lvec_103] using hL103
    linarith
  have hS8_ge : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 8 then w i else 0 := by
    have h : 0 ≤ 2 * (∑ i : Fin 13, if i.val < 8 then w i else 0) - ∑ i : Fin 13, w i := by
      rw [← sum_sign_eq_sub']; simpa only [Lform, Lvec_108] using hL108
    linarith
  by_cases hS6 : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 6 then w i else 0
  · have hL104 : 0 ≤ Lform 104 w := by
      have h : 0 ≤ 2 * (∑ i : Fin 13, if i.val < 6 then w i else 0) - ∑ i : Fin 13, w i := by linarith
      rw [← sum_sign_eq_sub'] at h; simpa only [Lform, Lvec_104] using h
    by_cases hsplit : 0 ≤ Lform 109 w
    · exact solve_K5p w hw0 hbase hL103 hL104 hsplit
    · have hL110 : 0 ≤ Lform 110 w := by
        have hneg : Lform 110 w = -Lform 109 w := by
          simp only [Lform, Lvec_110, Lvec_109]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _
          split_ifs <;> push_cast <;> ring
        linarith
      exact solve_K5n w hw0 hbase hS5_le hS6 hL103 hL104 hL110
  · push Not at hS6
    by_cases hS7 : (∑ i : Fin 13, w i) / 2 ≤ ∑ i : Fin 13, if i.val < 7 then w i else 0
    · have hL105 : 0 ≤ Lform 105 w := by
        have h : 0 ≤ (∑ i : Fin 13, w i) - 2 * ∑ i : Fin 13, if i.val < 6 then w i else 0 := by linarith
        rw [← sum_sign_eq_sub] at h; simpa only [Lform, Lvec_105] using h
      have hL106 : 0 ≤ Lform 106 w := by
        have h : 0 ≤ 2 * (∑ i : Fin 13, if i.val < 7 then w i else 0) - ∑ i : Fin 13, w i := by linarith
        rw [← sum_sign_eq_sub'] at h; simpa only [Lform, Lvec_106] using h
      exact solve_K6 w hw0 hbase (le_of_lt hS6) hS7 hL105 hL106
    · push Not at hS7
      have hL107 : 0 ≤ Lform 107 w := by
        have h : 0 ≤ (∑ i : Fin 13, w i) - 2 * ∑ i : Fin 13, if i.val < 7 then w i else 0 := by linarith
        rw [← sum_sign_eq_sub] at h; simpa only [Lform, Lvec_107] using h
      exact solve_K7 w hw0 hbase (le_of_lt hS7) hS8_ge hL107 hL108

private theorem erdos128_r6_h1 : OMA.R_Erdos128_erdos_128_R2_H3_R6.H1 := by
  intro w hw0 hwind
  let score : Fin 13 × Fin 4 → ℝ := fun p => ∑ i : Fin 13, (g0 i : ℝ) * w (autPerm p.1 p.2 i)
  obtain ⟨p0, _, hp0_min⟩ := Finset.exists_min_image Finset.univ score Finset.univ_nonempty
  let σ := autEquiv p0.1 p0.2
  let w' : Fin 13 → ℝ := fun i => w (σ i)
  have hw'0 : ∀ i, 0 ≤ w' i := fun i => hw0 (σ i)
  have hw'_sum : ∑ i : Fin 13, w' i = ∑ i : Fin 13, w i :=
    Fintype.sum_equiv σ w' w fun _ => rfl
  have hw'ind : ∀ I : Finset (Fin 13),
      (∀ i ∈ I, ∀ j ∈ I, ¬ ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ))) →
      3 * (∑ i ∈ I, w' i) ≤ ∑ j, w' j := by
    intro I hI
    have hI' : ∀ a ∈ I.image σ, ∀ b ∈ I.image σ,
        ¬ ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      rw [← adjBool_eq_true]
      change ¬ adjBool (autPerm p0.1 p0.2 i) (autPerm p0.1 p0.2 j) = true
      rw [autPerm_adj, adjBool_eq_true]
      exact hI i hi j hj
    have hsumI : ∑ a ∈ I.image σ, w a = ∑ i ∈ I, w' i :=
      Finset.sum_image fun a _ b _ h => σ.injective h
    rw [hw'_sum, ← hsumI]
    exact hwind (I.image σ) hI'
  have hw'sym : ∀ (st : Fin 13) (k : Fin 4),
      ∑ i : Fin 13, (g0 i : ℝ) * w' i ≤ ∑ i : Fin 13, (g0 i : ℝ) * w' (autPerm st k i) := by
    intro st k
    have h1 : (∑ i : Fin 13, (g0 i : ℝ) * w' i) = score p0 := rfl
    have h2 : (∑ i : Fin 13, (g0 i : ℝ) * w' (autPerm st k i)) = score (autComp p0 (st, k)) := by
      dsimp only [score, w', σ]
      apply Finset.sum_congr rfl; intro i _
      change (g0 i : ℝ) * w (autPerm p0.1 p0.2 (autPerm st k i)) =
        (g0 i : ℝ) * w (autPerm (autComp p0 (st, k)).1 (autComp p0 (st, k)).2 i)
      rw [autPerm_comp p0 (st, k) i]
    rw [h1, h2]
    exact hp0_min (autComp p0 (st, k)) (Finset.mem_univ _)
  obtain ⟨x', hx'b, hx'sum, hx'q⟩ := solve_on_K w' hw'0 hw'ind hw'sym
  let x : Fin 13 → ℝ := fun a => x' (σ.symm a)
  refine ⟨x, fun a => ?_, ?_, ?_⟩
  · have h := hx'b (σ.symm a)
    simpa [x, w'] using h
  · have hsumx : ∑ a : Fin 13, x a = ∑ i : Fin 13, x' i :=
      Fintype.sum_equiv σ.symm x x' fun _ => rfl
    rw [hsumx, hx'sum, hw'_sum]
  · have hqeq : (∑ a : Fin 13, ∑ b : Fin 13,
        if ((a.val + 13 - b.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x a * x b else 0) =
        ∑ i : Fin 13, ∑ j : Fin 13,
          if ((i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ)) then x' i * x' j else 0 := by
      symm
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      refine Fintype.sum_equiv σ _ _ fun j => ?_
      have hadj : ((σ i).val + 13 - (σ j).val) % 13 ∈ ([4, 6, 7, 9] : List ℕ) ↔
          (i.val + 13 - j.val) % 13 ∈ ([4, 6, 7, 9] : List ℕ) := by
        rw [← adjBool_eq_true, ← adjBool_eq_true]
        exact Iff.of_eq (congr_arg (· = true) (autPerm_adj p0.1 p0.2 i j))
      simp only [x, Equiv.symm_apply_apply, hadj]
    rw [hqeq, ← hw'_sum]
    exact hx'q

end Erdos128R6H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R6.H1 :=
  Erdos128R6H1.erdos128_r6_h1
