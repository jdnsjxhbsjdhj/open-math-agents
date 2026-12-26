import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1
import Mathlib

/-!
# Proof of Peczarski (2008) level-two size-four lemma (`H4`)

We prove that every finite poset `P` with 2 minimal elements, 4 elements on the second level,
and at most 6 elements incomparable to every element having at most 4 predecessors contains
a pair `x, y : P` whose linear-extension probability `Pr(x < y)` lies in `[1/3, 2/3]`.

## Outline
1. Assuming for contradiction that no pair lies in `[1/3, 2/3]`, the strict preference
   relation `x ≺ y :↔ Pr(x < y) > 2/3` is a strict linear order on `P`.
2. Let `M₀ = {m₀, m₁}` be the 2 minimal elements and `M₁ = {t₀, t₁, t₂, t₃}` be the 4
   elements of the second level, ordered so `t₀ ≺ t₁ ≺ t₂ ≺ t₃`. Then `M = M₀ ∪ M₁` is a
   6-element downward-closed ideal of `P`, and every `x ∈ M` has `|Iio x| ≤ 2 ≤ 4`, hence
   `|inc(x)| ≤ 6`.
3. Deleting `M` leaves `Q = P \ M`. Every linear extension `e` of `P` decomposes uniquely
   into a linear extension `g` of `Q` together with a valid insertion `(gs, p)` of `M`
   into the gaps of `g` bounded by `gapBound m g`.
4. After swapping `m₀ ↔ m₁` so `|A| ≥ |B|` and sorting `M₁` lexicographically by
   `(type, gapBound)`, each fiber over `g` falls into one of 9 canonical `(a, b)` shapes
   with sorted gap bounds in `{0, 1, 2, 3}` and `min(u(t₀), u(t₁), u(t₂), u(t₃)) = 0`.
5. Exact kernel-verified DP certificates show that in every such fiber and for every
   ordering `(ord 0, ord 1, ord 2, ord 3)` of `M₁`,
   `c(ord 0 < ord 1) + c(ord 1 < ord 2) + c(ord 2 < ord 3) ≤ 2 * tot`.
   Summing over all `g ∈ LinExt Q` contradicts `Pr(t₀ < t₁) + Pr(t₁ < t₂) + Pr(t₂ < t₃) > 2`.
-/

namespace OMA.Proof_Peczarski_H4

open Finset

/- ### Section 1: Fast computable 6-element insertion counters and 9-shape certificates -/

private def step4 (b : ℕ) (d : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let s0 := d.1
  let s1 := if 1 ≤ b then s0 + d.2.1 else 0
  let s2 := if 2 ≤ b then s1 + d.2.2.1 else 0
  let s3 := if 3 ≤ b then s2 + d.2.2.2 else 0
  (s0, s1, s2, s3)

private def mono6 (v0 v1 v2 v3 v4 v5 : ℕ) : ℕ :=
  let d0 : ℕ × ℕ × ℕ × ℕ :=
    (1, if 1 ≤ v0 then 1 else 0, if 2 ≤ v0 then 1 else 0, if 3 ≤ v0 then 1 else 0)
  let d5 := step4 v5 (step4 v4 (step4 v3 (step4 v2 (step4 v1 d0))))
  d5.1 + d5.2.1 + d5.2.2.1 + d5.2.2.2

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

private def pos4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (t : Fin 4) : ℕ :=
  if p.1 = t then 0
  else if p.2.1 = t then 1
  else if p.2.2.1 = t then 2
  else 3

private def aboveM0 (a b : ℕ) (j : Fin 4) : Bool :=
  decide (j.val < a ∨ a + b ≤ j.val)

private def aboveM1 (a : ℕ) (j : Fin 4) : Bool :=
  decide (a ≤ j.val)

private def firstPos4 (f : Fin 4 → Bool) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  if f p.1 then 0
  else if f p.2.1 then 1
  else if f p.2.2.1 then 2
  else if f p.2.2.2 then 3
  else 4

private def ins2Weight (a b : ℕ) (u : Fin 6 → ℕ) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  let u0 := u 0
  let u1 := u 1
  let w0 := u ⟨p.1.val + 2, by omega⟩
  let w1 := u ⟨p.2.1.val + 2, by omega⟩
  let w2 := u ⟨p.2.2.1.val + 2, by omega⟩
  let w3 := u ⟨p.2.2.2.val + 2, by omega⟩
  let k0 := firstPos4 (aboveM0 a b) p
  let k1 := firstPos4 (aboveM1 a) p
  let base := mono6 u0 u1 w0 w1 w2 w3 + mono6 u1 u0 w0 w1 w2 w3
  if k0 = 0 then
    base
      + (if 1 ≤ k1 then mono6 u0 w0 u1 w1 w2 w3 else 0)
      + (if 2 ≤ k1 then mono6 u0 w0 w1 u1 w2 w3 else 0)
      + (if 3 ≤ k1 then mono6 u0 w0 w1 w2 u1 w3 else 0)
      + (if 4 ≤ k1 then mono6 u0 w0 w1 w2 w3 u1 else 0)
  else
    base
      + (if 1 ≤ k0 then mono6 u1 w0 u0 w1 w2 w3 else 0)
      + (if 2 ≤ k0 then mono6 u1 w0 w1 u0 w2 w3 else 0)
      + (if 3 ≤ k0 then mono6 u1 w0 w1 w2 u0 w3 else 0)
      + (if 4 ≤ k0 then mono6 u1 w0 w1 w2 w3 u0 else 0)

private structure FiberCounts where
  tot : ℕ
  c01 : ℕ
  c02 : ℕ
  c03 : ℕ
  c12 : ℕ
  c13 : ℕ
  c23 : ℕ

private def evalShape (a b : ℕ) (u : Fin 6 → ℕ) : FiberCounts :=
  perms4.foldl (fun acc p =>
    let w := ins2Weight a b u p
    let p0 := pos4 p 0
    let p1 := pos4 p 1
    let p2 := pos4 p 2
    let p3 := pos4 p 3
    { tot := acc.tot + w
      c01 := acc.c01 + if p0 < p1 then w else 0
      c02 := acc.c02 + if p0 < p2 then w else 0
      c03 := acc.c03 + if p0 < p3 then w else 0
      c12 := acc.c12 + if p1 < p2 then w else 0
      c13 := acc.c13 + if p1 < p3 then w else 0
      c23 := acc.c23 + if p2 < p3 then w else 0 })
    ⟨0, 0, 0, 0, 0, 0, 0⟩

private def pairCnt (fc : FiberCounts) (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 1 => fc.c01
  | 0, 2 => fc.c02
  | 0, 3 => fc.c03
  | 1, 2 => fc.c12
  | 1, 3 => fc.c13
  | 2, 3 => fc.c23
  | 1, 0 => fc.tot - fc.c01
  | 2, 0 => fc.tot - fc.c02
  | 3, 0 => fc.tot - fc.c03
  | 2, 1 => fc.tot - fc.c12
  | 3, 1 => fc.tot - fc.c13
  | 3, 2 => fc.tot - fc.c23
  | _, _ => 0

private def checkOrd24 (fc : FiberCounts) : Bool :=
  perms4.all fun ord =>
    decide (pairCnt fc ord.1 ord.2.1 + pairCnt fc ord.2.1 ord.2.2.1 +
      pairCnt fc ord.2.2.1 ord.2.2.2 ≤ 2 * fc.tot)

private def vec6 (u0 u1 w0 w1 w2 w3 : ℕ) : Fin 6 → ℕ
  | 0 => u0
  | 1 => u1
  | 2 => w0
  | 3 => w1
  | 4 => w2
  | 5 => w3

private def validVec (a b u0 u1 w0 w1 w2 w3 : ℕ) : Bool :=
  let okU0 := decide (u0 ≤ 5 - b)
  let okU1 := decide (u1 ≤ 5 - a)
  let okW0 := decide (w0 ≤ if a + b ≤ 0 then 3 else 2)
  let okW1 := decide (w1 ≤ if a + b ≤ 1 then 3 else 2)
  let okW2 := decide (w2 ≤ if a + b ≤ 2 then 3 else 2)
  let okW3 := decide (w3 ≤ if a + b ≤ 3 then 3 else 2)
  let okMin := decide (w0 = 0 ∨ w1 = 0 ∨ w2 = 0 ∨ w3 = 0)
  let okM0 :=
    (!aboveM0 a b 0 || decide (u0 ≤ w0)) &&
    (!aboveM0 a b 1 || decide (u0 ≤ w1)) &&
    (!aboveM0 a b 2 || decide (u0 ≤ w2)) &&
    (!aboveM0 a b 3 || decide (u0 ≤ w3))
  let okM1 :=
    (!aboveM1 a 0 || decide (u1 ≤ w0)) &&
    (!aboveM1 a 1 || decide (u1 ≤ w1)) &&
    (!aboveM1 a 2 || decide (u1 ≤ w2)) &&
    (!aboveM1 a 3 || decide (u1 ≤ w3))
  let okSort01 := (!(aboveM0 a b 0 == aboveM0 a b 1 && aboveM1 a 0 == aboveM1 a 1) || decide (w0 ≤ w1))
  let okSort12 := (!(aboveM0 a b 1 == aboveM0 a b 2 && aboveM1 a 1 == aboveM1 a 2) || decide (w1 ≤ w2))
  let okSort23 := (!(aboveM0 a b 2 == aboveM0 a b 3 && aboveM1 a 2 == aboveM1 a 3) || decide (w2 ≤ w3))
  okU0 && okU1 && okW0 && okW1 && okW2 && okW3 && okMin && okM0 && okM1 && okSort01 && okSort12 && okSort23

private def checkOne (a b u0 u1 w0 w1 w2 w3 : ℕ) : Bool :=
  if validVec a b u0 u1 w0 w1 w2 w3 then
    checkOrd24 (evalShape a b (vec6 u0 u1 w0 w1 w2 w3))
  else true

private def all4 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3

private lemma all4_true {f : ℕ → Bool} (h : all4 f = true) {x : ℕ} (hx : x < 4) : f x = true := by
  unfold all4 at h
  simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def checkShape (a b : ℕ) : Bool :=
  all4 fun u0 => all4 fun u1 => all4 fun w0 => all4 fun w1 => all4 fun w2 => all4 fun w3 =>
    checkOne a b u0 u1 w0 w1 w2 w3

private lemma cert_0_0 : checkShape 0 0 = true := by decide
private lemma cert_1_0 : checkShape 1 0 = true := by decide
private lemma cert_1_1 : checkShape 1 1 = true := by decide
private lemma cert_2_0 : checkShape 2 0 = true := by decide
private lemma cert_2_1 : checkShape 2 1 = true := by decide
private lemma cert_2_2 : checkShape 2 2 = true := by decide
private lemma cert_3_0 : checkShape 3 0 = true := by decide
private lemma cert_3_1 : checkShape 3 1 = true := by decide
private lemma cert_4_0 : checkShape 4 0 = true := by decide

private lemma cert_shape {a b : ℕ} (hba : b ≤ a) (hab : a + b ≤ 4) :
    checkShape a b = true := by
  rcases (by omega :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
    (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 0)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cert_0_0
  · exact cert_1_0
  · exact cert_1_1
  · exact cert_2_0
  · exact cert_2_1
  · exact cert_2_2
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_4_0

private lemma perm4_mem_perms4 (ord : Equiv.Perm (Fin 4)) :
    (ord 0, ord 1, ord 2, ord 3) ∈ perms4 := by
  revert ord; decide

private lemma cert_all {a b : ℕ} (hba : b ≤ a) (hab : a + b ≤ 4)
    {u : Fin 6 → ℕ} (hu : ∀ k : Fin 6, u k < 4)
    (hvalid : validVec a b (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = true)
    (ord : Equiv.Perm (Fin 4)) :
    let fc := evalShape a b u
    pairCnt fc (ord 0) (ord 1) + pairCnt fc (ord 1) (ord 2) + pairCnt fc (ord 2) (ord 3) ≤
      2 * fc.tot := by
  have hsh := cert_shape hba hab
  have h1 := all4_true hsh (hu 0)
  have h2 := all4_true h1 (hu 1)
  have h3 := all4_true h2 (hu 2)
  have h4 := all4_true h3 (hu 3)
  have h5 := all4_true h4 (hu 4)
  have h6 := all4_true h5 (hu 5)
  unfold checkOne at h6
  rw [if_pos hvalid] at h6
  have hvec : vec6 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u := by
    funext k; fin_cases k <;> rfl
  rw [hvec] at h6
  unfold checkOrd24 at h6
  have hmem := (List.all_eq_true.mp h6) (ord 0, ord 1, ord 2, ord 3) (perm4_mem_perms4 ord)
  exact of_decide_eq_true hmem

/- ### Section 2: Linear extensions, equivalence with `F`, and strict preference order -/

open scoped Classical

private def IsLinExt {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) : Prop :=
  ∀ i j, e i ≤ e j → i ≤ j

private noncomputable def linExt (α : Type*) [Fintype α] [PartialOrder α] :
    Finset (Fin (Fintype.card α) ≃ α) :=
  univ.filter IsLinExt

private lemma mem_linExt {α : Type*} [Fintype α] [PartialOrder α]
    {e : Fin (Fintype.card α) ≃ α} :
    e ∈ linExt α ↔ ∀ i j, e i ≤ e j → i ≤ j := by
  simp [linExt, IsLinExt]

private lemma isLinExt_iff_symm_mono {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) :
    e ∈ linExt α ↔ ∀ x y : α, x ≤ y → e.symm x ≤ e.symm y := by
  rw [mem_linExt]
  constructor
  · intro h x y hxy
    have := h (e.symm x) (e.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this hxy
  · intro h i j hij
    have := h (e i) (e j) hij
    simpa only [Equiv.symm_apply_apply] using this

private lemma linExt_nonempty_aux :
    ∀ (n : ℕ) (α : Type*) [Fintype α] [PartialOrder α],
      Fintype.card α = n → (linExt α).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro α _ _ hcard
    let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    refine ⟨e, mem_linExt.mpr fun i _ _ => ?_⟩
    omega
  | succ k ih =>
    intro α _ _ hcard
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, _, hm_min⟩ := (Set.toFinite (Set.univ : Set α)).exists_minimal Set.univ_nonempty
    let β := {x : α // x ≠ m}
    have hβ : Fintype.card β = k := by
      have h1 := Fintype.card_subtype_compl (fun x : α => x = m)
      have h2 : Fintype.card {x : α // x = m} = 1 := Fintype.card_unique
      change Fintype.card β = Fintype.card α - Fintype.card {x : α // x = m} at h1
      omega
    obtain ⟨e', he'⟩ := ih β hβ
    rw [mem_linExt] at he'
    let toF : Fin (k + 1) → α := fun i =>
      if h : i.val = 0 then m
      else (e' ⟨i.val - 1, by omega⟩).val
    have h_inj : Function.Injective toF := by
      intro i j hij
      dsimp only [toF] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact ((e' ⟨j.val - 1, by omega⟩).property hij.symm).elim
      · exact ((e' ⟨i.val - 1, by omega⟩).property hij).elim
      · have hsub : e' ⟨i.val - 1, by omega⟩ = e' ⟨j.val - 1, by omega⟩ := Subtype.ext hij
        have hidx := e'.injective hsub
        have : i.val - 1 = j.val - 1 := congrArg Fin.val hidx
        exact Fin.ext (by omega)
    have h_bij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨h_inj, by simp [hcard]⟩
    let e : Fin (Fintype.card α) ≃ α := (finCongr hcard).trans (Equiv.ofBijective toF h_bij)
    refine ⟨e, mem_linExt.mpr fun i j hij => ?_⟩
    change toF ⟨i.val, by omega⟩ ≤ toF ⟨j.val, by omega⟩ at hij
    dsimp only [toF] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exfalso
      have hle := hm_min (Set.mem_univ _) hij
      exact (e' ⟨i.val - 1, by omega⟩).property (le_antisymm hij hle)
    · have hle := he' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij
      have hval : i.val - 1 ≤ j.val - 1 := Fin.le_iff_val_le_val.mp hle
      exact Fin.le_iff_val_le_val.mpr (by omega)

private lemma linExt_nonempty (α : Type*) [Fintype α] [PartialOrder α] :
    (linExt α).Nonempty :=
  linExt_nonempty_aux (Fintype.card α) α rfl

private lemma F_ncard_and_lt_eq {P : Type} [Fintype P] [PartialOrder P]
    (F : Set (P →o ℕ)) (hall : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    F.ncard = (linExt P).card ∧
    ∀ x y : P, {f ∈ F | f x < f y}.ncard =
      ((linExt P).filter fun e => e.symm x < e.symm y).card := by
  have hnc : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
  let φ : ∀ e, e ∈ linExt P → (P →o ℕ) := fun e he =>
    ⟨fun x => (e.symm x).val + 1, fun a b hab =>
      Nat.add_le_add_right (Fin.le_iff_val_le_val.mp
        ((isLinExt_iff_symm_mono e).mp he a b hab)) 1⟩
  have hφ_mem : ∀ e (he : e ∈ linExt P), φ e he ∈ F := by
    intro e he
    rw [hall, hnc]
    ext k
    change (∃ x : P, (e.symm x).val + 1 = k) ↔ 1 ≤ k ∧ k ≤ Fintype.card P
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨by omega, (e.symm x).isLt⟩
    · rintro ⟨h1, h2⟩
      refine ⟨e ⟨k - 1, by omega⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      omega
  have hφ_inj : ∀ e₁ (h₁ : e₁ ∈ linExt P) e₂ (h₂ : e₂ ∈ linExt P),
      φ e₁ h₁ = φ e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hEq
    apply Equiv.symm_bijective.injective
    ext x
    have hx := congrArg (fun f : P →o ℕ => f x) hEq
    change (e₁.symm x).val + 1 = (e₂.symm x).val + 1 at hx
    omega
  have hφ_surj : ∀ f ∈ F, ∃ e, ∃ he : e ∈ linExt P, φ e he = f := by
    intro f hf
    have hrange : Set.range f = Set.Icc 1 (Fintype.card P) := hnc ▸ (hall f).mp hf
    have hbd : ∀ x : P, 1 ≤ f x ∧ f x ≤ Fintype.card P := fun x =>
      Set.mem_Icc.mp (hrange ▸ Set.mem_range_self x)
    let g : P → Fin (Fintype.card P) := fun x => ⟨f x - 1, by have := hbd x; omega⟩
    have hsurj : Function.Surjective g := by
      intro i
      have hi : i.val + 1 ∈ Set.range f := by
        rw [hrange, Set.mem_Icc]
        exact ⟨by omega, i.isLt⟩
      obtain ⟨x, hx⟩ := hi
      refine ⟨x, Fin.ext ?_⟩
      dsimp [g]
      omega
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp⟩
    let e : Fin (Fintype.card P) ≃ P := (Equiv.ofBijective g hbij).symm
    have he_symm : ∀ x : P, (e.symm x).val = f x - 1 := fun x => rfl
    have he : e ∈ linExt P := by
      rw [isLinExt_iff_symm_mono]
      intro a b hab
      have hfab := f.monotone hab
      have ha := hbd a
      have hb := hbd b
      exact Fin.le_iff_val_le_val.mpr (by rw [he_symm, he_symm]; omega)
    refine ⟨e, he, ?_⟩
    ext x
    change (e.symm x).val + 1 = f x
    have hx := hbd x
    rw [he_symm]
    omega
  have hF_eq : F.ncard = (linExt P).card := by
    rw [← Set.ncard_coe_finset (linExt P)]
    symm
    refine Set.ncard_congr (fun e he => φ e (Finset.mem_coe.mp he))
      (fun e he => hφ_mem e (Finset.mem_coe.mp he))
      (fun e₁ e₂ h₁ h₂ hEq => hφ_inj e₁ (Finset.mem_coe.mp h₁) e₂ (Finset.mem_coe.mp h₂) hEq) ?_
    intro f hf
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    exact ⟨e, Finset.mem_coe.mpr he, rfl⟩
  refine ⟨hF_eq, fun x y => ?_⟩
  rw [← Set.ncard_coe_finset ((linExt P).filter fun e => e.symm x < e.symm y)]
  symm
  refine Set.ncard_congr
    (fun e he => φ e (mem_filter.mp (Finset.mem_coe.mp he)).1)
    (fun e he => ?_) (fun e₁ e₂ h₁ h₂ hEq => ?_) ?_
  · have hmem := mem_filter.mp (Finset.mem_coe.mp he)
    refine ⟨hφ_mem e hmem.1, ?_⟩
    change (e.symm x).val + 1 < (e.symm y).val + 1
    have hlt := Fin.lt_def.mp hmem.2
    omega
  · exact hφ_inj e₁ (mem_filter.mp (Finset.mem_coe.mp h₁)).1
      e₂ (mem_filter.mp (Finset.mem_coe.mp h₂)).1 hEq
  · rintro f ⟨hf, hxy⟩
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    change (e.symm x).val + 1 < (e.symm y).val + 1 at hxy
    refine ⟨e, Finset.mem_coe.mpr (mem_filter.mpr ⟨he, Fin.lt_def.mpr (by omega)⟩), rfl⟩

private noncomputable def ltCnt {P : Type} [Fintype P] [PartialOrder P] (x y : P) : ℕ :=
  ((linExt P).filter fun e => e.symm x < e.symm y).card

private lemma ltCnt_add_symm {P : Type} [Fintype P] [PartialOrder P] {x y : P} (hne : x ≠ y) :
    ltCnt x y + ltCnt y x = (linExt P).card := by
  unfold ltCnt
  have hdisj : Disjoint ((linExt P).filter fun e => e.symm x < e.symm y)
      ((linExt P).filter fun e => e.symm y < e.symm x) := by
    rw [disjoint_filter]
    intro e _ h1 h2
    exact lt_asymm h1 h2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    rcases lt_trichotomy (e.symm x) (e.symm y) with h | h | h
    · exact Or.inl ⟨he, h⟩
    · exact (hne (e.symm.injective h)).elim
    · exact Or.inr ⟨he, h⟩

private lemma ltCnt_gap {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (x y : P) :
    3 * ltCnt x y < (linExt P).card ∨ 2 * (linExt P).card < 3 * ltCnt x y := by
  have hpos : 0 < (linExt P).card := card_pos.mpr (linExt_nonempty P)
  have hposQ : (0 : ℚ) < ((linExt P).card : ℚ) := by exact_mod_cast hpos
  by_contra h
  push Not at h
  apply hno x y
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hposQ]
    have h1 : ((linExt P).card : ℚ) ≤ 3 * (ltCnt x y : ℚ) := by exact_mod_cast h.1
    linarith
  · rw [div_le_iff₀ hposQ]
    have h2 : 3 * (ltCnt x y : ℚ) ≤ 2 * ((linExt P).card : ℚ) := by exact_mod_cast h.2
    linarith

private lemma pref_trans {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    {x y z : P}
    (hxy : 2 * (linExt P).card < 3 * ltCnt x y)
    (hyz : 2 * (linExt P).card < 3 * ltCnt y z) :
    2 * (linExt P).card < 3 * ltCnt x z := by
  let A := (linExt P).filter fun e => e.symm x < e.symm y
  let B := (linExt P).filter fun e => e.symm y < e.symm z
  let C := (linExt P).filter fun e => e.symm x < e.symm z
  have hsub : A ∩ B ⊆ C := by
    intro e he
    rw [mem_inter, mem_filter, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, lt_trans he.1.2 he.2.2⟩
  have hunion : (A ∪ B).card ≤ (linExt P).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinter : (A ∩ B).card ≤ C.card := card_le_card hsub
  have hui := card_union_add_card_inter A B
  have hA : A.card = ltCnt x y := rfl
  have hB : B.card = ltCnt y z := rfl
  have hC : C.card = ltCnt x z := rfl
  rcases ltCnt_gap hno x z with hlt | hgt
  · omega
  · exact hgt

private lemma sort_finset_by_pref {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (S : Finset P) :
    ∃ f : Fin S.card ↪ P,
      (∀ i, f i ∈ S) ∧
      (∀ i j : Fin S.card, i < j → 2 * (linExt P).card < 3 * ltCnt (f i) (f j)) := by
  let rel : P → P → Prop := fun x y => x = y ∨ 2 * (linExt P).card < 3 * ltCnt x y
  have htotal : ∀ a b : P, rel a b ∨ rel b a := by
    intro a b
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · have hsum := ltCnt_add_symm hab
      rcases ltCnt_gap hno a b with h1 | h2
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (Or.inr h2)
  have htrans : ∀ a b c : P, rel a b → rel b c → rel a c := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (pref_trans hno h1 h2)
  have hanti : ∀ a b : P, rel a b → rel b a → a = b := by
    intro a b h1 h2
    by_contra hne
    have hsum := ltCnt_add_symm hne
    rcases h1 with rfl | h1'
    · exact hne rfl
    rcases h2 with rfl | h2'
    · exact hne rfl
    omega
  have : Std.Total rel := ⟨htotal⟩
  have : IsTrans P rel := ⟨htrans⟩
  have : Std.Antisymm rel := ⟨hanti⟩
  let l := S.sort rel
  have hl_len : l.length = S.card := S.length_sort rel
  have hl_nd : l.Nodup := S.sort_nodup rel
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun _ => S.mem_sort rel
  have hl_pw : l.Pairwise rel := S.pairwise_sort rel
  refine ⟨⟨fun i => l.get (i.cast hl_len.symm), fun i j hij => ?_⟩, ?_, ?_⟩
  · have hEq := (List.Nodup.get_inj_iff hl_nd).mp hij
    have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq
    exact Fin.ext hv
  · intro i
    exact (hl_mem _).mp (List.get_mem l _)
  · intro i j hij
    have hrel := List.pairwise_iff_get.mp hl_pw (i.cast hl_len.symm) (j.cast hl_len.symm) hij
    rcases hrel with hEq | hlt
    · exfalso
      have hEq' := (List.Nodup.get_inj_iff hl_nd).mp hEq
      have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq'
      exact (Fin.lt_def.mp hij).ne hv
    · exact hlt

/- ### Section 3: Down-set deletion and exact insertion bijection -/

section DownSetInsertion

variable {P : Type} [Fintype P] [PartialOrder P]
variable {r : ℕ} (m : Fin r ↪ P)

private abbrev Rest (m : Fin r ↪ P) := {x : P // x ∉ Set.range m}

omit [PartialOrder P] in
private lemma card_rest_add : Fintype.card (Rest m) + r = Fintype.card P := by
  have h1 := Fintype.card_subtype_compl (fun x : P => x ∈ Set.range m)
  have h2 : Fintype.card {x : P // x ∈ Set.range m} = r := by
    rw [Fintype.card_of_subtype (univ.image m) (by intro x; simp [Set.mem_range])]
    rw [card_image_of_injective _ m.injective, card_fin]
  have h3 : Fintype.card {x : P // x ∈ Set.range m} ≤ Fintype.card P :=
    Fintype.card_subtype_le _
  change Fintype.card (Rest m) = Fintype.card P - Fintype.card {x : P // x ∈ Set.range m} at h1
  omega

private noncomputable def gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) : ℕ :=
  let S := ((univ.filter fun j : Fin (Fintype.card (Rest m)) => m t ≤ (g j).val).image Fin.val) ∪
    {Fintype.card (Rest m)}
  S.min' (by simp [S])

private lemma gapBound_le_q (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) :
    gapBound m g t ≤ Fintype.card (Rest m) := by
  unfold gapBound
  exact min'_le _ _ (by simp)

private lemma le_gapBound_iff (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) (k : ℕ) :
    k ≤ gapBound m g t ↔ k ≤ Fintype.card (Rest m) ∧
      ∀ j : Fin (Fintype.card (Rest m)), m t ≤ (g j).val → k ≤ j.val := by
  unfold gapBound
  rw [le_min'_iff]
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact ⟨h _ (Or.inr rfl), fun j hj => h j.val (Or.inl ⟨j, hj, rfl⟩)⟩
  · rintro ⟨hq, hall⟩ y (⟨j, hj, rfl⟩ | rfl)
    · exact hall j hj
    · exact hq

private lemma gapBound_mono (g : Fin (Fintype.card (Rest m)) ≃ Rest m) {t s : Fin r}
    (hts : m t ≤ m s) : gapBound m g t ≤ gapBound m g s := by
  rw [le_gapBound_iff]
  refine ⟨gapBound_le_q m g t, fun j hj => ?_⟩
  exact ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 j (hts.trans hj)

private lemma not_le_of_lt_gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (j : Fin (Fintype.card (Rest m))) (hlt : j.val < gapBound m g t) :
    ¬ m t ≤ (g j).val := by
  intro hle
  have := ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 j hle
  omega

private noncomputable def insFinset (q : ℕ) (b : Fin r → ℕ) :
    Finset ((Fin r → Fin (q + 1)) × Equiv.Perm (Fin r)) :=
  univ.filter fun x =>
    (∀ t, (x.1 t).val ≤ b t) ∧
    (∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j)) ∧
    (∀ t s : Fin r, m t ≤ m s → x.2.symm t ≤ x.2.symm s)

private def insPos {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) : Fin r ↪ Fin (q + r) :=
  ⟨fun t => ⟨(gs t).val + (p.symm t).val, by have := (gs t).isLt; have := (p.symm t).isLt; omega⟩,
   by
     intro t₁ t₂ hEq
     have hv : (gs t₁).val + (p.symm t₁).val = (gs t₂).val + (p.symm t₂).val := congrArg Fin.val hEq
     rcases lt_trichotomy (p.symm t₁) (p.symm t₂) with hlt | heq | hgt
     · have hm1 := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
       simp only [Equiv.apply_symm_apply] at hm1
       have hltv := Fin.lt_def.mp hlt
       omega
     · exact p.symm.injective heq
     · have hm2 := Fin.le_iff_val_le_val.mp (hmono _ _ hgt.le)
       simp only [Equiv.apply_symm_apply] at hm2
       have hgtv := Fin.lt_def.mp hgt
       omega⟩

private lemma insPos_lt_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    insPos gs p hmono t₁ < insPos gs p hmono t₂ ↔ p.symm t₁ < p.symm t₂ := by
  constructor
  · intro hlt
    have hv : (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val :=
      Fin.lt_def.mp hlt
    by_contra hge
    have hle : p.symm t₂ ≤ p.symm t₁ := not_lt.mp hge
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hle)
    simp only [Equiv.apply_symm_apply] at hm
    have hlev := Fin.le_iff_val_le_val.mp hle
    omega
  · intro hlt
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
    simp only [Equiv.apply_symm_apply] at hm
    have hltv := Fin.lt_def.mp hlt
    exact Fin.lt_def.mpr (by change (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val; omega)

private lemma rest_card_of_emb {q : ℕ} (φ : Fin r ↪ Fin (q + r)) :
    (univ \ univ.image φ).card = q := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
  omega

private lemma rest_emb_lt_insPos_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) (j : Fin q) :
    let φ := insPos gs p hmono
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    emb j < φ t ↔ j.val < (gs t).val := by
  intro φ emb
  let Slt := univ.filter fun k : Fin (q + r) => k < φ t
  let Simg := Slt ∩ univ.image φ
  let Srest := Slt ∩ (univ \ univ.image φ)
  have hSlt_card : Slt.card = (φ t).val := by
    have : Slt.card = (range (φ t).val).card := by
      refine card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, lt_trans ha (φ t).isLt⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr ha⟩, rfl⟩
    rw [this, card_range]
  have hSimg_card : Simg.card = (p.symm t).val := by
    have : Simg.card = (range (p.symm t).val).card := by
      refine card_bij (fun k hk => (p.symm (Classical.choose (mem_image.mp (mem_inter.mp hk).2))).val) ?_ ?_ ?_
      · intro k hk
        have hmem := mem_inter.mp hk
        have hch := Classical.choose_spec (mem_image.mp hmem.2)
        have hlt : φ (Classical.choose (mem_image.mp hmem.2)) < φ t := by
          rw [hch.2]; exact (mem_filter.mp hmem.1).2
        rw [insPos_lt_iff] at hlt
        exact mem_range.mpr (Fin.lt_def.mp hlt)
      · intro k₁ h₁ k₂ h₂ hEq
        have hc₁ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₁).2)
        have hc₂ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₂).2)
        have ht : Classical.choose (mem_image.mp (mem_inter.mp h₁).2) =
            Classical.choose (mem_image.mp (mem_inter.mp h₂).2) :=
          p.symm.injective (Fin.ext hEq)
        rw [← hc₁.2, ← hc₂.2, ht]
      · intro a ha
        rw [mem_range] at ha
        let s : Fin r := p ⟨a, lt_trans ha (p.symm t).isLt⟩
        have hs_lt : φ s < φ t := by
          rw [insPos_lt_iff]
          simp only [s, Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr ha
        have hmem : φ s ∈ Simg :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs_lt⟩, mem_image_of_mem _ (mem_univ _)⟩
        refine ⟨φ s, hmem, ?_⟩
        have hch := Classical.choose_spec (mem_image.mp (mem_inter.mp hmem).2)
        have hs_eq : Classical.choose (mem_image.mp (mem_inter.mp hmem).2) = s := φ.injective hch.2
        rw [hs_eq]
        simp [s]
    rw [this, card_range]
  have hSlt_split : Slt = Simg ∪ Srest := by
    ext k
    simp only [Simg, Srest, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hS_disj : Disjoint Simg Srest := by
    rw [disjoint_left]
    intro k h1 h2
    exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  have hSrest_card : Srest.card = (gs t).val := by
    have := card_union_of_disjoint hS_disj
    rw [← hSlt_split, hSlt_card, hSimg_card] at this
    change (gs t).val + (p.symm t).val = (p.symm t).val + Srest.card at this
    omega
  have hemb_mem : ∀ i : Fin q, emb i ∈ univ \ univ.image φ := fun i =>
    orderEmbOfFin_mem _ (rest_card_of_emb φ) i
  have hSrest_eq : Srest = (univ.filter fun i : Fin q => emb i < φ t).image emb := by
    ext k
    simp only [Srest, Slt, mem_inter, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hklt, hkrest⟩
      have hrange : k ∈ Set.range emb := by
        rw [range_orderEmbOfFin]
        exact hkrest
      obtain ⟨i, rfl⟩ := hrange
      exact ⟨i, hklt, rfl⟩
    · rintro ⟨i, hilt, rfl⟩
      exact ⟨hilt, hemb_mem i⟩
  have hfilt_card : (univ.filter fun i : Fin q => emb i < φ t).card = (gs t).val := by
    rw [← card_image_of_injective _ emb.injective, ← hSrest_eq, hSrest_card]
  have hfilt_eq : (univ.filter fun i : Fin q => emb i < φ t) =
      univ.filter fun i : Fin q => i.val < (gs t).val := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have hsub : (univ.filter fun u : Fin q => u ≤ i) ⊆ univ.filter fun u : Fin q => emb u < φ t := by
        intro u hu
        rw [mem_filter] at hu ⊢
        exact ⟨mem_univ _, lt_of_le_of_lt (emb.monotone hu.2) hi.2⟩
      have hc1 : (univ.filter fun u : Fin q => u ≤ i).card = i.val + 1 := by
        have : (univ.filter fun u : Fin q => u ≤ i).card = (range (i.val + 1)).card := by
          refine card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (mem_filter.mp hu).2))
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩, rfl⟩
        rw [this, card_range]
      have hc2 := card_le_card hsub
      rw [hc1, hfilt_card] at hc2
      omega
    · rw [hfilt_card]
      have hgs_le : (gs t).val ≤ q := Nat.le_of_lt_succ (gs t).isLt
      have hc : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (gs t).val := by
        have : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (range (gs t).val).card := by
          refine card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
        rw [this, card_range]
      rw [hc]
  have := Finset.ext_iff.mp hfilt_eq j
  simpa only [mem_filter, mem_univ, true_and] using this

private noncomputable def mergeExt
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) :
    Fin (Fintype.card P) ≃ P := by
  let q := Fintype.card (Rest m)
  let φ := insPos gs p hmono
  let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
  let toPos : P → Fin (q + r) := fun x =>
    if h : x ∈ Set.range m then φ (Classical.choose h)
    else emb (g.symm ⟨x, h⟩)
  have h_inj : Function.Injective toPos := by
    intro x y hxy
    dsimp only [toPos] at hxy
    split_ifs at hxy with hx hy hy
    · have ht := φ.injective hxy
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, ht]
    · exfalso
      have h1 : φ (Classical.choose hx) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨y, hy⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · exfalso
      have h1 : φ (Classical.choose hy) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨x, hx⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [← hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · have hEq := g.symm.injective (emb.injective hxy)
      exact congrArg Subtype.val hEq
  have h_bij : Function.Bijective toPos :=
    (Fintype.bijective_iff_injective_and_card toPos).mpr
      ⟨h_inj, by simp only [Fintype.card_fin]; exact (card_rest_add m).symm⟩
  exact (finCongr (card_rest_add m).symm).trans (Equiv.ofBijective toPos h_bij).symm

omit [PartialOrder P] in
private lemma mergeExt_symm_m
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) :
    ((mergeExt m g gs p hmono).symm (m t)).val = (insPos gs p hmono t).val := by
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  have hm_mem : m t ∈ Set.range m := ⟨t, rfl⟩
  rw [dif_pos hm_mem]
  have hch : Classical.choose hm_mem = t := m.injective (Classical.choose_spec hm_mem)
  rw [hch]

omit [PartialOrder P] in
private lemma mergeExt_symm_rest
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (j : Fin (Fintype.card (Rest m))) :
    ((mergeExt m g gs p hmono).symm (g j).val).val =
      ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono)) j).val := by
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  rw [dif_neg (g j).property]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]

omit [PartialOrder P] in
private lemma mergeExt_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    (mergeExt m g gs p hmono).symm (m t₁) < (mergeExt m g gs p hmono).symm (m t₂) ↔
      p.symm t₁ < p.symm t₂ := by
  rw [Fin.lt_def, mergeExt_symm_m, mergeExt_symm_m, ← Fin.lt_def,
    insPos_lt_iff]

omit [PartialOrder P] in
private lemma mergeExt_rest_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (j : Fin (Fintype.card (Rest m))) (t : Fin r) :
    (mergeExt m g gs p hmono).symm (g j).val < (mergeExt m g gs p hmono).symm (m t) ↔
      j.val < (gs t).val := by
  rw [Fin.lt_def, mergeExt_symm_rest, mergeExt_symm_m, ← Fin.lt_def]
  exact rest_emb_lt_insPos_iff gs p hmono t j

private lemma mergeExt_mem_linExt (hdown : ∀ t : Fin r, ∀ y : P, y < m t → y ∈ Set.range m)
    {g : Fin (Fintype.card (Rest m)) ≃ Rest m} (hg : g ∈ linExt (Rest m))
    {gs : Fin r → Fin (Fintype.card (Rest m) + 1)} {p : Equiv.Perm (Fin r)}
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (hbd : ∀ t, (gs t).val ≤ gapBound m g t)
    (hord : ∀ t s : Fin r, m t ≤ m s → p.symm t ≤ p.symm s) :
    mergeExt m g gs p hmono ∈ linExt P := by
  rw [isLinExt_iff_symm_mono]
  intro x y hxy
  by_cases hx : x ∈ Set.range m
  · obtain ⟨t, rfl⟩ := hx
    by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le (hord t s hxy) with hEq | hlt
      · have hts : t = s := p.symm.injective hEq
        rw [hts]
      · exact le_of_lt ((mergeExt_lt_m_iff m g gs p hmono t s).mpr hlt)
    · let j := g.symm ⟨y, hy⟩
      have hj : (g j).val = y := by simp [j]
      rw [← hj] at hxy ⊢
      have hle := ((le_gapBound_iff m g t (gs t).val).mp (hbd t)).2 j hxy
      have hnotlt : ¬ (mergeExt m g gs p hmono).symm (g j).val <
          (mergeExt m g gs p hmono).symm (m t) := by
        rw [mergeExt_rest_lt_m_iff]
        omega
      exact le_of_not_gt hnotlt
  · by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le hxy with hEq | hlt
      · exact (hx ⟨s, hEq.symm⟩).elim
      · exact (hx (hdown s x hlt)).elim
    · let jx := g.symm ⟨x, hx⟩
      let jy := g.symm ⟨y, hy⟩
      have hgx : (g jx).val = x := by simp [jx]
      have hgy : (g jy).val = y := by simp [jy]
      have hle_j : jx ≤ jy :=
        (isLinExt_iff_symm_mono g).mp hg (⟨x, hx⟩ : Rest m) (⟨y, hy⟩ : Rest m) hxy
      rw [Fin.le_iff_val_le_val, ← hgx, ← hgy, mergeExt_symm_rest, mergeExt_symm_rest,
        ← Fin.le_iff_val_le_val]
      exact ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono))).monotone hle_j

private lemma sum_linExt_eq_sigma_ins (hdown : ∀ t : Fin r, ∀ y : P, y < m t → y ∈ Set.range m)
    (W : (Fin (Fintype.card P) ≃ P) → ℕ) :
    ∑ e ∈ linExt P, W e =
      ∑ g ∈ linExt (Rest m),
        ∑ x ∈ insFinset m (Fintype.card (Rest m)) (gapBound m g),
          if hx : ∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
            W (mergeExt m g x.1 x.2 hx)
          else 0 := by
  rw [← Finset.sum_sigma (linExt (Rest m)) (fun g => insFinset m (Fintype.card (Rest m)) (gapBound m g))
    (fun s => if hx : ∀ i j : Fin r, i ≤ j → s.2.1 (s.2.2 i) ≤ s.2.1 (s.2.2 j) then
      W (mergeExt m s.1 s.2.1 s.2.2 hx) else 0)]
  symm
  refine sum_bij (fun s hs =>
    mergeExt m s.1 s.2.1 s.2.2 (mem_filter.mp (mem_sigma.mp hs).2).2.2.1) ?_ ?_ ?_ ?_
  · intro s hs
    have h1 := (mem_sigma.mp hs).1
    have h2 := (mem_filter.mp (mem_sigma.mp hs).2).2
    exact mergeExt_mem_linExt m hdown h1 h2.2.1 h2.1 h2.2.2
  · intro s₁ h₁ s₂ h₂ hEq
    have hm₁ := (mem_filter.mp (mem_sigma.mp h₁).2).2.2.1
    have hm₂ := (mem_filter.mp (mem_sigma.mp h₂).2).2.2.1
    have hp : s₁.2.2 = s₂.2.2 := by
      apply Equiv.symm_bijective.injective
      ext t
      have hord : ∀ t₁ t₂ : Fin r, s₁.2.2.symm t₁ < s₁.2.2.symm t₂ ↔ s₂.2.2.symm t₁ < s₂.2.2.symm t₂ := by
        intro t₁ t₂
        rw [← mergeExt_lt_m_iff m s₁.1 s₁.2.1 s₁.2.2 hm₁, hEq,
          mergeExt_lt_m_iff m s₂.1 s₂.2.1 s₂.2.2 hm₂]
      have hcard_lt : ∀ p : Equiv.Perm (Fin r), (univ.filter fun u : Fin r => p.symm u < p.symm t).card =
          (p.symm t).val := by
        intro p
        have : (univ.filter fun u : Fin r => p.symm u < p.symm t).card = (range (p.symm t).val).card := by
          refine card_bij (fun u _ => (p.symm u).val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hu).2)
          · intro u₁ _ u₂ _ h; exact p.symm.injective (Fin.ext h)
          · intro a ha; rw [mem_range] at ha
            exact ⟨p ⟨a, lt_trans ha (p.symm t).isLt⟩,
              mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, ha]⟩, by simp⟩
        rw [this, card_range]
      rw [← hcard_lt s₁.2.2, ← hcard_lt s₂.2.2]
      congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hord]
    have hgs : s₁.2.1 = s₂.2.1 := by
      funext t
      have hv1 := mergeExt_symm_m m s₁.1 s₁.2.1 s₁.2.2 hm₁ t
      have hv2 := mergeExt_symm_m m s₂.1 s₂.2.1 s₂.2.2 hm₂ t
      rw [hEq] at hv1
      have : (insPos s₁.2.1 s₁.2.2 hm₁ t).val = (insPos s₂.2.1 s₂.2.2 hm₂ t).val := hv1.symm.trans hv2
      change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val at this
      rw [hp] at this
      exact Fin.ext (by omega)
    have hg : s₁.1 = s₂.1 := by
      ext j
      have hpos : (mergeExt m s₁.1 s₁.2.1 s₁.2.2 hm₁).symm (s₁.1 j).val =
          (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm (s₂.1 j).val := by
        apply Fin.ext
        rw [mergeExt_symm_rest, mergeExt_symm_rest]
        have hφ : insPos s₁.2.1 s₁.2.2 hm₁ = insPos s₂.2.1 s₂.2.2 hm₂ := by
          ext t
          change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val
          rw [hgs, hp]
        simp only [hφ]
      rw [hEq] at hpos
      exact (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm.injective hpos
    exact Sigma.ext hg (heq_of_eq (Prod.ext hgs hp))
  · intro e he
    let q := Fintype.card (Rest m)
    let φ : Fin r ↪ Fin (q + r) :=
      ⟨fun t => (e.symm (m t)).cast (card_rest_add m).symm,
       fun t₁ t₂ hEq => m.injective (e.symm.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
    let img := univ.image φ
    have himg_card : img.card = r := by
      rw [card_image_of_injective _ φ.injective, card_fin]
    let ord := img.orderEmbOfFin himg_card
    have hord_mem : ∀ i : Fin r, ∃ t : Fin r, φ t = ord i := by
      intro i
      have := orderEmbOfFin_mem img himg_card i
      obtain ⟨t, _, ht⟩ := mem_image.mp this
      exact ⟨t, ht⟩
    let pFun : Fin r → Fin r := fun i => Classical.choose (hord_mem i)
    have hp_spec : ∀ i, φ (pFun i) = ord i := fun i => Classical.choose_spec (hord_mem i)
    have hp_inj : Function.Injective pFun := by
      intro i j hEq
      have : ord i = ord j := by rw [← hp_spec i, ← hp_spec j, hEq]
      exact ord.injective this
    let p : Equiv.Perm (Fin r) := Equiv.ofBijective pFun
      ((Fintype.bijective_iff_injective_and_card pFun).mpr ⟨hp_inj, rfl⟩)
    have hp_ord : ∀ i : Fin r, φ (p i) = ord i := hp_spec
    have hp_m_ord : ∀ t s : Fin r, m t ≤ m s → p.symm t ≤ p.symm s := by
      intro t s hts
      have hle_e := (isLinExt_iff_symm_mono e).mp he (m t) (m s) hts
      have hle_φ : φ t ≤ φ s := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle_e)
      have hle_o : ord (p.symm t) ≤ ord (p.symm s) := by
        rwa [← hp_ord (p.symm t), ← hp_ord (p.symm s), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ord.le_iff_le.mp hle_o
    have hgs_bound : ∀ t : Fin r, (p.symm t).val ≤ (φ t).val ∧ (φ t).val - (p.symm t).val ≤ q := by
      intro t
      have hlt_le : (p.symm t).val ≤ (φ t).val := by
        have hsub : (range (p.symm t).val).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            range (φ t).val := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_range] at ha ⊢
          have har : a < r := lt_trans ha (p.symm t).isLt
          rw [dif_pos har]
          have hlt : ord ⟨a, har⟩ < ord (p.symm t) := ord.strictMono (Fin.lt_def.mpr ha)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact Fin.lt_def.mp hlt
        have hcard := card_le_card hsub
        rw [card_range, card_image_of_injOn] at hcard
        · rwa [card_range] at hcard
        · intro a ha b hb hEq
          rw [mem_coe, mem_range] at ha hb
          have har : a < r := lt_trans ha (p.symm t).isLt
          have hbr : b < r := lt_trans hb (p.symm t).isLt
          dsimp only at hEq
          rw [dif_pos har, dif_pos hbr] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have hgt_le : r - 1 - (p.symm t).val ≤ q + r - 1 - (φ t).val := by
        have hsub : (Ioo (p.symm t).val r).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            Ioo (φ t).val (q + r) := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_Ioo] at ha ⊢
          rw [dif_pos ha.2]
          have hlt : ord (p.symm t) < ord ⟨a, ha.2⟩ := ord.strictMono (Fin.lt_def.mpr ha.1)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact ⟨Fin.lt_def.mp hlt, (ord ⟨a, ha.2⟩).isLt⟩
        have hcard := card_le_card hsub
        rw [Nat.card_Ioo, card_image_of_injOn] at hcard
        · rw [Nat.card_Ioo] at hcard; omega
        · intro a ha b hb hEq
          rw [mem_coe, mem_Ioo] at ha hb
          dsimp only at hEq
          rw [dif_pos ha.2, dif_pos hb.2] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have := (φ t).isLt
      have := (p.symm t).isLt
      omega
    let gs : Fin r → Fin (q + 1) := fun t => ⟨(φ t).val - (p.symm t).val, by have := hgs_bound t; omega⟩
    have hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j) := by
      intro i j hij
      apply Fin.le_iff_val_le_val.mpr
      dsimp only [gs]
      simp only [Equiv.symm_apply_apply]
      have hstep : ∀ a b : Fin r, a ≤ b → b.val - a.val ≤ (ord b).val - (ord a).val := by
        intro a b hab
        induction hn : b.val - a.val generalizing b with
        | zero => omega
        | succ d ih =>
          let b' : Fin r := ⟨b.val - 1, by omega⟩
          have hab' : a ≤ b' := Fin.le_iff_val_le_val.mpr (by dsimp [b']; omega)
          have hlt : b' < b := Fin.lt_def.mpr (by dsimp [b']; omega)
          have hordlt : (ord b').val < (ord b).val := Fin.lt_def.mp (ord.strictMono hlt)
          have hle_ab' : (ord a).val ≤ (ord b').val := Fin.le_iff_val_le_val.mp (ord.monotone hab')
          have := ih b' hab' (by dsimp [b']; omega)
          omega
      have h1 := hstep i j hij
      rw [← hp_ord i, ← hp_ord j] at h1
      have hle_φ : (φ (p i)).val ≤ (φ (p j)).val := by
        rw [hp_ord i, hp_ord j]
        exact Fin.le_iff_val_le_val.mp (ord.monotone hij)
      have hi_le : i.val ≤ (φ (p i)).val := by
        have := (hgs_bound (p i)).1; simpa using this
      have hj_le : j.val ≤ (φ (p j)).val := by
        have := (hgs_bound (p j)).1; simpa using this
      have hijv := Fin.le_iff_val_le_val.mp hij
      omega
    have hφ_eq : insPos gs p hmono = φ := by
      ext t
      change (gs t).val + (p.symm t).val = (φ t).val
      dsimp only [gs]
      have := (hgs_bound t).1
      omega
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    have hg_notmem : ∀ j : Fin q, e ((emb j).cast (card_rest_add m)) ∉ Set.range m := by
      intro j ⟨t, ht⟩
      have h1 : emb j ∈ univ \ univ.image φ := orderEmbOfFin_mem _ (rest_card_of_emb φ) j
      have h2 : emb j = φ t := by
        apply Fin.ext
        change (emb j).val = ((e.symm (m t)).cast (card_rest_add m).symm).val
        rw [ht]
        simp
      exact (mem_sdiff.mp h1).2 (h2 ▸ mem_image_of_mem _ (mem_univ t))
    let gFun : Fin q → Rest m := fun j => ⟨e ((emb j).cast (card_rest_add m)), hg_notmem j⟩
    have hg_inj : Function.Injective gFun := by
      intro j₁ j₂ hEq
      have hv := congrArg Subtype.val hEq
      dsimp [gFun] at hv
      exact emb.injective (Fin.ext (by simpa using congrArg Fin.val (e.injective hv)))
    let g : Fin q ≃ Rest m := Equiv.ofBijective gFun
      ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, by simp [q]⟩)
    have hg_lin : g ∈ linExt (Rest m) := by
      rw [mem_linExt]
      intro i j hij
      have hle := mem_linExt.mp he ((emb i).cast (card_rest_add m))
        ((emb j).cast (card_rest_add m)) hij
      exact emb.le_iff_le.mp (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle))
    have hbd : ∀ t, (gs t).val ≤ gapBound m g t := by
      intro t
      rw [le_gapBound_iff]
      refine ⟨Nat.le_of_lt_succ (gs t).isLt, fun j hj => ?_⟩
      by_contra hlt
      push Not at hlt
      have hlt_emb : emb j < insPos gs p hmono t := by
        have h := (rest_emb_lt_insPos_iff gs p hmono t j).mpr hlt
        simpa only [hφ_eq] using h
      have hlt_e : (emb j).cast (card_rest_add m) < e.symm (m t) := by
        rw [hφ_eq] at hlt_emb
        exact Fin.lt_def.mpr (Fin.lt_def.mp hlt_emb)
      have hle_e := (isLinExt_iff_symm_mono e).mp he (m t) (g j).val hj
      have hgj : e.symm (g j).val = (emb j).cast (card_rest_add m) := by
        simp [g, gFun]
      rw [hgj] at hle_e
      exact not_lt_of_ge hle_e hlt_e
    refine ⟨⟨g, (gs, p)⟩, mem_sigma.mpr ⟨hg_lin, mem_filter.mpr ⟨mem_univ _, hbd, hmono, hp_m_ord⟩⟩, ?_⟩
    apply Equiv.symm_bijective.injective
    ext x
    by_cases hx : x ∈ Set.range m
    · obtain ⟨t, rfl⟩ := hx
      rw [mergeExt_symm_m, hφ_eq]
      rfl
    · let j := g.symm ⟨x, hx⟩
      have hgx : (g j).val = x := by simp [j]
      rw [← hgx, mergeExt_symm_rest]
      simp only [hφ_eq]
      change (emb j).val = (e.symm (e ((emb j).cast (card_rest_add m)))).val
      simp
  · intro s hs
    have hm := (mem_filter.mp (mem_sigma.mp hs).2).2.2.1
    rw [dif_pos hm]

end DownSetInsertion

/- ### Section 4: Equating `insFinset` fiber counts to `evalShape` -/

private noncomputable def monoEnd (q k : ℕ) (v : Fin (k + 1) → ℕ) (r : ℕ) : ℕ :=
  ((univ : Finset (Fin (k + 1) → Fin (q + 1))).filter fun y =>
    (∀ i, (y i).val ≤ v i) ∧ Monotone y ∧ (y (Fin.last k)).val = r).card

private lemma monoEnd_zero (q : ℕ) (v : Fin 1 → ℕ) (hv : v 0 ≤ q) (r : ℕ) :
    monoEnd q 0 v r = if r ≤ v 0 then 1 else 0 := by
  unfold monoEnd
  split_ifs with hr
  · have hEq : ((univ : Finset (Fin 1 → Fin (q + 1))).filter fun y =>
        (∀ i, (y i).val ≤ v i) ∧ Monotone y ∧ (y (Fin.last 0)).val = r) =
        {fun _ => ⟨r, by omega⟩} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, _, hy0⟩
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact Fin.ext hy0
      · rintro rfl
        refine ⟨fun i => by have : i = 0 := Subsingleton.elim i 0; subst this; exact hr,
          fun _ _ _ => le_rfl, rfl⟩
    rw [hEq, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y _ ⟨hbd, _, hy0⟩
    have := hbd 0
    exact hr (hy0 ▸ this)

private lemma monoEnd_succ (q k : ℕ) (v : Fin (k + 2) → ℕ) (hv : v (Fin.last (k + 1)) ≤ q) (r : ℕ) :
    monoEnd q (k + 1) v r =
      if r ≤ v (Fin.last (k + 1)) then
        ∑ j ∈ range (r + 1), monoEnd q k (fun i => v i.castSucc) j
      else 0 := by
  unfold monoEnd
  split_ifs with hr
  · rw [← card_sigma]
    refine card_bij (fun y hy => ⟨(y (Fin.last k).castSucc).val, fun i => y i.castSucc⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hbd, hmono, hlast⟩ := mem_filter.mp hy
      have hle : (y (Fin.last k).castSucc).val ≤ r := by
        rw [← hlast]
        exact Fin.le_iff_val_le_val.mp (hmono (Fin.le_last _))
      refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr ⟨mem_univ _, ?_, ?_, rfl⟩⟩
      · intro i; exact hbd i.castSucc
      · intro i j hij; exact hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro y₁ h₁ y₂ h₂ hEq
      have hl₁ := (mem_filter.mp h₁).2.2.2
      have hl₂ := (mem_filter.mp h₂).2.2.2
      have hrest : (fun i : Fin (k + 1) => y₁ i.castSucc) = (fun i : Fin (k + 1) => y₂ i.castSucc) :=
        eq_of_heq (Sigma.ext_iff.mp hEq).2
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hrest j) i
      exact Fin.ext (hl₁.trans hl₂.symm)
    · rintro ⟨j, y'⟩ hs
      obtain ⟨hj, hmem⟩ := mem_sigma.mp hs
      dsimp only at hj hmem
      obtain ⟨_, hbd', hmono', hlast'⟩ := mem_filter.mp hmem
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      let y : Fin (k + 2) → Fin (q + 1) := Fin.snoc y' ⟨r, by omega⟩
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun t => ?_) i
        · simp [y, hr]
        · simpa [y] using hbd' t
      · intro a b
        refine Fin.lastCases (fun hab => ?_) (fun a' => ?_) a
        · have hb : b = Fin.last (k + 1) := le_antisymm (Fin.le_last b) hab
          rw [hb]
        · refine Fin.lastCases (fun _ => ?_) (fun b' hab => ?_) b
          · simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
            have hle1 : y' a' ≤ y' (Fin.last k) := hmono' (Fin.le_last a')
            exact Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hle1; dsimp only; omega)
          · simp only [y, Fin.snoc_castSucc]
            exact hmono' (Fin.castSucc_le_castSucc_iff.mp hab)
      · simp [y]
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · simp [y, hlast']
        · funext i; simp [y]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y _ ⟨hbd, _, hlast⟩
    have := hbd (Fin.last (k + 1))
    exact hr (hlast ▸ this)

private lemma step4_spec (q k : ℕ) (v : Fin (k + 2) → ℕ)
    (hv : v (Fin.last (k + 1)) ≤ q) :
    let u := fun i : Fin (k + 1) => v i.castSucc
    step4 (v (Fin.last (k + 1))) (monoEnd q k u 0, monoEnd q k u 1, monoEnd q k u 2, monoEnd q k u 3) =
      (monoEnd q (k + 1) v 0, monoEnd q (k + 1) v 1, monoEnd q (k + 1) v 2, monoEnd q (k + 1) v 3) := by
  intro u
  have h0 := monoEnd_succ q k v hv 0
  have h1 := monoEnd_succ q k v hv 1
  have h2 := monoEnd_succ q k v hv 2
  have h3 := monoEnd_succ q k v hv 3
  simp only [sum_range_succ, sum_range_zero, zero_add] at h0 h1 h2 h3
  unfold step4
  dsimp only [u]
  rw [h0, h1, h2, h3]
  ext <;> simp only [Nat.zero_le, if_true] <;> try split_ifs <;> omega

private lemma mono6_eq_card {q : ℕ} (v : Fin 6 → ℕ) (hvq : ∀ i, v i ≤ q) (hv3 : ∀ i, v i ≤ 3) :
    ((univ : Finset (Fin 6 → Fin (q + 1))).filter fun y =>
      (∀ i, (y i).val ≤ v i) ∧ Monotone y).card =
      mono6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let v0 : Fin 1 → ℕ := fun i => v ⟨i.val, by omega⟩
  let v1 : Fin 2 → ℕ := fun i => v ⟨i.val, by omega⟩
  let v2 : Fin 3 → ℕ := fun i => v ⟨i.val, by omega⟩
  let v3 : Fin 4 → ℕ := fun i => v ⟨i.val, by omega⟩
  let v4 : Fin 5 → ℕ := fun i => v ⟨i.val, by omega⟩
  have hbase : (1, if 1 ≤ v 0 then 1 else 0, if 2 ≤ v 0 then 1 else 0, if 3 ≤ v 0 then 1 else 0) =
      (monoEnd q 0 v0 0, monoEnd q 0 v0 1, monoEnd q 0 v0 2, monoEnd q 0 v0 3) := by
    rw [monoEnd_zero q v0 (hvq 0) 0, monoEnd_zero q v0 (hvq 0) 1,
      monoEnd_zero q v0 (hvq 0) 2, monoEnd_zero q v0 (hvq 0) 3]
    simp [v0]
  have hs1 := step4_spec q 0 v1 (hvq 1)
  have hs2 := step4_spec q 1 v2 (hvq 2)
  have hs3 := step4_spec q 2 v3 (hvq 3)
  have hs4 := step4_spec q 3 v4 (hvq 4)
  have hs5 := step4_spec q 4 v (hvq 5)
  have hd5 : step4 (v 5) (step4 (v 4) (step4 (v 3) (step4 (v 2) (step4 (v 1)
      (1, if 1 ≤ v 0 then 1 else 0, if 2 ≤ v 0 then 1 else 0, if 3 ≤ v 0 then 1 else 0))))) =
      (monoEnd q 5 v 0, monoEnd q 5 v 1, monoEnd q 5 v 2, monoEnd q 5 v 3) := by
    rw [hbase]
    change step4 (v 5) (step4 (v 4) (step4 (v 3) (step4 (v 2)
      (step4 (v1 (Fin.last 1)) (monoEnd q 0 (fun i => v1 i.castSucc) 0,
        monoEnd q 0 (fun i => v1 i.castSucc) 1,
        monoEnd q 0 (fun i => v1 i.castSucc) 2,
        monoEnd q 0 (fun i => v1 i.castSucc) 3))))) = _
    rw [hs1]
    change step4 (v 5) (step4 (v 4) (step4 (v 3)
      (step4 (v2 (Fin.last 2)) (monoEnd q 1 (fun i => v2 i.castSucc) 0,
        monoEnd q 1 (fun i => v2 i.castSucc) 1,
        monoEnd q 1 (fun i => v2 i.castSucc) 2,
        monoEnd q 1 (fun i => v2 i.castSucc) 3)))) = _
    rw [hs2]
    change step4 (v 5) (step4 (v 4)
      (step4 (v3 (Fin.last 3)) (monoEnd q 2 (fun i => v3 i.castSucc) 0,
        monoEnd q 2 (fun i => v3 i.castSucc) 1,
        monoEnd q 2 (fun i => v3 i.castSucc) 2,
        monoEnd q 2 (fun i => v3 i.castSucc) 3))) = _
    rw [hs3]
    change step4 (v 5)
      (step4 (v4 (Fin.last 4)) (monoEnd q 3 (fun i => v4 i.castSucc) 0,
        monoEnd q 3 (fun i => v4 i.castSucc) 1,
        monoEnd q 3 (fun i => v4 i.castSucc) 2,
        monoEnd q 3 (fun i => v4 i.castSucc) 3)) = _
    rw [hs4]
    exact hs5
  unfold mono6
  dsimp only
  rw [hd5]
  dsimp only
  -- Partition the LHS by `(y 5).val ∈ {0, 1, 2, 3}`
  have hpart : ((univ : Finset (Fin 6 → Fin (q + 1))).filter fun y =>
      (∀ i, (y i).val ≤ v i) ∧ Monotone y).card =
      ∑ r ∈ range 4, monoEnd q 5 v r := by
    simp only [monoEnd]
    rw [← card_sigma]
    refine card_bij (fun y _ => ⟨(y (Fin.last 5)).val, y⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hbd, hmono⟩ := mem_filter.mp hy
      have h5 : (y (Fin.last 5)).val < 4 := by
        have := hbd (Fin.last 5); have := hv3 (Fin.last 5); omega
      exact mem_sigma.mpr ⟨mem_range.mpr h5, mem_filter.mpr ⟨mem_univ _, hbd, hmono, rfl⟩⟩
    · intro y₁ _ y₂ _ hEq
      exact eq_of_heq (Sigma.ext_iff.mp hEq).2
    · rintro ⟨r, y⟩ hs
      obtain ⟨_, hmem⟩ := mem_sigma.mp hs
      obtain ⟨_, hbd, hmono, hlast⟩ := mem_filter.mp hmem
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, hbd, hmono⟩, ?_⟩
      exact Sigma.ext hlast (heq_of_eq rfl)
  rw [hpart]
  simp [sum_range_succ]

-- Canonical 6-element poset predicate on `Fin 6` for shape `(a, b)`
private def relABOk (a b : ℕ) (p : Equiv.Perm (Fin 6)) : Prop :=
  (∀ j : Fin 4, aboveM0 a b j = true → p.symm 0 < p.symm ⟨j.val + 2, by omega⟩) ∧
  (∀ j : Fin 4, aboveM1 a j = true → p.symm 1 < p.symm ⟨j.val + 2, by omega⟩)

-- Exact correspondence between `{p : Perm (Fin 6) | relABOk a b p}` and `ins2Weight`!
-- Helper: build a permutation of Fin 6 from a 6-tuple of distinct elements
private def perm6Of (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5

private def tuple6OfPerm (p : Equiv.Perm (Fin 6)) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  (p 0, p 1, p 2, p 3, p 4, p 5)

private def liftTuples (a b : ℕ) (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  let t0 : Fin 6 := ⟨π.1.val + 2, by omega⟩
  let t1 : Fin 6 := ⟨π.2.1.val + 2, by omega⟩
  let t2 : Fin 6 := ⟨π.2.2.1.val + 2, by omega⟩
  let t3 : Fin 6 := ⟨π.2.2.2.val + 2, by omega⟩
  let k0 := firstPos4 (aboveM0 a b) π
  let k1 := firstPos4 (aboveM1 a) π
  let base := [(0, 1, t0, t1, t2, t3), (1, 0, t0, t1, t2, t3)]
  if k0 = 0 then
    base
      ++ (if 1 ≤ k1 then [(0, t0, 1, t1, t2, t3)] else [])
      ++ (if 2 ≤ k1 then [(0, t0, t1, 1, t2, t3)] else [])
      ++ (if 3 ≤ k1 then [(0, t0, t1, t2, 1, t3)] else [])
      ++ (if 4 ≤ k1 then [(0, t0, t1, t2, t3, 1)] else [])
  else
    base
      ++ (if 1 ≤ k0 then [(1, t0, 0, t1, t2, t3)] else [])
      ++ (if 2 ≤ k0 then [(1, t0, t1, 0, t2, t3)] else [])
      ++ (if 3 ≤ k0 then [(1, t0, t1, t2, 0, t3)] else [])
      ++ (if 4 ≤ k0 then [(1, t0, t1, t2, t3, 0)] else [])

private lemma sum_liftTuples_eq_ins2Weight (a b : ℕ) (u : Fin 6 → ℕ)
    (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    ((liftTuples a b π).map fun t =>
      mono6 (u t.1) (u t.2.1) (u t.2.2.1) (u t.2.2.2.1) (u t.2.2.2.2.1) (u t.2.2.2.2.2)).sum =
      ins2Weight a b u π := by
  unfold liftTuples ins2Weight
  dsimp only
  split_ifs <;> simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

private def extract4List (p : Equiv.Perm (Fin 6)) : List (Fin 4) :=
  ((List.finRange 6).map p).filterMap fun x =>
    if h : 2 ≤ x.val then some ⟨x.val - 2, by omega⟩ else none

private def matchesPi (p : Equiv.Perm (Fin 6)) (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (extract4List p = [π.1, π.2.1, π.2.2.1, π.2.2.2])

private def relABOkB (a b : ℕ) (p : Equiv.Perm (Fin 6)) : Bool :=
  (List.finRange 4).all (fun j => !aboveM0 a b j || decide (p.symm 0 < p.symm ⟨j.val + 2, by omega⟩)) &&
  (List.finRange 4).all (fun j => !aboveM1 a j || decide (p.symm 1 < p.symm ⟨j.val + 2, by omega⟩))

private lemma relABOkB_iff (a b : ℕ) (p : Equiv.Perm (Fin 6)) :
    relABOkB a b p = true ↔ relABOk a b p := by
  unfold relABOkB relABOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases h1 j with h | h
      · rw [hj] at h; exact absurd h (by decide)
      · exact h
    · rcases h2 j with h | h
      · rw [hj] at h; exact absurd h (by decide)
      · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases hj : aboveM0 a b j
      · exact Or.inl rfl
      · exact Or.inr (h1 j hj)
    · cases hj : aboveM1 a j
      · exact Or.inl rfl
      · exact Or.inr (h2 j hj)

-- Check on all 9 shapes: `liftTuples a b π` is Nodup and equals `{tuple6OfPerm p | relABOkB a b p ∧ matchesPi p π}`!
private def posOf6 (t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) (x : Fin 6) : ℕ :=
  if t.1 = x then 0
  else if t.2.1 = x then 1
  else if t.2.2.1 = x then 2
  else if t.2.2.2.1 = x then 3
  else if t.2.2.2.2.1 = x then 4
  else 5

private lemma posOf6_tuple6OfPerm (p : Equiv.Perm (Fin 6)) (x : Fin 6) :
    posOf6 (tuple6OfPerm p) x = (p.symm x).val := by
  unfold posOf6 tuple6OfPerm
  have h := p.apply_symm_apply x
  have hlt := (p.symm x).isLt
  have hinj : ∀ k : Fin 6, p k = x ↔ k = p.symm x := fun k =>
    ⟨fun hk => p.injective (hk.trans h.symm), fun hk => hk ▸ h⟩
  simp only [hinj]
  rcases (by omega : (p.symm x).val = 0 ∨ (p.symm x).val = 1 ∨ (p.symm x).val = 2 ∨
    (p.symm x).val = 3 ∨ (p.symm x).val = 4 ∨ (p.symm x).val = 5) with
    h0 | h1 | h2 | h3 | h4 | h5
  · rw [if_pos (Fin.ext h0.symm)]; omega
  · rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_pos (Fin.ext h1.symm)]; omega
  · rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_pos (Fin.ext h2.symm)]; omega
  · rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_pos (Fin.ext h3.symm)]; omega
  · rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_pos (Fin.ext h4.symm)]; omega
  · rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega),
        if_neg (fun e => by have := congrArg Fin.val e; omega)]; omega

private lemma perms4_nd_bool :
    perms4.all (fun π =>
      decide (π.1 ≠ π.2.1 ∧ π.1 ≠ π.2.2.1 ∧ π.1 ≠ π.2.2.2 ∧
        π.2.1 ≠ π.2.2.1 ∧ π.2.1 ≠ π.2.2.2 ∧ π.2.2.1 ≠ π.2.2.2)) = true := by decide

private lemma perms4_nd (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hπ : π ∈ perms4) :
    π.1 ≠ π.2.1 ∧ π.1 ≠ π.2.2.1 ∧ π.1 ≠ π.2.2.2 ∧
    π.2.1 ≠ π.2.2.1 ∧ π.2.1 ≠ π.2.2.2 ∧ π.2.2.1 ≠ π.2.2.2 :=
  of_decide_eq_true (List.all_eq_true.mp perms4_nd_bool π hπ)

private lemma perms4_cov_bool :
    perms4.all (fun π =>
      (List.finRange 4).all fun j =>
        decide (j = π.1 ∨ j = π.2.1 ∨ j = π.2.2.1 ∨ j = π.2.2.2)) = true := by decide

private lemma perms4_cov (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hπ : π ∈ perms4) (j : Fin 4) :
    j = π.1 ∨ j = π.2.1 ∨ j = π.2.2.1 ∨ j = π.2.2.2 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp perms4_cov_bool π hπ) j (List.mem_finRange j))

private lemma nodup_append_ite {α : Type*} {l : List α} {p : Prop} [Decidable p] {x : α}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ if p then [x] else []).Nodup := by
  split_ifs
  · exact List.nodup_append.mpr ⟨hl, List.nodup_singleton x, fun y hy z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact fun e => hx (e ▸ hy)⟩
  · simpa using hl

private lemma mem_append_ite {α : Type*} {l : List α} {p : Prop} [Decidable p] {x y : α}
    (hy : y ∈ l ++ if p then [x] else []) : y ∈ l ∨ y = x := by
  split_ifs at hy
  · simp only [List.mem_append, List.mem_singleton] at hy; exact hy
  · simp only [List.append_nil] at hy; exact Or.inl hy

private lemma liftTuples_nodup (a b : ℕ) (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (liftTuples a b π).Nodup := by
  unfold liftTuples
  dsimp only
  let t0 : Fin 6 := ⟨π.1.val + 2, by omega⟩
  let t1 : Fin 6 := ⟨π.2.1.val + 2, by omega⟩
  let t2 : Fin 6 := ⟨π.2.2.1.val + 2, by omega⟩
  let t3 : Fin 6 := ⟨π.2.2.2.val + 2, by omega⟩
  have ht0_ne0 : t0 ≠ 0 := by intro e; have := congrArg Fin.val e; dsimp [t0] at this; omega
  have ht0_ne1 : t0 ≠ 1 := by intro e; have := congrArg Fin.val e; dsimp [t0] at this; omega
  have ht1_ne0 : t1 ≠ 0 := by intro e; have := congrArg Fin.val e; dsimp [t1] at this; omega
  have ht1_ne1 : t1 ≠ 1 := by intro e; have := congrArg Fin.val e; dsimp [t1] at this; omega
  have ht2_ne0 : t2 ≠ 0 := by intro e; have := congrArg Fin.val e; dsimp [t2] at this; omega
  have ht2_ne1 : t2 ≠ 1 := by intro e; have := congrArg Fin.val e; dsimp [t2] at this; omega
  have ht3_ne0 : t3 ≠ 0 := by intro e; have := congrArg Fin.val e; dsimp [t3] at this; omega
  have ht3_ne1 : t3 ≠ 1 := by intro e; have := congrArg Fin.val e; dsimp [t3] at this; omega
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  have h10 : (1 : Fin 6) ≠ 0 := by decide
  have hbase : ([((0 : Fin 6), (1 : Fin 6), t0, t1, t2, t3), (1, 0, t0, t1, t2, t3)] :
      List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    intro h
    exact h01 (congrArg Prod.fst h)
  by_cases hk0 : firstPos4 (aboveM0 a b) π = 0
  · rw [if_pos hk0]
    refine nodup_append_ite (nodup_append_ite (nodup_append_ite (nodup_append_ite hbase ?_) ?_) ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact ht0_ne1 (congrArg (fun x => x.2.1) h)
      · exact h01 (congrArg Prod.fst h)
    · intro h
      rcases mem_append_ite h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact ht0_ne1 (congrArg (fun x => x.2.1) h)
        · exact h01 (congrArg Prod.fst h)
      · exact ht1_ne1 (congrArg (fun x => x.2.2.1) h)
    · intro h
      rcases mem_append_ite h with h | h
      · rcases mem_append_ite h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · exact ht0_ne1 (congrArg (fun x => x.2.1) h)
          · exact h01 (congrArg Prod.fst h)
        · exact ht1_ne1 (congrArg (fun x => x.2.2.1) h)
      · exact ht2_ne1 (congrArg (fun x => x.2.2.2.1) h)
    · intro h
      rcases mem_append_ite h with h | h
      · rcases mem_append_ite h with h | h
        · rcases mem_append_ite h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · exact ht0_ne1 (congrArg (fun x => x.2.1) h)
            · exact h01 (congrArg Prod.fst h)
          · exact ht1_ne1 (congrArg (fun x => x.2.2.1) h)
        · exact ht2_ne1 (congrArg (fun x => x.2.2.2.1) h)
      · exact ht3_ne1 (congrArg (fun x => x.2.2.2.2.1) h)
  · rw [if_neg hk0]
    refine nodup_append_ite (nodup_append_ite (nodup_append_ite (nodup_append_ite hbase ?_) ?_) ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact h10 (congrArg Prod.fst h)
      · exact ht0_ne0 (congrArg (fun x => x.2.1) h)
    · intro h
      rcases mem_append_ite h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact h10 (congrArg Prod.fst h)
        · exact ht0_ne0 (congrArg (fun x => x.2.1) h)
      · exact ht1_ne0 (congrArg (fun x => x.2.2.1) h)
    · intro h
      rcases mem_append_ite h with h | h
      · rcases mem_append_ite h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · exact h10 (congrArg Prod.fst h)
          · exact ht0_ne0 (congrArg (fun x => x.2.1) h)
        · exact ht1_ne0 (congrArg (fun x => x.2.2.1) h)
      · exact ht2_ne0 (congrArg (fun x => x.2.2.2.1) h)
    · intro h
      rcases mem_append_ite h with h | h
      · rcases mem_append_ite h with h | h
        · rcases mem_append_ite h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · exact h10 (congrArg Prod.fst h)
            · exact ht0_ne0 (congrArg (fun x => x.2.1) h)
          · exact ht1_ne0 (congrArg (fun x => x.2.2.1) h)
        · exact ht2_ne0 (congrArg (fun x => x.2.2.2.1) h)
      · exact ht3_ne0 (congrArg (fun x => x.2.2.2.2.1) h)

private lemma posOf6_ge1 {a0 a1 a2 a3 a4 a5 x : Fin 6} (h0 : a0 ≠ x) :
    1 ≤ posOf6 (a0, a1, a2, a3, a4, a5) x := by
  unfold posOf6; dsimp only; rw [if_neg h0]; split_ifs <;> omega

private lemma posOf6_ge2 {a0 a1 a2 a3 a4 a5 x : Fin 6} (h0 : a0 ≠ x) (h1 : a1 ≠ x) :
    2 ≤ posOf6 (a0, a1, a2, a3, a4, a5) x := by
  unfold posOf6; dsimp only; rw [if_neg h0, if_neg h1]; split_ifs <;> omega

private lemma posOf6_ge3 {a0 a1 a2 a3 a4 a5 x : Fin 6} (h0 : a0 ≠ x) (h1 : a1 ≠ x) (h2 : a2 ≠ x) :
    3 ≤ posOf6 (a0, a1, a2, a3, a4, a5) x := by
  unfold posOf6; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2]; split_ifs <;> omega

private lemma posOf6_ge4 {a0 a1 a2 a3 a4 a5 x : Fin 6} (h0 : a0 ≠ x) (h1 : a1 ≠ x) (h2 : a2 ≠ x) (h3 : a3 ≠ x) :
    4 ≤ posOf6 (a0, a1, a2, a3, a4, a5) x := by
  unfold posOf6; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; split_ifs <;> omega

private lemma posOf6_ge5 {a0 a1 a2 a3 a4 a5 x : Fin 6} (h0 : a0 ≠ x) (h1 : a1 ≠ x) (h2 : a2 ≠ x)
    (h3 : a3 ≠ x) (h4 : a4 ≠ x) :
    5 ≤ posOf6 (a0, a1, a2, a3, a4, a5) x := by
  unfold posOf6; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

private lemma mem_liftTuples_iff {a b : ℕ} (_hab : a + b ≤ 4)
    (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hπ : π ∈ perms4) (p : Equiv.Perm (Fin 6)) :
    tuple6OfPerm p ∈ liftTuples a b π ↔ relABOk a b p ∧ matchesPi p π = true := by
  have hπ_nd := perms4_nd π hπ
  have hπ_cov := perms4_cov π hπ
  have hfirst_0 : aboveM0 a b π.1 = true ∨ aboveM1 a π.1 = true := by
    unfold aboveM0 aboveM1; simp only [decide_eq_true_eq]; omega
  have hne_0_add2 : ∀ j : Fin 4, (0 : Fin 6) ≠ ⟨j.val + 2, by omega⟩ := fun j e => by
    have := congrArg Fin.val e; dsimp at this; omega
  have hne_1_add2 : ∀ j : Fin 4, (1 : Fin 6) ≠ ⟨j.val + 2, by omega⟩ := fun j e => by
    have := congrArg Fin.val e; dsimp at this; omega
  have hne_add2 : ∀ i j : Fin 4, i ≠ j → (⟨i.val + 2, by omega⟩ : Fin 6) ≠ ⟨j.val + 2, by omega⟩ :=
    fun i j hij e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega))
  have hmatch_of_eq : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
      tuple6OfPerm p = (a0, a1, a2, a3, a4, a5) →
      extract4List p = ([a0, a1, a2, a3, a4, a5].filterMap fun x =>
        if h : 2 ≤ x.val then some ⟨x.val - 2, by omega⟩ else none) := by
    intro a0 a1 a2 a3 a4 a5 heq
    unfold extract4List
    have h0 : p 0 = a0 := congrArg Prod.fst heq
    have h1 : p 1 = a1 := congrArg (fun x => x.2.1) heq
    have h2 : p 2 = a2 := congrArg (fun x => x.2.2.1) heq
    have h3 : p 3 = a3 := congrArg (fun x => x.2.2.2.1) heq
    have h4 : p 4 = a4 := congrArg (fun x => x.2.2.2.2.1) heq
    have h5 : p 5 = a5 := congrArg (fun x => x.2.2.2.2.2) heq
    have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [hfr, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5]
  have hlt_iff_pos : ∀ x y : Fin 6, p.symm x < p.symm y ↔ posOf6 (tuple6OfPerm p) x < posOf6 (tuple6OfPerm p) y := by
    intro x y
    rw [posOf6_tuple6OfPerm, posOf6_tuple6OfPerm, Fin.lt_def]
  constructor
  · intro hmem
    unfold liftTuples at hmem
    dsimp only at hmem
    have check_tuple : ∀ (hrel0 : ∀ j : Fin 4, aboveM0 a b j = true →
          posOf6 (tuple6OfPerm p) 0 < posOf6 (tuple6OfPerm p) ⟨j.val + 2, by omega⟩)
        (hrel1 : ∀ j : Fin 4, aboveM1 a j = true →
          posOf6 (tuple6OfPerm p) 1 < posOf6 (tuple6OfPerm p) ⟨j.val + 2, by omega⟩)
        (hm : extract4List p = [π.1, π.2.1, π.2.2.1, π.2.2.2]),
        relABOk a b p ∧ matchesPi p π = true := by
      intro h0 h1 hm
      exact ⟨⟨fun j hj => (hlt_iff_pos _ _).mpr (h0 j hj),
              fun j hj => (hlt_iff_pos _ _).mpr (h1 j hj)⟩,
        by unfold matchesPi; exact decide_eq_true hm⟩
    by_cases hk0 : firstPos4 (aboveM0 a b) π = 0
    · rw [if_pos hk0] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((heq | heq) | h1) | h2) | h3) | h4
      · refine check_tuple ?_ ?_ ?_
        · intro j _; rw [heq]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_0_add2 j) (hne_1_add2 j))
        · intro j _; rw [heq]; change 1 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_0_add2 j) (hne_1_add2 j))
        · rw [hmatch_of_eq _ _ _ _ _ _ heq]; simp
      · refine check_tuple ?_ ?_ ?_
        · intro j _; rw [heq]; change 1 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_1_add2 j) (hne_0_add2 j))
        · intro j _; rw [heq]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_1_add2 j) (hne_0_add2 j))
        · rw [hmatch_of_eq _ _ _ _ _ _ heq]; simp
      · split_ifs at h1 with hk1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          have hnm1 : aboveM1 a π.1 = false := by
            unfold firstPos4 at hk1; cases h : aboveM1 a π.1 <;> simp [h] at hk1 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j _; rw [h1]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_0_add2 j))
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm1] at hj; exact absurd hj (by decide)
            rw [h1]
            have hp1 : posOf6 (0, ⟨π.1.val + 2, by omega⟩, 1, ⟨π.2.1.val + 2, by omega⟩,
                ⟨π.2.2.1.val + 2, by omega⟩, ⟨π.2.2.2.val + 2, by omega⟩) 1 = 2 := by
              unfold posOf6; dsimp only; rw [if_neg (by decide), if_neg (hne_1_add2 π.1).symm, if_pos rfl]
            rw [hp1]
            exact lt_of_lt_of_le (by decide) (posOf6_ge3 (hne_0_add2 j) (hne_add2 π.1 j hj1.symm) (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h1]; simp
        · simp at h1
      · split_ifs at h2 with hk2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          have hnm : aboveM1 a π.1 = false ∧ aboveM1 a π.2.1 = false := by
            unfold firstPos4 at hk2
            cases ha1 : aboveM1 a π.1 <;> cases ha2 : aboveM1 a π.2.1 <;> simp [ha1, ha2] at hk2 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j _; rw [h2]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_0_add2 j))
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm.1] at hj; exact absurd hj (by decide)
            have hj2 : j ≠ π.2.1 := fun e => by rw [e, hnm.2] at hj; exact absurd hj (by decide)
            rw [h2]
            have hp1 : posOf6 (0, ⟨π.1.val + 2, by omega⟩, ⟨π.2.1.val + 2, by omega⟩, 1,
                ⟨π.2.2.1.val + 2, by omega⟩, ⟨π.2.2.2.val + 2, by omega⟩) 1 = 3 := by
              unfold posOf6; dsimp only
              rw [if_neg (by decide), if_neg (hne_1_add2 π.1).symm, if_neg (hne_1_add2 π.2.1).symm, if_pos rfl]
            rw [hp1]
            exact lt_of_lt_of_le (by decide) (posOf6_ge4 (hne_0_add2 j) (hne_add2 π.1 j hj1.symm)
              (hne_add2 π.2.1 j hj2.symm) (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h2]; simp
        · simp at h2
      · split_ifs at h3 with hk3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          have hnm : aboveM1 a π.1 = false ∧ aboveM1 a π.2.1 = false ∧ aboveM1 a π.2.2.1 = false := by
            unfold firstPos4 at hk3
            cases ha1 : aboveM1 a π.1 <;> cases ha2 : aboveM1 a π.2.1 <;>
              cases ha3 : aboveM1 a π.2.2.1 <;> simp [ha1, ha2, ha3] at hk3 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j _; rw [h3]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_0_add2 j))
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm.1] at hj; exact absurd hj (by decide)
            have hj2 : j ≠ π.2.1 := fun e => by rw [e, hnm.2.1] at hj; exact absurd hj (by decide)
            have hj3 : j ≠ π.2.2.1 := fun e => by rw [e, hnm.2.2] at hj; exact absurd hj (by decide)
            rw [h3]
            have hp1 : posOf6 (0, ⟨π.1.val + 2, by omega⟩, ⟨π.2.1.val + 2, by omega⟩,
                ⟨π.2.2.1.val + 2, by omega⟩, 1, ⟨π.2.2.2.val + 2, by omega⟩) 1 = 4 := by
              unfold posOf6; dsimp only
              rw [if_neg (by decide), if_neg (hne_1_add2 π.1).symm, if_neg (hne_1_add2 π.2.1).symm,
                if_neg (hne_1_add2 π.2.2.1).symm, if_pos rfl]
            rw [hp1]
            exact lt_of_lt_of_le (by decide) (posOf6_ge5 (hne_0_add2 j) (hne_add2 π.1 j hj1.symm)
              (hne_add2 π.2.1 j hj2.symm) (hne_add2 π.2.2.1 j hj3.symm) (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h3]; simp
        · simp at h3
      · split_ifs at h4 with hk4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          have hnm : aboveM1 a π.1 = false ∧ aboveM1 a π.2.1 = false ∧
              aboveM1 a π.2.2.1 = false ∧ aboveM1 a π.2.2.2 = false := by
            unfold firstPos4 at hk4
            cases ha1 : aboveM1 a π.1 <;> cases ha2 : aboveM1 a π.2.1 <;>
              cases ha3 : aboveM1 a π.2.2.1 <;> cases ha4 : aboveM1 a π.2.2.2 <;>
              simp [ha1, ha2, ha3, ha4] at hk4 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j _; rw [h4]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_0_add2 j))
          · intro j hj
            rcases hπ_cov j with rfl | rfl | rfl | rfl
            · rw [hnm.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.2.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.2.2] at hj; exact absurd hj (by decide)
          · rw [hmatch_of_eq _ _ _ _ _ _ h4]; simp
        · simp at h4
    · rw [if_neg hk0] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((heq | heq) | h1) | h2) | h3) | h4
      · refine check_tuple ?_ ?_ ?_
        · intro j _; rw [heq]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_0_add2 j) (hne_1_add2 j))
        · intro j _; rw [heq]; change 1 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_0_add2 j) (hne_1_add2 j))
        · rw [hmatch_of_eq _ _ _ _ _ _ heq]; simp
      · refine check_tuple ?_ ?_ ?_
        · intro j _; rw [heq]; change 1 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_1_add2 j) (hne_0_add2 j))
        · intro j _; rw [heq]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge2 (hne_1_add2 j) (hne_0_add2 j))
        · rw [hmatch_of_eq _ _ _ _ _ _ heq]; simp
      · split_ifs at h1 with hk1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          have hnm1 : aboveM0 a b π.1 = false := by
            unfold firstPos4 at hk1; cases h : aboveM0 a b π.1 <;> simp [h] at hk1 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm1] at hj; exact absurd hj (by decide)
            rw [h1]
            have hp0 : posOf6 (1, ⟨π.1.val + 2, by omega⟩, 0, ⟨π.2.1.val + 2, by omega⟩,
                ⟨π.2.2.1.val + 2, by omega⟩, ⟨π.2.2.2.val + 2, by omega⟩) 0 = 2 := by
              unfold posOf6; dsimp only; rw [if_neg (by decide), if_neg (hne_0_add2 π.1).symm, if_pos rfl]
            rw [hp0]
            exact lt_of_lt_of_le (by decide) (posOf6_ge3 (hne_1_add2 j) (hne_add2 π.1 j hj1.symm) (hne_0_add2 j))
          · intro j _; rw [h1]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h1]; simp
        · simp at h1
      · split_ifs at h2 with hk2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          have hnm : aboveM0 a b π.1 = false ∧ aboveM0 a b π.2.1 = false := by
            unfold firstPos4 at hk2
            cases ha1 : aboveM0 a b π.1 <;> cases ha2 : aboveM0 a b π.2.1 <;> simp [ha1, ha2] at hk2 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm.1] at hj; exact absurd hj (by decide)
            have hj2 : j ≠ π.2.1 := fun e => by rw [e, hnm.2] at hj; exact absurd hj (by decide)
            rw [h2]
            have hp0 : posOf6 (1, ⟨π.1.val + 2, by omega⟩, ⟨π.2.1.val + 2, by omega⟩, 0,
                ⟨π.2.2.1.val + 2, by omega⟩, ⟨π.2.2.2.val + 2, by omega⟩) 0 = 3 := by
              unfold posOf6; dsimp only
              rw [if_neg (by decide), if_neg (hne_0_add2 π.1).symm, if_neg (hne_0_add2 π.2.1).symm, if_pos rfl]
            rw [hp0]
            exact lt_of_lt_of_le (by decide) (posOf6_ge4 (hne_1_add2 j) (hne_add2 π.1 j hj1.symm)
              (hne_add2 π.2.1 j hj2.symm) (hne_0_add2 j))
          · intro j _; rw [h2]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h2]; simp
        · simp at h2
      · split_ifs at h3 with hk3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          have hnm : aboveM0 a b π.1 = false ∧ aboveM0 a b π.2.1 = false ∧ aboveM0 a b π.2.2.1 = false := by
            unfold firstPos4 at hk3
            cases ha1 : aboveM0 a b π.1 <;> cases ha2 : aboveM0 a b π.2.1 <;>
              cases ha3 : aboveM0 a b π.2.2.1 <;> simp [ha1, ha2, ha3] at hk3 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j hj
            have hj1 : j ≠ π.1 := fun e => by rw [e, hnm.1] at hj; exact absurd hj (by decide)
            have hj2 : j ≠ π.2.1 := fun e => by rw [e, hnm.2.1] at hj; exact absurd hj (by decide)
            have hj3 : j ≠ π.2.2.1 := fun e => by rw [e, hnm.2.2] at hj; exact absurd hj (by decide)
            rw [h3]
            have hp0 : posOf6 (1, ⟨π.1.val + 2, by omega⟩, ⟨π.2.1.val + 2, by omega⟩,
                ⟨π.2.2.1.val + 2, by omega⟩, 0, ⟨π.2.2.2.val + 2, by omega⟩) 0 = 4 := by
              unfold posOf6; dsimp only
              rw [if_neg (by decide), if_neg (hne_0_add2 π.1).symm, if_neg (hne_0_add2 π.2.1).symm,
                if_neg (hne_0_add2 π.2.2.1).symm, if_pos rfl]
            rw [hp0]
            exact lt_of_lt_of_le (by decide) (posOf6_ge5 (hne_1_add2 j) (hne_add2 π.1 j hj1.symm)
              (hne_add2 π.2.1 j hj2.symm) (hne_add2 π.2.2.1 j hj3.symm) (hne_0_add2 j))
          · intro j _; rw [h3]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h3]; simp
        · simp at h3
      · split_ifs at h4 with hk4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          have hnm : aboveM0 a b π.1 = false ∧ aboveM0 a b π.2.1 = false ∧
              aboveM0 a b π.2.2.1 = false ∧ aboveM0 a b π.2.2.2 = false := by
            unfold firstPos4 at hk4
            cases ha1 : aboveM0 a b π.1 <;> cases ha2 : aboveM0 a b π.2.1 <;>
              cases ha3 : aboveM0 a b π.2.2.1 <;> cases ha4 : aboveM0 a b π.2.2.2 <;>
              simp [ha1, ha2, ha3, ha4] at hk4 ⊢
          refine check_tuple ?_ ?_ ?_
          · intro j hj
            rcases hπ_cov j with rfl | rfl | rfl | rfl
            · rw [hnm.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.2.1] at hj; exact absurd hj (by decide)
            · rw [hnm.2.2.2] at hj; exact absurd hj (by decide)
          · intro j _; rw [h4]; change 0 < _; exact lt_of_lt_of_le (by decide) (posOf6_ge1 (hne_1_add2 j))
          · rw [hmatch_of_eq _ _ _ _ _ _ h4]; simp
        · simp at h4
  · rintro ⟨⟨hrel0, hrel1⟩, hmatch⟩
    have hex : extract4List p = [π.1, π.2.1, π.2.2.1, π.2.2.2] := of_decide_eq_true hmatch
    let t0 : Fin 6 := ⟨π.1.val + 2, by omega⟩
    let t1 : Fin 6 := ⟨π.2.1.val + 2, by omega⟩
    let t2 : Fin 6 := ⟨π.2.2.1.val + 2, by omega⟩
    let t3 : Fin 6 := ⟨π.2.2.2.val + 2, by omega⟩
    -- Determine exact positions of `0` and `1` and show `tuple6OfPerm p` is one of the cases!
    have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    have hex' : ([p 0, p 1, p 2, p 3, p 4, p 5].filterMap fun x =>
        if h : 2 ≤ x.val then some ⟨x.val - 2, by omega⟩ else none) = [π.1, π.2.1, π.2.2.1, π.2.2.2] := by
      simpa only [extract4List, hfr, List.map_cons, List.map_nil] using hex
    have hp_val_ge2 : ∀ k : Fin 6, k ≠ p.symm 0 → k ≠ p.symm 1 → 2 ≤ (p k).val := by
      intro k hk0 hk1
      by_contra hlt
      have h01 : p k = 0 ∨ p k = 1 := by
        rcases (by omega : (p k).val = 0 ∨ (p k).val = 1) with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      rcases h01 with h0 | h1
      · exact hk0 (p.injective (h0.trans (p.apply_symm_apply 0).symm))
      · exact hk1 (p.injective (h1.trans (p.apply_symm_apply 1).symm))
    have hne01 : p.symm 0 ≠ p.symm 1 := fun e => by have := p.symm.injective e; exact absurd this (by decide)
    -- Helper: from `x.val ≥ 2` and `⟨x.val - 2, _⟩ = j`, deduce `x = ⟨j.val + 2, _⟩`
    have hmk : ∀ (x : Fin 6) (j : Fin 4), 2 ≤ x.val → (⟨x.val - 2, by omega⟩ : Fin 4) = j →
        x = ⟨j.val + 2, by omega⟩ := by
      intro x j hx heq
      have hv : x.val - 2 = j.val := congrArg Fin.val heq
      exact Fin.ext (by dsimp only; omega)
    -- Case analysis on `k0 = 0` vs `k0 ≠ 0`
    by_cases hk0 : firstPos4 (aboveM0 a b) π = 0
    · have ha0 : aboveM0 a b π.1 = true := by
        unfold firstPos4 at hk0
        cases h : aboveM0 a b π.1
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hk0
          split_ifs at hk0
        · rfl
      have h0_lt_t0 : p.symm 0 < p.symm t0 := hrel0 π.1 ha0
      have hp0_small : (p.symm 0).val = 0 ∨ ((p.symm 0).val = 1 ∧ (p.symm 1).val = 0) := by
        by_contra hbad
        push Not at hbad
        have hnot0 : p 0 ≠ 0 := fun e => hbad.1 (congrArg Fin.val (p.symm_apply_eq.mpr e.symm))
        have h_first_ge2 : (2 ≤ (p 0).val) ∨ (p 0 = 1 ∧ 2 ≤ (p 1).val) := by
          by_cases h01 : p 0 = 1
          · refine Or.inr ⟨h01, ?_⟩
            have h1_ne0 : p 1 ≠ 0 := fun e => hbad.2
              (congrArg Fin.val (p.symm_apply_eq.mpr e.symm))
              (congrArg Fin.val (p.symm_apply_eq.mpr h01.symm))
            have h1_ne1 : p 1 ≠ 1 := fun e => by
              have := p.injective (e.trans h01.symm); exact absurd this (by decide)
            have hv0 := (p 1).val
            by_contra hlt
            have : (p 1).val = 0 ∨ (p 1).val = 1 := by omega
            rcases this with hv | hv
            · exact h1_ne0 (Fin.ext hv)
            · exact h1_ne1 (Fin.ext hv)
          · refine Or.inl ?_
            by_contra hlt
            have : (p 0).val = 0 ∨ (p 0).val = 1 := by omega
            rcases this with hv | hv
            · exact hnot0 (Fin.ext hv)
            · exact h01 (Fin.ext hv)
        rcases h_first_ge2 with h2 | ⟨h01, h2⟩
        · simp only [List.filterMap_cons, dif_pos h2] at hex'
          have ht0_eq : p 0 = t0 := hmk (p 0) π.1 h2 (List.cons.inj hex').1
          have hsym : p.symm t0 = 0 := p.symm_apply_eq.mpr ht0_eq.symm
          rw [hsym] at h0_lt_t0
          exact (Fin.not_lt_zero _) h0_lt_t0
        · simp only [h01, List.filterMap_cons, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h2] at hex'
          have ht0_eq : p 1 = t0 := hmk (p 1) π.1 h2 (List.cons.inj hex').1
          have hsym : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0_eq.symm
          rw [hsym] at h0_lt_t0
          have hv0 : (p.symm 0).val = 0 := by have := Fin.lt_def.mp h0_lt_t0; omega
          exact hbad.1 hv0
      -- Now exhaust the 6 positions of `(p.symm 0, p.symm 1)`: `(1,0)` or `(0, 1..5)`!
      unfold liftTuples; dsimp only; rw [if_pos hk0]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp0_small with h00 | ⟨h01, h10⟩
      · have hp0 : p 0 = 0 := (p.symm_apply_eq.mp (Fin.ext h00)).symm
        have hv1 : (p.symm 1).val = 1 ∨ (p.symm 1).val = 2 ∨ (p.symm 1).val = 3 ∨
            (p.symm 1).val = 4 ∨ (p.symm 1).val = 5 := by
          have := (p.symm 1).isLt
          have hne : (p.symm 1).val ≠ 0 := fun e => hne01 (Fin.ext (h00.trans e.symm))
          omega
        rcases hv1 with h1v | h1v | h1v | h1v | h1v
        · have hp1 : p 1 = 1 := (p.symm_apply_eq.mp (Fin.ext h1v)).symm
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp1, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          left; left; left; left; left
          exact Prod.ext hp0 (Prod.ext hp1 (Prod.ext (hmk _ _ h2 e0)
            (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp2 : p 2 = 1 := by have : p.symm 1 = 2 := Fin.ext h1v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp2, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0
          have hnot1 : aboveM1 a π.1 = false := by
            by_contra h
            have hlt := hrel1 π.1 (Bool.eq_true_of_not_eq_false h)
            have hst0 : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0e.symm
            rw [hst0] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk1 : 1 ≤ firstPos4 (aboveM1 a) π := by
            unfold firstPos4; simp only [hnot1, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; left; left; right
          rw [if_pos hk1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext hp2
            (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp3 : p 3 = 1 := by have : p.symm 1 = 3 := Fin.ext h1v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp3, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1
          have hnot1 : aboveM1 a π.1 = false := by
            by_contra h; have hlt := hrel1 π.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot2 : aboveM1 a π.2.1 = false := by
            by_contra h; have hlt := hrel1 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk2 : 2 ≤ firstPos4 (aboveM1 a) π := by
            unfold firstPos4; simp only [hnot1, hnot2, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; left; right
          rw [if_pos hk2]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext hp3 (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp4 : p 4 = 1 := by have : p.symm 1 = 4 := Fin.ext h1v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp4, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1; have ht2e := hmk _ _ h3 e2
          have hnot1 : aboveM1 a π.1 = false := by
            by_contra h; have hlt := hrel1 π.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot2 : aboveM1 a π.2.1 = false := by
            by_contra h; have hlt := hrel1 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot3 : aboveM1 a π.2.2.1 = false := by
            by_contra h; have hlt := hrel1 π.2.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t2 = 3 := p.symm_apply_eq.mpr ht2e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk3 : 3 ≤ firstPos4 (aboveM1 a) π := by
            unfold firstPos4; simp only [hnot1, hnot2, hnot3, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; right
          rw [if_pos hk3]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext ht2e (Prod.ext hp4 (hmk _ _ h5 e3)))))
        · have hp5 : p 5 = 1 := by have : p.symm 1 = 5 := Fin.ext h1v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp5, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1
          have ht2e := hmk _ _ h3 e2; have ht3e := hmk _ _ h4 e3
          have hnot1 : aboveM1 a π.1 = false := by
            by_contra h; have hlt := hrel1 π.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot2 : aboveM1 a π.2.1 = false := by
            by_contra h; have hlt := hrel1 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot3 : aboveM1 a π.2.2.1 = false := by
            by_contra h; have hlt := hrel1 π.2.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t2 = 3 := p.symm_apply_eq.mpr ht2e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot4 : aboveM1 a π.2.2.2 = false := by
            by_contra h; have hlt := hrel1 π.2.2.2 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t3 = 4 := p.symm_apply_eq.mpr ht3e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk4 : 4 ≤ firstPos4 (aboveM1 a) π := by
            unfold firstPos4; rw [hnot1, hnot2, hnot3, hnot4]; decide
          right
          rw [if_pos hk4]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext ht2e (Prod.ext ht3e hp5))))
      · have hp0 : p 0 = 1 := by have : p.symm 1 = 0 := Fin.ext h10; rw [← this, p.apply_symm_apply]
        have hp1 : p 1 = 0 := by have : p.symm 0 = 1 := Fin.ext h01; rw [← this, p.apply_symm_apply]
        have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        simp only [hp0, hp1, List.filterMap_cons, List.filterMap_nil,
          show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
          dif_neg, not_false_eq_true, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
        rcases List.cons.inj hex' with ⟨e0, hex1⟩
        rcases List.cons.inj hex1 with ⟨e1, hex2⟩
        rcases List.cons.inj hex2 with ⟨e2, hex3⟩
        rcases List.cons.inj hex3 with ⟨e3, _⟩
        left; left; left; left; right
        exact Prod.ext hp0 (Prod.ext hp1 (Prod.ext (hmk _ _ h2 e0)
          (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
    · -- Symmetric case `k0 ≠ 0`, hence `aboveM0 a b π.1 = false` and `aboveM1 a π.1 = true`!
      have ha0f : aboveM0 a b π.1 = false := by
        unfold firstPos4 at hk0; cases h : aboveM0 a b π.1 <;> simp [h] at hk0 ⊢
      have ha1 : aboveM1 a π.1 = true := hfirst_0.resolve_left (by rw [ha0f]; decide)
      have h1_lt_t0 : p.symm 1 < p.symm t0 := hrel1 π.1 ha1
      have hp1_small : (p.symm 1).val = 0 ∨ ((p.symm 1).val = 1 ∧ (p.symm 0).val = 0) := by
        by_contra hbad
        push Not at hbad
        have hnot1 : p 0 ≠ 1 := fun e => hbad.1 (congrArg Fin.val (p.symm_apply_eq.mpr e.symm))
        have h_first_ge2 : (2 ≤ (p 0).val) ∨ (p 0 = 0 ∧ 2 ≤ (p 1).val) := by
          by_cases h00 : p 0 = 0
          · refine Or.inr ⟨h00, ?_⟩
            have h1_ne1 : p 1 ≠ 1 := fun e => hbad.2
              (congrArg Fin.val (p.symm_apply_eq.mpr e.symm))
              (congrArg Fin.val (p.symm_apply_eq.mpr h00.symm))
            have h1_ne0 : p 1 ≠ 0 := fun e => by
              have := p.injective (e.trans h00.symm); exact absurd this (by decide)
            by_contra hlt
            have : (p 1).val = 0 ∨ (p 1).val = 1 := by omega
            rcases this with hv | hv
            · exact h1_ne0 (Fin.ext hv)
            · exact h1_ne1 (Fin.ext hv)
          · refine Or.inl ?_
            by_contra hlt
            have : (p 0).val = 0 ∨ (p 0).val = 1 := by omega
            rcases this with hv | hv
            · exact h00 (Fin.ext hv)
            · exact hnot1 (Fin.ext hv)
        rcases h_first_ge2 with h2 | ⟨h00, h2⟩
        · simp only [List.filterMap_cons, dif_pos h2] at hex'
          have ht0_eq : p 0 = t0 := hmk (p 0) π.1 h2 (List.cons.inj hex').1
          have hsym : p.symm t0 = 0 := p.symm_apply_eq.mpr ht0_eq.symm
          rw [hsym] at h1_lt_t0
          exact (Fin.not_lt_zero _) h1_lt_t0
        · simp only [h00, List.filterMap_cons, show ¬ (2 ≤ (0 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h2] at hex'
          have ht0_eq : p 1 = t0 := hmk (p 1) π.1 h2 (List.cons.inj hex').1
          have hsym : p.symm t0 = 1 := p.symm_apply_eq.mpr ht0_eq.symm
          rw [hsym] at h1_lt_t0
          have hv1 : (p.symm 1).val = 0 := by have := Fin.lt_def.mp h1_lt_t0; omega
          exact hbad.1 hv1
      unfold liftTuples; dsimp only; rw [if_neg hk0]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp1_small with h10 | ⟨h11, h00⟩
      · have hp0 : p 0 = 1 := by have : p.symm 1 = 0 := Fin.ext h10; rw [← this, p.apply_symm_apply]
        have hv0 : (p.symm 0).val = 1 ∨ (p.symm 0).val = 2 ∨ (p.symm 0).val = 3 ∨
            (p.symm 0).val = 4 ∨ (p.symm 0).val = 5 := by
          have := (p.symm 0).isLt
          have hne : (p.symm 0).val ≠ 0 := fun e => hne01 (Fin.ext (e.trans h10.symm))
          omega
        rcases hv0 with h0v | h0v | h0v | h0v | h0v
        · have hp1 : p 1 = 0 := by have : p.symm 0 = 1 := Fin.ext h0v; rw [← this, p.apply_symm_apply]
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp1, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          left; left; left; left; right
          exact Prod.ext hp0 (Prod.ext hp1 (Prod.ext (hmk _ _ h2 e0)
            (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp2 : p 2 = 0 := by have : p.symm 0 = 2 := Fin.ext h0v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp2, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0
          have hk1 : 1 ≤ firstPos4 (aboveM0 a b) π := by
            unfold firstPos4; simp only [ha0f, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; left; left; right
          rw [if_pos hk1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext hp2
            (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp3 : p 3 = 0 := by have : p.symm 0 = 3 := Fin.ext h0v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp3, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h4, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1
          have hnot2 : aboveM0 a b π.2.1 = false := by
            by_contra h; have hlt := hrel0 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk2 : 2 ≤ firstPos4 (aboveM0 a b) π := by
            unfold firstPos4; simp only [ha0f, hnot2, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; left; right
          rw [if_pos hk2]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext hp3 (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))
        · have hp4 : p 4 = 0 := by have : p.symm 0 = 4 := Fin.ext h0v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp4, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h5] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1; have ht2e := hmk _ _ h3 e2
          have hnot2 : aboveM0 a b π.2.1 = false := by
            by_contra h; have hlt := hrel0 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot3 : aboveM0 a b π.2.2.1 = false := by
            by_contra h; have hlt := hrel0 π.2.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t2 = 3 := p.symm_apply_eq.mpr ht2e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk3 : 3 ≤ firstPos4 (aboveM0 a b) π := by
            unfold firstPos4; simp only [ha0f, hnot2, hnot3, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          left; right
          rw [if_pos hk3]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext ht2e (Prod.ext hp4 (hmk _ _ h5 e3)))))
        · have hp5 : p 5 = 0 := by have : p.symm 0 = 5 := Fin.ext h0v; rw [← this, p.apply_symm_apply]
          have h1 := hp_val_ge2 1 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
          simp only [hp0, hp5, List.filterMap_cons, List.filterMap_nil,
            show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
            dif_neg, not_false_eq_true, dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4] at hex'
          rcases List.cons.inj hex' with ⟨e0, hex1⟩
          rcases List.cons.inj hex1 with ⟨e1, hex2⟩
          rcases List.cons.inj hex2 with ⟨e2, hex3⟩
          rcases List.cons.inj hex3 with ⟨e3, _⟩
          have ht0e := hmk _ _ h1 e0; have ht1e := hmk _ _ h2 e1
          have ht2e := hmk _ _ h3 e2; have ht3e := hmk _ _ h4 e3
          have hnot2 : aboveM0 a b π.2.1 = false := by
            by_contra h; have hlt := hrel0 π.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t1 = 2 := p.symm_apply_eq.mpr ht1e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot3 : aboveM0 a b π.2.2.1 = false := by
            by_contra h; have hlt := hrel0 π.2.2.1 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t2 = 3 := p.symm_apply_eq.mpr ht2e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hnot4 : aboveM0 a b π.2.2.2 = false := by
            by_contra h; have hlt := hrel0 π.2.2.2 (Bool.eq_true_of_not_eq_false h)
            have : p.symm t3 = 4 := p.symm_apply_eq.mpr ht3e.symm
            rw [this] at hlt; have := Fin.lt_def.mp hlt; omega
          have hk4 : 4 ≤ firstPos4 (aboveM0 a b) π := by
            unfold firstPos4; rw [ha0f, hnot2, hnot3, hnot4]; decide
          right
          rw [if_pos hk4]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Prod.ext hp0 (Prod.ext ht0e (Prod.ext ht1e
            (Prod.ext ht2e (Prod.ext ht3e hp5))))
      · have hp0 : p 0 = 0 := (p.symm_apply_eq.mp (Fin.ext h00)).symm
        have hp1 : p 1 = 1 := (p.symm_apply_eq.mp (Fin.ext h11)).symm
        have h2 := hp_val_ge2 2 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h3 := hp_val_ge2 3 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h4 := hp_val_ge2 4 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        have h5 := hp_val_ge2 5 (by intro e; have := congrArg Fin.val e; omega) (by intro e; have := congrArg Fin.val e; omega)
        simp only [hp0, hp1, List.filterMap_cons, List.filterMap_nil,
          show ¬ (2 ≤ (0 : Fin 6).val) by decide, show ¬ (2 ≤ (1 : Fin 6).val) by decide,
          dif_neg, not_false_eq_true, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5] at hex'
        rcases List.cons.inj hex' with ⟨e0, hex1⟩
        rcases List.cons.inj hex1 with ⟨e1, hex2⟩
        rcases List.cons.inj hex2 with ⟨e2, hex3⟩
        rcases List.cons.inj hex3 with ⟨e3, _⟩
        left; left; left; left; left
        exact Prod.ext hp0 (Prod.ext hp1 (Prod.ext (hmk _ _ h2 e0)
          (Prod.ext (hmk _ _ h3 e1) (Prod.ext (hmk _ _ h4 e2) (hmk _ _ h5 e3)))))

private lemma tuple6OfPerm_inj : Function.Injective tuple6OfPerm := by
  intro p₁ p₂ hEq
  apply Equiv.ext
  intro k
  fin_cases k
  · exact congrArg Prod.fst hEq
  · exact congrArg (fun x => x.2.1) hEq
  · exact congrArg (fun x => x.2.2.1) hEq
  · exact congrArg (fun x => x.2.2.2.1) hEq
  · exact congrArg (fun x => x.2.2.2.2.1) hEq
  · exact congrArg (fun x => x.2.2.2.2.2) hEq

private lemma liftTuples_mem_range_perm (a b : ℕ) (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hπ : π ∈ perms4)
    {t : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6} (ht : t ∈ liftTuples a b π) :
    ∃ p : Equiv.Perm (Fin 6), tuple6OfPerm p = t := by
  have hπ_nd := perms4_nd π hπ
  have mkPerm : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a0 ≠ a5 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 →
      a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
      a3 ≠ a4 → a3 ≠ a5 → a4 ≠ a5 →
      ∃ p : Equiv.Perm (Fin 6), tuple6OfPerm p = (a0, a1, a2, a3, a4, a5) := by
    intro a0 a1 a2 a3 a4 a5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let f := perm6Of a0 a1 a2 a3 a4 a5
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, perm6Of] at hij ⊢ <;>
        first | exact (h01 hij).elim | exact (h02 hij).elim | exact (h03 hij).elim
              | exact (h04 hij).elim | exact (h05 hij).elim | exact (h12 hij).elim
              | exact (h13 hij).elim | exact (h14 hij).elim | exact (h15 hij).elim
              | exact (h23 hij).elim | exact (h24 hij).elim | exact (h25 hij).elim
              | exact (h34 hij).elim | exact (h35 hij).elim | exact (h45 hij).elim
              | exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h03 hij.symm).elim
              | exact (h04 hij.symm).elim | exact (h05 hij.symm).elim | exact (h12 hij.symm).elim
              | exact (h13 hij.symm).elim | exact (h14 hij.symm).elim | exact (h15 hij.symm).elim
              | exact (h23 hij.symm).elim | exact (h24 hij.symm).elim | exact (h25 hij.symm).elim
              | exact (h34 hij.symm).elim | exact (h35 hij.symm).elim | exact (h45 hij.symm).elim
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), ?_⟩
    rfl
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  have h10 : (1 : Fin 6) ≠ 0 := by decide
  have h0t : ∀ j : Fin 4, (0 : Fin 6) ≠ ⟨j.val + 2, by omega⟩ := fun j e => by
    have := congrArg Fin.val e; dsimp at this; omega
  have h1t : ∀ j : Fin 4, (1 : Fin 6) ≠ ⟨j.val + 2, by omega⟩ := fun j e => by
    have := congrArg Fin.val e; dsimp at this; omega
  have htt : ∀ i j : Fin 4, i ≠ j → (⟨i.val + 2, by omega⟩ : Fin 6) ≠ ⟨j.val + 2, by omega⟩ :=
    fun i j hij e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega))
  unfold liftTuples at ht; dsimp only at ht
  by_cases hk0 : firstPos4 (aboveM0 a b) π = 0
  · rw [if_pos hk0] at ht
    rcases mem_append_ite ht with ht | rfl
    · rcases mem_append_ite ht with ht | rfl
      · rcases mem_append_ite ht with ht | rfl
        · rcases mem_append_ite ht with ht | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact mkPerm _ _ _ _ _ _ h01 (h0t _) (h0t _) (h0t _) (h0t _) (h1t _) (h1t _) (h1t _) (h1t _)
                (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1)
                (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
            · exact mkPerm _ _ _ _ _ _ h10 (h1t _) (h1t _) (h1t _) (h1t _) (h0t _) (h0t _) (h0t _) (h0t _)
                (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1)
                (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
          · exact mkPerm _ _ _ _ _ _ (h0t _) h01 (h0t _) (h0t _) (h0t _) (h1t _).symm
              (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (h1t _) (h1t _) (h1t _)
              (htt _ _ hπ_nd.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
        · exact mkPerm _ _ _ _ _ _ (h0t _) (h0t _) h01 (h0t _) (h0t _) (htt _ _ hπ_nd.1) (h1t _).symm
            (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (h1t _).symm (htt _ _ hπ_nd.2.2.2.1)
            (htt _ _ hπ_nd.2.2.2.2.1) (h1t _) (h1t _) (htt _ _ hπ_nd.2.2.2.2.2)
      · exact mkPerm _ _ _ _ _ _ (h0t _) (h0t _) (h0t _) h01 (h0t _) (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1)
          (h1t _).symm (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1) (h1t _).symm
          (htt _ _ hπ_nd.2.2.2.2.1) (h1t _).symm (htt _ _ hπ_nd.2.2.2.2.2) (h1t _)
    · exact mkPerm _ _ _ _ _ _ (h0t _) (h0t _) (h0t _) (h0t _) h01 (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1)
        (htt _ _ hπ_nd.2.2.1) (h1t _).symm (htt _ _ hπ_nd.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.1)
        (h1t _).symm (htt _ _ hπ_nd.2.2.2.2.2) (h1t _).symm (h1t _).symm
  · rw [if_neg hk0] at ht
    rcases mem_append_ite ht with ht | rfl
    · rcases mem_append_ite ht with ht | rfl
      · rcases mem_append_ite ht with ht | rfl
        · rcases mem_append_ite ht with ht | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact mkPerm _ _ _ _ _ _ h01 (h0t _) (h0t _) (h0t _) (h0t _) (h1t _) (h1t _) (h1t _) (h1t _)
                (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1)
                (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
            · exact mkPerm _ _ _ _ _ _ h10 (h1t _) (h1t _) (h1t _) (h1t _) (h0t _) (h0t _) (h0t _) (h0t _)
                (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1)
                (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
          · exact mkPerm _ _ _ _ _ _ (h1t _) h10 (h1t _) (h1t _) (h1t _) (h0t _).symm
              (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (h0t _) (h0t _) (h0t _)
              (htt _ _ hπ_nd.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.2)
        · exact mkPerm _ _ _ _ _ _ (h1t _) (h1t _) h10 (h1t _) (h1t _) (htt _ _ hπ_nd.1) (h0t _).symm
            (htt _ _ hπ_nd.2.1) (htt _ _ hπ_nd.2.2.1) (h0t _).symm (htt _ _ hπ_nd.2.2.2.1)
            (htt _ _ hπ_nd.2.2.2.2.1) (h0t _) (h0t _) (htt _ _ hπ_nd.2.2.2.2.2)
      · exact mkPerm _ _ _ _ _ _ (h1t _) (h1t _) (h1t _) h10 (h1t _) (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1)
          (h0t _).symm (htt _ _ hπ_nd.2.2.1) (htt _ _ hπ_nd.2.2.2.1) (h0t _).symm
          (htt _ _ hπ_nd.2.2.2.2.1) (h0t _).symm (htt _ _ hπ_nd.2.2.2.2.2) (h0t _)
    · exact mkPerm _ _ _ _ _ _ (h1t _) (h1t _) (h1t _) (h1t _) h10 (htt _ _ hπ_nd.1) (htt _ _ hπ_nd.2.1)
        (htt _ _ hπ_nd.2.2.1) (h0t _).symm (htt _ _ hπ_nd.2.2.2.1) (htt _ _ hπ_nd.2.2.2.2.1)
        (h0t _).symm (htt _ _ hπ_nd.2.2.2.2.2) (h0t _).symm (h0t _).symm

private lemma sum_validPerms_matchesPi {a b : ℕ} (hab : a + b ≤ 4) (u : Fin 6 → ℕ)
    (π : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hπ : π ∈ perms4) :
    ∑ p ∈ (univ : Finset (Equiv.Perm (Fin 6))).filter (fun p => relABOk a b p ∧ matchesPi p π = true),
      mono6 (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3)) (u (p 4)) (u (p 5)) =
      ins2Weight a b u π := by
  rw [← sum_liftTuples_eq_ins2Weight a b u π]
  have hnd := liftTuples_nodup a b π
  rw [← List.sum_toFinset _ hnd]
  refine sum_bij (fun p _ => tuple6OfPerm p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset]
    exact (mem_liftTuples_iff hab π hπ p).mpr (mem_filter.mp hp).2
  · intro p₁ _ p₂ _ hEq
    exact tuple6OfPerm_inj hEq
  · intro t ht
    rw [List.mem_toFinset] at ht
    obtain ⟨p, rfl⟩ := liftTuples_mem_range_perm a b π hπ ht
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, (mem_liftTuples_iff hab π hπ p).mp ht⟩, rfl⟩
  · intro p _; rfl

private lemma extract4List_spec (p : Equiv.Perm (Fin 6)) :
    ∃ π ∈ perms4, matchesPi p π = true ∧
      ∀ i j : Fin 4, p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩ ↔
        pos4 π i < pos4 π j := by
  have hlen : (extract4List p).length = 4 := by
    let S := (univ : Finset (Fin 6)).filter fun k => 2 ≤ (p k).val
    have hcard : S.card = 4 := by
      have : S.card = (univ : Finset (Fin 4)).card := by
        refine card_bij (fun k hk => ⟨(p k).val - 2, by have := (p k).isLt; omega⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro k₁ h₁ k₂ h₂ hEq
          have hv1 := (mem_filter.mp h₁).2
          have hv2 := (mem_filter.mp h₂).2
          have hv : (p k₁).val - 2 = (p k₂).val - 2 := congrArg Fin.val hEq
          exact p.injective (Fin.ext (by omega))
        · intro j _
          refine ⟨p.symm ⟨j.val + 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, ?_⟩
          apply Fin.ext; simp
      rw [this, card_fin]
    have hfr : (List.finRange 6).Nodup := List.nodup_finRange 6
    have heq : (extract4List p).length = S.card := by
      unfold extract4List
      have h1 : ∀ l : List (Fin 6),
          ((l.map p).filterMap (fun x : Fin 6 => if h : 2 ≤ x.val then some (⟨x.val - 2, by omega⟩ : Fin 4) else none)).length =
          (l.filter (fun k => decide (2 ≤ (p k).val))).length := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.filter_cons]
          by_cases hx : 2 ≤ (p x).val
          · rw [List.filterMap_cons_some (f := fun x : Fin 6 => if h : 2 ≤ x.val then some (⟨x.val - 2, by omega⟩ : Fin 4) else none) (dif_pos hx),
              decide_eq_true hx, if_pos rfl, List.length_cons, List.length_cons, ih]
          · rw [List.filterMap_cons_none (f := fun x : Fin 6 => if h : 2 ≤ x.val then some (⟨x.val - 2, by omega⟩ : Fin 4) else none) (dif_neg hx),
              decide_eq_false hx, if_neg (by decide), ih]
      rw [h1]
      rw [← List.toFinset_card_of_nodup (hfr.filter _)]
      congr 1
      ext k
      simp [S]
    omega
  have hnd : (extract4List p).Nodup := by
    unfold extract4List
    rw [List.filterMap_map]
    refine (List.nodup_finRange 6).filterMap ?_
    intro k₁ k₂ j h₁ h₂
    dsimp only [Function.comp_apply] at h₁ h₂
    by_cases hk1 : 2 ≤ (p k₁).val
    · by_cases hk2 : 2 ≤ (p k₂).val
      · rw [dif_pos hk1] at h₁; rw [dif_pos hk2] at h₂
        have e1 := Option.some.inj h₁
        have e2 := Option.some.inj h₂
        have hv : (p k₁).val - 2 = (p k₂).val - 2 := congrArg Fin.val (e1.trans e2.symm)
        exact p.injective (Fin.ext (by omega))
      · rw [dif_neg hk2] at h₂; cases h₂
    · rw [dif_neg hk1] at h₁; cases h₁
  -- Write `extract4List p = [a0, a1, a2, a3]`
  rcases hlist : extract4List p with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
    simp [hlist] at hlen
  let π : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (a0, a1, a2, a3)
  have hnd' : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
    rw [hlist] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1⟩
  have hπ_mem : π ∈ perms4 := by
    have : ∀ x0 x1 x2 x3 : Fin 4,
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        (x0, x1, x2, x3) ∈ perms4 := by decide
    exact this a0 a1 a2 a3 hnd'.1 hnd'.2.1 hnd'.2.2.1 hnd'.2.2.2.1 hnd'.2.2.2.2.1 hnd'.2.2.2.2.2
  refine ⟨π, hπ_mem, by unfold matchesPi; exact decide_eq_true hlist, ?_⟩
  have hidx_lt : ∀ i j : Fin 4, p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩ →
      pos4 π i < pos4 π j := by
    intro i j hlt
    have hpw : (extract4List p).Pairwise (fun x y => p.symm ⟨x.val + 2, by omega⟩ < p.symm ⟨y.val + 2, by omega⟩) := by
      unfold extract4List
      rw [List.filterMap_map]
      have hpw6 : (List.finRange 6).Pairwise (· < ·) := by decide
      refine hpw6.filterMap _ ?_
      intro k₁ k₂ hlt_k x₁ h₁ x₂ h₂
      dsimp only [Function.comp_apply] at h₁ h₂
      by_cases hk1 : 2 ≤ (p k₁).val
      · by_cases hk2 : 2 ≤ (p k₂).val
        · rw [dif_pos hk1] at h₁; rw [dif_pos hk2] at h₂
          have e1 := Option.some.inj h₁
          have e2 := Option.some.inj h₂
          have hp1 : (⟨x₁.val + 2, by omega⟩ : Fin 6) = p k₁ := by
            apply Fin.ext; have := congrArg Fin.val e1; dsimp at this ⊢; omega
          have hp2 : (⟨x₂.val + 2, by omega⟩ : Fin 6) = p k₂ := by
            apply Fin.ext; have := congrArg Fin.val e2; dsimp at this ⊢; omega
          rw [hp1, hp2, p.symm_apply_apply, p.symm_apply_apply]
          exact hlt_k
        · rw [dif_neg hk2] at h₂; cases h₂
      · rw [dif_neg hk1] at h₁; cases h₁
    rw [hlist] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpw
    have hcov : ∀ u : Fin 4, u = a0 ∨ u = a1 ∨ u = a2 ∨ u = a3 := by
      have : ∀ x0 x1 x2 x3 : Fin 4,
          x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
          ∀ u : Fin 4, u = x0 ∨ u = x1 ∨ u = x2 ∨ u = x3 := by decide
      exact this a0 a1 a2 a3 hnd'.1 hnd'.2.1 hnd'.2.2.1 hnd'.2.2.2.1 hnd'.2.2.2.2.1 hnd'.2.2.2.2.2
    have hp0 : pos4 π a0 = 0 := by unfold pos4; dsimp [π]; simp
    have hp1 : pos4 π a1 = 1 := by unfold pos4; dsimp [π]; simp [hnd'.1]
    have hp2 : pos4 π a2 = 2 := by unfold pos4; dsimp [π]; simp [hnd'.2.1, hnd'.2.2.2.1]
    have hp3 : pos4 π a3 = 3 := by unfold pos4; dsimp [π]; simp [hnd'.2.2.1, hnd'.2.2.2.2.1, hnd'.2.2.2.2.2]
    rcases hcov i with rfl | rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl | rfl
    all_goals
      try (exfalso; exact lt_irrefl _ hlt)
      try (exfalso; exact lt_asymm hlt (hpw.1 _ (by simp)))
      try (exfalso; exact lt_asymm hlt (hpw.2.1 _ (by simp)))
      try (exfalso; exact lt_asymm hlt (hpw.2.2.1 _ (by simp)))
    all_goals omega
  intro i j
  constructor
  · exact hidx_lt i j
  · intro hlt
    rcases lt_trichotomy (p.symm ⟨i.val + 2, by omega⟩) (p.symm ⟨j.val + 2, by omega⟩) with h | h | h
    · exact h
    · exfalso
      have hij : i = j := by
        have := p.symm.injective h
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      subst hij; exact lt_irrefl _ hlt
    · exfalso; exact lt_asymm hlt (hidx_lt j i h)

private lemma evalShape_spec {a b : ℕ} (hab : a + b ≤ 4) (u : Fin 6 → ℕ) :
    let fc := evalShape a b u
    let Pset := (univ : Finset (Equiv.Perm (Fin 6))).filter (relABOk a b)
    let w : Equiv.Perm (Fin 6) → ℕ := fun p => mono6 (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3)) (u (p 4)) (u (p 5))
    fc.tot = ∑ p ∈ Pset, w p ∧
    ∀ i j : Fin 4, i ≠ j →
      pairCnt fc i j = ∑ p ∈ Pset.filter (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩), w p := by
  intro fc Pset w
  -- Helper: relate `foldl` over `l : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)` to `List.sum`
  have hfold : ∀ (l : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) (init : FiberCounts),
      let res := l.foldl (fun acc p =>
        let wt := ins2Weight a b u p
        let p0 := pos4 p 0; let p1 := pos4 p 1; let p2 := pos4 p 2; let p3 := pos4 p 3
        { tot := acc.tot + wt
          c01 := acc.c01 + if p0 < p1 then wt else 0
          c02 := acc.c02 + if p0 < p2 then wt else 0
          c03 := acc.c03 + if p0 < p3 then wt else 0
          c12 := acc.c12 + if p1 < p2 then wt else 0
          c13 := acc.c13 + if p1 < p3 then wt else 0
          c23 := acc.c23 + if p2 < p3 then wt else 0 }) init
      res.tot = init.tot + (l.map (ins2Weight a b u)).sum ∧
      res.c01 = init.c01 + (l.map fun p => if pos4 p 0 < pos4 p 1 then ins2Weight a b u p else 0).sum ∧
      res.c02 = init.c02 + (l.map fun p => if pos4 p 0 < pos4 p 2 then ins2Weight a b u p else 0).sum ∧
      res.c03 = init.c03 + (l.map fun p => if pos4 p 0 < pos4 p 3 then ins2Weight a b u p else 0).sum ∧
      res.c12 = init.c12 + (l.map fun p => if pos4 p 1 < pos4 p 2 then ins2Weight a b u p else 0).sum ∧
      res.c13 = init.c13 + (l.map fun p => if pos4 p 1 < pos4 p 3 then ins2Weight a b u p else 0).sum ∧
      res.c23 = init.c23 + (l.map fun p => if pos4 p 2 < pos4 p 3 then ins2Weight a b u p else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      let init' : FiberCounts :=
        let wt := ins2Weight a b u x
        let p0 := pos4 x 0; let p1 := pos4 x 1; let p2 := pos4 x 2; let p3 := pos4 x 3
        { tot := init.tot + wt
          c01 := init.c01 + if p0 < p1 then wt else 0
          c02 := init.c02 + if p0 < p2 then wt else 0
          c03 := init.c03 + if p0 < p3 then wt else 0
          c12 := init.c12 + if p1 < p2 then wt else 0
          c13 := init.c13 + if p1 < p3 then wt else 0
          c23 := init.c23 + if p2 < p3 then wt else 0 }
      obtain ⟨ht, h01, h02, h03, h12, h13, h23⟩ := ih init'
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      change (xs.foldl _ init').tot = _ ∧ (xs.foldl _ init').c01 = _ ∧ (xs.foldl _ init').c02 = _ ∧
        (xs.foldl _ init').c03 = _ ∧ (xs.foldl _ init').c12 = _ ∧ (xs.foldl _ init').c13 = _ ∧
        (xs.foldl _ init').c23 = _
      rw [ht, h01, h02, h03, h12, h13, h23]
      dsimp only [init']
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hfc := hfold perms4 ⟨0, 0, 0, 0, 0, 0, 0⟩
  simp only [zero_add] at hfc
  have hnd4 : perms4.Nodup := by decide
  -- Partition `Pset` by `π ∈ perms4`!
  have hpart_W : ∀ (f : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℕ),
      (perms4.map fun π => f π * ins2Weight a b u π).sum =
      ∑ π ∈ perms4.toFinset, f π *
        ∑ p ∈ Pset.filter (fun p => matchesPi p π = true), w p := by
    intro f
    rw [← List.sum_toFinset _ hnd4]
    refine sum_congr rfl fun π hπ => ?_
    rw [List.mem_toFinset] at hπ
    rw [← sum_validPerms_matchesPi hab u π hπ]
    refine congrArg (f π * ·) (Finset.sum_congr (by ext p; simp [Pset]) (fun _ _ => rfl))
  have hpart_tot : (perms4.map (ins2Weight a b u)).sum = ∑ p ∈ Pset, w p := by
    have hlhs : perms4.map (ins2Weight a b u) = perms4.map (fun π => 1 * ins2Weight a b u π) :=
      List.map_congr_left fun _ _ => (one_mul _).symm
    rw [hlhs, hpart_W (fun _ => 1)]
    simp only [one_mul]
    rw [← Finset.sum_sigma (s := perms4.toFinset)
      (t := fun π => Pset.filter (fun p => matchesPi p π = true)) (f := fun s => w s.2)]
    refine sum_bij (fun s _ => s.2) ?_ ?_ ?_ ?_
    · intro s hs; exact (mem_filter.mp (mem_sigma.mp hs).2).1
    · intro s₁ h₁ s₂ h₂ hEq
      have hm1 := of_decide_eq_true (mem_filter.mp (mem_sigma.mp h₁).2).2
      have hm2 := of_decide_eq_true (mem_filter.mp (mem_sigma.mp h₂).2).2
      rw [hEq] at hm1
      have hlist := hm1.symm.trans hm2
      rcases List.cons.inj hlist with ⟨e0, h1'⟩
      rcases List.cons.inj h1' with ⟨e1, h2'⟩
      rcases List.cons.inj h2' with ⟨e2, h3'⟩
      rcases List.cons.inj h3' with ⟨e3, _⟩
      exact Sigma.ext (Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))) (heq_of_eq hEq)
    · intro p hp
      obtain ⟨π, hπ, hmatch, _⟩ := extract4List_spec p
      exact ⟨⟨π, p⟩, mem_sigma.mpr ⟨List.mem_toFinset.mpr hπ, mem_filter.mpr ⟨hp, hmatch⟩⟩, rfl⟩
    · intro _ _; rfl
  have hpart_lt : ∀ i j : Fin 4,
      (perms4.map fun π => if pos4 π i < pos4 π j then ins2Weight a b u π else 0).sum =
      ∑ p ∈ Pset.filter (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩), w p := by
    intro i j
    let Pij := Pset.filter (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩)
    change _ = ∑ p ∈ Pij, w p
    have h1 := hpart_W (fun π => if pos4 π i < pos4 π j then 1 else 0)
    have hlhs : (perms4.map fun π => if pos4 π i < pos4 π j then ins2Weight a b u π else 0) =
        (perms4.map fun π => (if pos4 π i < pos4 π j then 1 else 0) * ins2Weight a b u π) :=
      List.map_congr_left fun π _ => by split_ifs <;> simp
    rw [hlhs, h1]
    have hpull : ∑ π ∈ perms4.toFinset, (if pos4 π i < pos4 π j then 1 else 0) *
          ∑ p ∈ Pset.filter (fun p => matchesPi p π = true), w p =
        ∑ π ∈ perms4.toFinset,
          ∑ p ∈ Pij.filter (fun p => matchesPi p π = true), w p := by
      refine sum_congr rfl fun π hπ => ?_
      rw [List.mem_toFinset] at hπ
      split_ifs with hlt
      · rw [one_mul]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Pij, mem_filter]
        constructor
        · rintro ⟨hp, hm⟩
          obtain ⟨π', _, hm', hiff⟩ := extract4List_spec p
          have hπeq : π = π' := by
            have e := (of_decide_eq_true hm).symm.trans (of_decide_eq_true hm')
            rcases List.cons.inj e with ⟨e0, h1'⟩
            rcases List.cons.inj h1' with ⟨e1, h2'⟩
            rcases List.cons.inj h2' with ⟨e2, h3'⟩
            rcases List.cons.inj h3' with ⟨e3, _⟩
            exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
          exact ⟨⟨hp, (hiff i j).mpr (hπeq ▸ hlt)⟩, hm⟩
        · rintro ⟨⟨hp, _⟩, hm⟩; exact ⟨hp, hm⟩
      · rw [zero_mul]
        symm
        apply sum_eq_zero
        intro p hp
        exfalso
        obtain ⟨hp1, hm⟩ := mem_filter.mp hp
        obtain ⟨_, hplt⟩ := mem_filter.mp hp1
        obtain ⟨π', _, hm', hiff⟩ := extract4List_spec p
        have hπeq : π = π' := by
          have e := (of_decide_eq_true hm).symm.trans (of_decide_eq_true hm')
          rcases List.cons.inj e with ⟨e0, h1'⟩
          rcases List.cons.inj h1' with ⟨e1, h2'⟩
          rcases List.cons.inj h2' with ⟨e2, h3'⟩
          rcases List.cons.inj h3' with ⟨e3, _⟩
          exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
        exact hlt (hπeq ▸ (hiff i j).mp hplt)
    rw [hpull, ← Finset.sum_sigma (s := perms4.toFinset)
      (t := fun π => Pij.filter (fun p => matchesPi p π = true)) (f := fun s => w s.2)]
    refine sum_bij (fun s _ => s.2) ?_ ?_ ?_ ?_
    · intro s hs; exact (mem_filter.mp (mem_sigma.mp hs).2).1
    · intro s₁ h₁ s₂ h₂ hEq
      have hm1 := of_decide_eq_true (mem_filter.mp (mem_sigma.mp h₁).2).2
      have hm2 := of_decide_eq_true (mem_filter.mp (mem_sigma.mp h₂).2).2
      rw [hEq] at hm1
      have hlist := hm1.symm.trans hm2
      rcases List.cons.inj hlist with ⟨e0, h1'⟩
      rcases List.cons.inj h1' with ⟨e1, h2'⟩
      rcases List.cons.inj h2' with ⟨e2, h3'⟩
      rcases List.cons.inj h3' with ⟨e3, _⟩
      exact Sigma.ext (Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))) (heq_of_eq hEq)
    · intro p hp
      obtain ⟨π, hπ, hmatch, _⟩ := extract4List_spec p
      exact ⟨⟨π, p⟩, mem_sigma.mpr ⟨List.mem_toFinset.mpr hπ, mem_filter.mpr ⟨hp, hmatch⟩⟩, rfl⟩
    · intro _ _; rfl
  have htot : fc.tot = ∑ p ∈ Pset, w p := hfc.1.trans hpart_tot
  have hcompl : ∀ i j : Fin 4, i ≠ j →
      (∑ p ∈ Pset.filter (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩), w p) +
      (∑ p ∈ Pset.filter (fun p => p.symm ⟨j.val + 2, by omega⟩ < p.symm ⟨i.val + 2, by omega⟩), w p) =
      ∑ p ∈ Pset, w p := by
    intro i j hij
    rw [← sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases lt_trichotomy (p.symm ⟨i.val + 2, by omega⟩) (p.symm ⟨j.val + 2, by omega⟩) with h | h | h
        · exact Or.inl ⟨hp, h⟩
        · exfalso
          have := p.symm.injective h
          exact hij (Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega))
        · exact Or.inr ⟨hp, h⟩
    · rw [disjoint_filter]
      intro p _ h1 h2; exact lt_asymm h1 h2
  have hrev : ∀ a b : Fin 4, a ≠ b → ∀ c : ℕ,
      c = ∑ p ∈ Pset.filter (fun p => p.symm ⟨a.val + 2, by omega⟩ < p.symm ⟨b.val + 2, by omega⟩), w p →
      fc.tot - c = ∑ p ∈ Pset.filter (fun p => p.symm ⟨b.val + 2, by omega⟩ < p.symm ⟨a.val + 2, by omega⟩), w p := by
    intro a b hab' c hc'
    have hc := hcompl a b hab'
    omega
  refine ⟨htot, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact hfc.2.1.trans (hpart_lt 0 1)
  · exact hfc.2.2.1.trans (hpart_lt 0 2)
  · exact hfc.2.2.2.1.trans (hpart_lt 0 3)
  · exact hrev 0 1 (by decide) fc.c01 (hfc.2.1.trans (hpart_lt 0 1))
  · exact hfc.2.2.2.2.1.trans (hpart_lt 1 2)
  · exact hfc.2.2.2.2.2.1.trans (hpart_lt 1 3)
  · exact hrev 0 2 (by decide) fc.c02 (hfc.2.2.1.trans (hpart_lt 0 2))
  · exact hrev 1 2 (by decide) fc.c12 (hfc.2.2.2.2.1.trans (hpart_lt 1 2))
  · exact hfc.2.2.2.2.2.2.trans (hpart_lt 2 3)
  · exact hrev 0 3 (by decide) fc.c03 (hfc.2.2.2.1.trans (hpart_lt 0 3))
  · exact hrev 1 3 (by decide) fc.c13 (hfc.2.2.2.2.2.1.trans (hpart_lt 1 3))
  · exact hrev 2 3 (by decide) fc.c23 (hfc.2.2.2.2.2.2.trans (hpart_lt 2 3))

-- Connect `insFinset` (for a canonically ordered `m : Fin 6 ↪ P`) to `evalShape a b u`!
private lemma insFinset_card_eq_evalShape {P : Type} [Fintype P] [PartialOrder P]
    {a b q : ℕ} (hab : a + b ≤ 4) (m : Fin 6 ↪ P)
    (hrel : ∀ p : Equiv.Perm (Fin 6),
      (∀ t s : Fin 6, m t ≤ m s → p.symm t ≤ p.symm s) ↔ relABOk a b p)
    (u : Fin 6 → ℕ) (huq : ∀ k, u k ≤ q) (hu3 : ∀ k, u k ≤ 3) :
    let S := insFinset m q u
    let fc := evalShape a b u
    S.card = fc.tot ∧
    ∀ i j : Fin 4, i ≠ j →
      (S.filter fun x => x.2.symm ⟨i.val + 2, by omega⟩ < x.2.symm ⟨j.val + 2, by omega⟩).card =
        pairCnt fc i j := by
  intro S fc
  have hsum_P : ∀ (Q : Equiv.Perm (Fin 6) → Prop),
      (S.filter fun x => Q x.2).card =
      ∑ p ∈ ((univ : Finset (Equiv.Perm (Fin 6))).filter (relABOk a b)).filter Q,
        mono6 (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3)) (u (p 4)) (u (p 5)) := by
    intro Q
    let PsetQ := ((univ : Finset (Equiv.Perm (Fin 6))).filter (relABOk a b)).filter Q
    have hfib : (S.filter fun x => Q x.2).card =
        ∑ p ∈ PsetQ, ((univ : Finset (Fin 6 → Fin (q + 1))).filter fun y =>
          (∀ i, (y i).val ≤ u (p i)) ∧ Monotone y).card := by
      rw [← card_sigma]
      refine card_bij (fun x _ => ⟨x.2, fun i => x.1 (x.2 i)⟩) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxS, hQx⟩ := mem_filter.mp hx
        obtain ⟨_, hbd, hmono, hord⟩ := mem_filter.mp hxS
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hrel x.2).mp hord⟩, hQx⟩,
          mem_filter.mpr ⟨mem_univ _, fun i => hbd (x.2 i), fun i j hij => hmono i j hij⟩⟩
      · intro x₁ _ x₂ _ hEq
        have hp : x₁.2 = x₂.2 := congrArg Sigma.fst hEq
        have hy : (fun i => x₁.1 (x₁.2 i)) = (fun i => x₂.1 (x₂.2 i)) :=
          eq_of_heq (Sigma.ext_iff.mp hEq).2
        refine Prod.ext ?_ hp
        funext t
        have := congrFun hy (x₁.2.symm t)
        simpa [hp] using this
      · rintro ⟨p, y⟩ hs
        obtain ⟨hpQ, hy⟩ := mem_sigma.mp hs
        obtain ⟨hpR, hQp⟩ := mem_filter.mp hpQ
        obtain ⟨_, hybd, hymono⟩ := mem_filter.mp hy
        let gs : Fin 6 → Fin (q + 1) := fun t => y (p.symm t)
        refine ⟨(gs, p), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, hQp⟩, ?_⟩
        · intro t; simpa [gs] using hybd (p.symm t)
        · intro i j hij; simpa [gs] using hymono hij
        · exact (hrel p).mpr (mem_filter.mp hpR).2
        · refine Sigma.ext rfl (heq_of_eq ?_)
          funext i; simp [gs]
    rw [hfib]
    refine sum_congr rfl fun p _ => ?_
    exact mono6_eq_card (fun i => u (p i)) (fun i => huq (p i)) (fun i => hu3 (p i))
  obtain ⟨htot, hpair⟩ := evalShape_spec hab u
  refine ⟨?_, fun i j hij => ?_⟩
  · have h1 := hsum_P (fun _ => True)
    simp only [filter_true] at h1
    rw [h1, htot]
  · rw [hpair i j hij]
    have h1 := hsum_P (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩)
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)))
    exact congrArg Finset.card (by ext x; simp)

/- ### Section 5: Main proof of `H4` -/

private def liftPerm4 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun k :=
    if h : k.val < 2 then k
    else ⟨(σ ⟨k.val - 2, by omega⟩).val + 2, by omega⟩
  invFun k :=
    if h : k.val < 2 then k
    else ⟨(σ.symm ⟨k.val - 2, by omega⟩).val + 2, by omega⟩
  left_inv k := by
    by_cases h : k.val < 2
    · simp [h]
    · simp only [dif_neg h]
      have h2 : ¬ ((σ ⟨k.val - 2, by omega⟩).val + 2 < 2) := by omega
      rw [dif_neg h2]
      apply Fin.ext; dsimp only
      have : (⟨(σ ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) = σ ⟨k.val - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv k := by
    by_cases h : k.val < 2
    · simp [h]
    · simp only [dif_neg h]
      have h2 : ¬ ((σ.symm ⟨k.val - 2, by omega⟩).val + 2 < 2) := by omega
      rw [dif_neg h2]
      apply Fin.ext; dsimp only
      have : (⟨(σ.symm ⟨k.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 4) = σ.symm ⟨k.val - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this, Equiv.apply_symm_apply]; dsimp only; omega

private lemma liftPerm4_zero (σ : Equiv.Perm (Fin 4)) : liftPerm4 σ 0 = 0 := rfl
private lemma liftPerm4_one (σ : Equiv.Perm (Fin 4)) : liftPerm4 σ 1 = 1 := rfl
private lemma liftPerm4_add2 (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    liftPerm4 σ ⟨j.val + 2, by omega⟩ = ⟨(σ j).val + 2, by omega⟩ := by
  dsimp only [liftPerm4, Equiv.coe_fn_mk]
  have h : ¬ (j.val + 2 < 2) := by omega
  rw [dif_neg h]
  apply Fin.ext; dsimp only
  have : (⟨j.val + 2 - 2, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
  rw [this]

private lemma liftPerm4_symm_add2 (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    (liftPerm4 σ).symm ⟨j.val + 2, by omega⟩ = ⟨(σ.symm j).val + 2, by omega⟩ := by
  dsimp only [liftPerm4, Equiv.coe_fn_symm_mk]
  have h : ¬ (j.val + 2 < 2) := by omega
  rw [dif_neg h]
  apply Fin.ext; dsimp only
  have : (⟨j.val + 2 - 2, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
  rw [this]

private lemma H4_main : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H4 := by
  intro P hFin hPO htwo _htwoTop hfour _hfourTop hcap F hall
  cases nonempty_fintype P
  by_contra hno_F
  obtain ⟨hF_card, hF_lt⟩ := F_ncard_and_lt_eq F hall
  have hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)) := by
    intro x y hmem
    apply hno_F
    refine ⟨x, y, ?_⟩
    rw [hF_card, hF_lt x y]
    exact hmem
  -- Define `M0` (minima, size 2) and `M1` (level 2, size 4).
  let M0 : Finset P := univ.filter fun m => ∀ y : P, ¬ y < m
  let M1 : Finset P := univ.filter fun t => (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i
  have hM0_card : M0.card = 2 := by
    have h1 : (M0 : Set P) = {m : P | ∀ y : P, ¬ y < m} := by ext x; simp [M0]
    rw [← Set.ncard_coe_finset, h1]; exact htwo
  have hM1_card : M1.card = 4 := by
    have h1 : (M1 : Set P) = {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} := by ext x; simp [M1]
    rw [← Set.ncard_coe_finset, h1]; exact hfour
  -- Extract the 2 minimal elements `m0_raw ≠ m1_raw`
  obtain ⟨m0_raw, m1_raw, hne_raw, hM0_eq_raw⟩ := card_eq_two.mp hM0_card
  -- Choose `m0, m1` so that `|A| ≥ |B|`!
  let A_raw := M1.filter fun t => m0_raw < t ∧ ¬ m1_raw < t
  let B_raw := M1.filter fun t => m1_raw < t ∧ ¬ m0_raw < t
  let m0 : P := if B_raw.card ≤ A_raw.card then m0_raw else m1_raw
  let m1 : P := if B_raw.card ≤ A_raw.card then m1_raw else m0_raw
  have hm01_ne : m0 ≠ m1 := by
    dsimp only [m0, m1]; split_ifs <;> [exact hne_raw; exact hne_raw.symm]
  have hM0_eq : M0 = {m0, m1} := by
    dsimp only [m0, m1]; split_ifs
    · exact hM0_eq_raw
    · rw [hM0_eq_raw, pair_comm]
  have hm0_min : ∀ y : P, ¬ y < m0 := (mem_filter.mp (hM0_eq ▸ (by simp : m0 ∈ ({m0, m1} : Finset P)))).2
  have hm1_min : ∀ y : P, ¬ y < m1 := (mem_filter.mp (hM0_eq ▸ (by simp : m1 ∈ ({m0, m1} : Finset P)))).2
  let Aset := M1.filter fun t => m0 < t ∧ ¬ m1 < t
  let Bset := M1.filter fun t => m1 < t ∧ ¬ m0 < t
  let Cset := M1.filter fun t => m0 < t ∧ m1 < t
  have hba : Bset.card ≤ Aset.card := by
    dsimp only [Aset, Bset, m0, m1]
    split_ifs with h
    · exact h
    · change A_raw.card ≤ B_raw.card; omega
  -- Basic properties of `M1`:
  have hM1_pred : ∀ t ∈ M1, m0 < t ∨ m1 < t := by
    intro t ht
    obtain ⟨⟨i, hit⟩, hall_i⟩ := (mem_filter.mp ht).2
    have hiM0 : i ∈ M0 := mem_filter.mpr ⟨mem_univ _, hall_i i hit⟩
    rw [hM0_eq, mem_insert, mem_singleton] at hiM0
    rcases hiM0 with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  have hM1_anti : ∀ t₁ ∈ M1, ∀ t₂ ∈ M1, ¬ t₁ < t₂ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    obtain ⟨⟨i, hit₁⟩, _⟩ := (mem_filter.mp ht₁).2
    exact (mem_filter.mp ht₂).2.2 t₁ hlt i hit₁
  have hM1_not_m0 : ∀ t ∈ M1, t ≠ m0 := fun t ht e => by
    obtain ⟨⟨i, hi⟩, _⟩ := (mem_filter.mp ht).2; exact hm0_min i (e ▸ hi)
  have hM1_not_m1 : ∀ t ∈ M1, t ≠ m1 := fun t ht e => by
    obtain ⟨⟨i, hi⟩, _⟩ := (mem_filter.mp ht).2; exact hm1_min i (e ▸ hi)
  -- Incomparability bound `≤ 6` for every element of `M0 ∪ M1`!
  have hinc_le6 : ∀ x : P, x ∈ M0 ∨ x ∈ M1 →
      (univ.filter fun y : P => ¬ x ≤ y ∧ ¬ y ≤ x).card ≤ 6 := by
    intro x hx
    have hIio : (Set.Iio x).ncard ≤ 4 := by
      have hsub : Set.Iio x ⊆ (M0 : Set P) := by
        intro y hy
        rcases hx with hx0 | hx1
        · exact ((mem_filter.mp hx0).2 y hy).elim
        · exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx1).2.2 y hy⟩)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hM0_card] at hle
      omega
    have hc := hcap x hIio
    have hset : ((univ.filter fun y : P => ¬ x ≤ y ∧ ¬ y ≤ x) : Set P) =
        {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} := by ext y; simp
    rw [← Set.ncard_coe_finset, hset]
    exact hc
  -- Sort `M1` by strict preference `t0 ≺ t1 ≺ t2 ≺ t3`!
  obtain ⟨fM1_raw, hfM1_mem, hfM1_pref⟩ := sort_finset_by_pref hno M1
  let fM1 : Fin 4 ↪ P := (finCongr hM1_card.symm).toEmbedding.trans fM1_raw
  have hf_mem : ∀ j : Fin 4, fM1 j ∈ M1 := fun j => hfM1_mem _
  have hf_surj : ∀ t ∈ M1, ∃ j : Fin 4, fM1 j = t := by
    intro t ht
    have hcard : (univ.image fM1).card = M1.card := by
      rw [card_image_of_injective _ fM1.injective, card_fin, hM1_card]
    have hsub : univ.image fM1 ⊆ M1 := by
      intro x hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hf_mem j
    have heq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    rw [← heq] at ht
    obtain ⟨j, _, hj⟩ := mem_image.mp ht
    exact ⟨j, hj⟩
  have hsum_gt : 2 * (linExt P).card <
      ltCnt (fM1 0) (fM1 1) + ltCnt (fM1 1) (fM1 2) + ltCnt (fM1 2) (fM1 3) := by
    have h01 := hfM1_pref ((finCongr hM1_card.symm) 0) ((finCongr hM1_card.symm) 1) (Fin.lt_def.mpr (by dsimp; omega))
    have h12 := hfM1_pref ((finCongr hM1_card.symm) 1) ((finCongr hM1_card.symm) 2) (Fin.lt_def.mpr (by dsimp; omega))
    have h23 := hfM1_pref ((finCongr hM1_card.symm) 2) ((finCongr hM1_card.symm) 3) (Fin.lt_def.mpr (by dsimp; omega))
    change 2 * (linExt P).card < 3 * ltCnt (fM1 0) (fM1 1) at h01
    change 2 * (linExt P).card < 3 * ltCnt (fM1 1) (fM1 2) at h12
    change 2 * (linExt P).card < 3 * ltCnt (fM1 2) (fM1 3) at h23
    omega
  -- Build the 6-element embedding `mBase : Fin 6 ↪ P`
  let mBaseFun : Fin 6 → P := fun k =>
    if h0 : k.val = 0 then m0
    else if h1 : k.val = 1 then m1
    else fM1 ⟨k.val - 2, by omega⟩
  have hmBase_inj : Function.Injective mBaseFun := by
    intro k₁ k₂ hEq
    dsimp only [mBaseFun] at hEq
    split_ifs at hEq with a0 b0 b1 a1 b0' b1' a1' b0''
    · exact Fin.ext (by omega)
    · exact (hm01_ne hEq).elim
    · exact (hM1_not_m0 _ (hf_mem _) hEq.symm).elim
    · exact (hm01_ne hEq.symm).elim
    · exact Fin.ext (by omega)
    · exact (hM1_not_m1 _ (hf_mem _) hEq.symm).elim
    · exact (hM1_not_m0 _ (hf_mem _) hEq).elim
    · exact (hM1_not_m1 _ (hf_mem _) hEq).elim
    · have := fM1.injective hEq
      have hv : k₁.val - 2 = k₂.val - 2 := congrArg Fin.val this
      exact Fin.ext (by omega)
  let mBase : Fin 6 ↪ P := ⟨mBaseFun, hmBase_inj⟩
  have hmBase_0 : mBase 0 = m0 := rfl
  have hmBase_1 : mBase 1 = m1 := rfl
  have hmBase_add2 : ∀ j : Fin 4, mBase ⟨j.val + 2, by omega⟩ = fM1 j := by
    intro j; change mBaseFun ⟨j.val + 2, by omega⟩ = fM1 j
    simp only [mBaseFun, show ¬ (j.val + 2 = 0) by omega, show ¬ (j.val + 2 = 1) by omega,
      dif_neg, not_false_eq_true]
    congr 1
  have hrange_mBase : ∀ x : P, x ∈ Set.range mBase ↔ x ∈ M0 ∨ x ∈ M1 := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with h0 | h1 | h2
      · have : k = 0 := Fin.ext h0; subst this; left; rw [hmBase_0, hM0_eq]; simp
      · have : k = 1 := Fin.ext h1; subst this; left; rw [hmBase_1, hM0_eq]; simp
      · right
        have hk : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hk, hmBase_add2 ⟨k.val - 2, by omega⟩]; exact hf_mem _
    · rintro (hx0 | hx1)
      · rw [hM0_eq, mem_insert, mem_singleton] at hx0
        rcases hx0 with rfl | rfl
        · exact ⟨0, hmBase_0⟩
        · exact ⟨1, hmBase_1⟩
      · obtain ⟨j, rfl⟩ := hf_surj x hx1
        exact ⟨⟨j.val + 2, by omega⟩, hmBase_add2 j⟩
  -- `M0 ∪ M1` is a downward-closed ideal!
  have hdown : ∀ t : Fin 6, ∀ y : P, y < mBase t → y ∈ Set.range mBase := by
    intro t y hlt
    rw [hrange_mBase]
    rcases (hrange_mBase (mBase t)).mp ⟨t, rfl⟩ with ht0 | ht1
    · exact ((mem_filter.mp ht0).2 y hlt).elim
    · left; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht1).2.2 y hlt⟩
  -- Express `linExt P` and `ltCnt` sums via `sum_linExt_eq_sigma_ins`!
  have htot_sum : (linExt P).card =
      ∑ g ∈ linExt (Rest mBase), (insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).card := by
    have h1 := sum_linExt_eq_sigma_ins mBase hdown (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    refine sum_congr rfl fun g _ => ?_
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos (mem_filter.mp hx).2.2.1]
  have hlt_sum : ∀ i j : Fin 4, ltCnt (fM1 i) (fM1 j) =
      ∑ g ∈ linExt (Rest mBase),
        ((insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).filter fun x =>
          x.2.symm ⟨i.val + 2, by omega⟩ < x.2.symm ⟨j.val + 2, by omega⟩).card := by
    intro i j
    unfold ltCnt
    rw [Finset.card_filter, sum_linExt_eq_sigma_ins mBase hdown]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.card_filter]
    refine sum_congr rfl fun x hx => ?_
    have hmono := (mem_filter.mp hx).2.2.1
    rw [dif_pos hmono]
    refine if_congr ?_ rfl rfl
    rw [← hmBase_add2 i, ← hmBase_add2 j, mergeExt_lt_m_iff]
  -- Pointwise fiber inequality: for EVERY `g ∈ linExt (Rest mBase)`,
  -- `c01 + c12 + c23 ≤ 2 * tot`!
  have hfiber_le : ∀ g ∈ linExt (Rest mBase),
      let S := insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)
      (S.filter fun x => x.2.symm ⟨(0 : Fin 4).val + 2, by omega⟩ < x.2.symm ⟨(1 : Fin 4).val + 2, by omega⟩).card +
      (S.filter fun x => x.2.symm ⟨(1 : Fin 4).val + 2, by omega⟩ < x.2.symm ⟨(2 : Fin 4).val + 2, by omega⟩).card +
      (S.filter fun x => x.2.symm ⟨(2 : Fin 4).val + 2, by omega⟩ < x.2.symm ⟨(3 : Fin 4).val + 2, by omega⟩).card ≤ 2 * S.card := by
    intro g _hg S
    let q := Fintype.card (Rest mBase)
    let uBase : Fin 6 → ℕ := gapBound mBase g
    -- Classify each `j : Fin 4` into type `1 (A), 2 (B), 3 (C)`
    let typeOf : Fin 4 → ℕ := fun j =>
      if m0 < fM1 j then (if m1 < fM1 j then 3 else 1) else 2
    have htype_1 : ∀ j : Fin 4, typeOf j = 1 ↔ fM1 j ∈ Aset := by
      intro j; dsimp only [typeOf, Aset]; rw [mem_filter]
      by_cases h0 : m0 < fM1 j <;> by_cases h1 : m1 < fM1 j <;> simp [h0, h1, hf_mem j]
    have htype_2 : ∀ j : Fin 4, typeOf j = 2 ↔ fM1 j ∈ Bset := by
      intro j; dsimp only [typeOf, Bset]; rw [mem_filter]
      have hor := hM1_pred (fM1 j) (hf_mem j)
      by_cases h0 : m0 < fM1 j <;> by_cases h1 : m1 < fM1 j <;> simp [h0, h1, hf_mem j] at hor ⊢
    have htype_3 : ∀ j : Fin 4, typeOf j = 3 ↔ fM1 j ∈ Cset := by
      intro j; dsimp only [typeOf, Cset]; rw [mem_filter]
      by_cases h0 : m0 < fM1 j <;> by_cases h1 : m1 < fM1 j <;> simp [h0, h1, hf_mem j]
    -- Helper: cardinality of `{g k | k < uBase t}` inside `inc (mBase t)`
    have hQinc_card : ∀ t : Fin 6,
        let Qinc := (univ.filter fun k : Fin q => k.val < uBase t).image (fun k => (g k).val)
        Qinc.card = uBase t ∧
        (∀ y ∈ Qinc, ¬ mBase t ≤ y ∧ ¬ y ≤ mBase t ∧ y ∉ M0 ∧ y ∉ M1) := by
      intro t Qinc
      have hcardQ : Qinc.card = uBase t := by
        change ((univ.filter fun k : Fin q => k.val < uBase t).image (Subtype.val ∘ g)).card = uBase t
        rw [card_image_of_injective _ (Subtype.val_injective.comp g.injective)]
        have hle : uBase t ≤ q := gapBound_le_q mBase g t
        have hbij : (univ.filter fun k : Fin q => k.val < uBase t).card = (range (uBase t)).card := by
          refine card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk; exact mem_range.mpr (mem_filter.mp hk).2
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
        rw [hbij, card_range]
      refine ⟨hcardQ, fun y hy => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hlt := (mem_filter.mp hk).2
      have hn1 : ¬ mBase t ≤ (g k).val := not_le_of_lt_gapBound mBase g t k hlt
      have hnotR : (g k).val ∉ Set.range mBase := (g k).property
      have hn2 : ¬ (g k).val ≤ mBase t := by
        intro hle
        rcases eq_or_lt_of_le hle with hEq | hlt'
        · exact hnotR ⟨t, hEq.symm⟩
        · exact hnotR (hdown t (g k).val hlt')
      have hnot01 : ¬ ((g k).val ∈ M0 ∨ (g k).val ∈ M1) := by rwa [← hrange_mBase]
      exact ⟨hn1, hn2, fun h => hnot01 (Or.inl h), fun h => hnot01 (Or.inr h)⟩
    -- Degree bounds on `uBase`!
    have hu_t_le3 : ∀ j : Fin 4, uBase ⟨j.val + 2, by omega⟩ ≤ 3 := by
      intro j
      let t : Fin 6 := ⟨j.val + 2, by omega⟩
      let Qinc := (univ.filter fun k : Fin q => k.val < uBase t).image (fun k => (g k).val)
      let M1oth := M1.erase (fM1 j)
      have hQ := hQinc_card t
      have hsub : Qinc ∪ M1oth ⊆ univ.filter fun y : P => ¬ fM1 j ≤ y ∧ ¬ y ≤ fM1 j := by
        intro y hy
        rw [mem_union] at hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hy with hyQ | hyM
        · have := hQ.2 y hyQ; rw [hmBase_add2 j] at this; exact ⟨this.1, this.2.1⟩
        · obtain ⟨hne, hyM1⟩ := mem_erase.mp hyM
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hne hEq.symm
            · exact hM1_anti _ (hf_mem j) y hyM1 hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hne hEq
            · exact hM1_anti y hyM1 _ (hf_mem j) hlt
      have hdisj : Disjoint Qinc M1oth := by
        rw [disjoint_left]; intro y hyQ hyM
        exact (hQ.2 y hyQ).2.2.2 (mem_erase.mp hyM).2
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hQ.1, card_erase_of_mem (hf_mem j), hM1_card] at hle
      have h6 := hinc_le6 (fM1 j) (Or.inr (hf_mem j))
      change uBase t ≤ 3; omega
    have hu_t_le2 : ∀ j : Fin 4, typeOf j = 1 ∨ typeOf j = 2 → uBase ⟨j.val + 2, by omega⟩ ≤ 2 := by
      intro j h12
      let t : Fin 6 := ⟨j.val + 2, by omega⟩
      let Qinc := (univ.filter fun k : Fin q => k.val < uBase t).image (fun k => (g k).val)
      let M1oth := M1.erase (fM1 j)
      let mOth : P := if typeOf j = 1 then m1 else m0
      have hmOth_M0 : mOth ∈ M0 := by dsimp only [mOth]; split_ifs <;> (rw [hM0_eq]; simp)
      have hmOth_notM1 : mOth ∉ M1 := by
        dsimp only [mOth]; split_ifs
        · exact fun h => hM1_not_m1 _ h rfl
        · exact fun h => hM1_not_m0 _ h rfl
      have hmOth_inc : ¬ fM1 j ≤ mOth ∧ ¬ mOth ≤ fM1 j := by
        dsimp only [mOth]
        split_ifs with h1
        · have hA := (htype_1 j).mp h1
          have hnm1 := (mem_filter.mp hA).2.2
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m1 _ (hf_mem j) hEq
            · exact hm1_min _ hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m1 _ (hf_mem j) hEq.symm
            · exact hnm1 hlt
        · have h2 : typeOf j = 2 := h12.resolve_left h1
          have hB := (htype_2 j).mp h2
          have hnm0 := (mem_filter.mp hB).2.2
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m0 _ (hf_mem j) hEq
            · exact hm0_min _ hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m0 _ (hf_mem j) hEq.symm
            · exact hnm0 hlt
      have hQ := hQinc_card t
      have hsub : insert mOth (Qinc ∪ M1oth) ⊆ univ.filter fun y : P => ¬ fM1 j ≤ y ∧ ¬ y ≤ fM1 j := by
        intro y hy
        rw [mem_insert, mem_union] at hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hy with rfl | hyQ | hyM
        · exact hmOth_inc
        · have := hQ.2 y hyQ; rw [hmBase_add2 j] at this; exact ⟨this.1, this.2.1⟩
        · obtain ⟨hne, hyM1⟩ := mem_erase.mp hyM
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hne hEq.symm
            · exact hM1_anti _ (hf_mem j) y hyM1 hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hne hEq
            · exact hM1_anti y hyM1 _ (hf_mem j) hlt
      have hnot_in : mOth ∉ Qinc ∪ M1oth := by
        rw [mem_union]; rintro (hQ' | hM')
        · exact (hQ.2 mOth hQ').2.2.1 hmOth_M0
        · exact hmOth_notM1 (mem_erase.mp hM').2
      have hdisj : Disjoint Qinc M1oth := by
        rw [disjoint_left]; intro y hyQ hyM
        exact (hQ.2 y hyQ).2.2.2 (mem_erase.mp hyM).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot_in, card_union_of_disjoint hdisj, hQ.1,
        card_erase_of_mem (hf_mem j), hM1_card] at hle
      have h6 := hinc_le6 (fM1 j) (Or.inr (hf_mem j))
      change uBase t ≤ 2; omega
    have hu0_bd : uBase 0 ≤ 5 - Bset.card := by
      let Qinc := (univ.filter fun k : Fin q => k.val < uBase 0).image (fun k => (g k).val)
      have hQ := hQinc_card 0
      have hsub : insert m1 (Qinc ∪ Bset) ⊆ univ.filter fun y : P => ¬ m0 ≤ y ∧ ¬ y ≤ m0 := by
        intro y hy
        rw [mem_insert, mem_union] at hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hy with rfl | hyQ | hyB
        · refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hm01_ne hEq
            · exact hm1_min _ hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hm01_ne hEq.symm
            · exact hm0_min _ hlt
        · have := hQ.2 y hyQ; rw [hmBase_0] at this; exact ⟨this.1, this.2.1⟩
        · obtain ⟨hyM1, _, hnm0⟩ := mem_filter.mp hyB
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m0 y hyM1 hEq.symm
            · exact hnm0 hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m0 y hyM1 hEq
            · exact hm0_min _ hlt
      have hm1_M0 : m1 ∈ M0 := by rw [hM0_eq]; simp
      have hnot_in : m1 ∉ Qinc ∪ Bset := by
        rw [mem_union]; rintro (hQ' | hB')
        · exact (hQ.2 m1 hQ').2.2.1 hm1_M0
        · exact hM1_not_m1 m1 (mem_filter.mp hB').1 rfl
      have hdisj : Disjoint Qinc Bset := by
        rw [disjoint_left]; intro y hyQ hyB
        exact (hQ.2 y hyQ).2.2.2 (mem_filter.mp hyB).1
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot_in, card_union_of_disjoint hdisj, hQ.1] at hle
      have h6 := hinc_le6 m0 (Or.inl (by rw [hM0_eq]; simp))
      omega
    have hu1_bd : uBase 1 ≤ 5 - Aset.card := by
      let Qinc := (univ.filter fun k : Fin q => k.val < uBase 1).image (fun k => (g k).val)
      have hQ := hQinc_card 1
      have hsub : insert m0 (Qinc ∪ Aset) ⊆ univ.filter fun y : P => ¬ m1 ≤ y ∧ ¬ y ≤ m1 := by
        intro y hy
        rw [mem_insert, mem_union] at hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hy with rfl | hyQ | hyA
        · refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hm01_ne hEq.symm
            · exact hm0_min _ hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hm01_ne hEq
            · exact hm1_min _ hlt
        · have := hQ.2 y hyQ; rw [hmBase_1] at this; exact ⟨this.1, this.2.1⟩
        · obtain ⟨hyM1, _, hnm1⟩ := mem_filter.mp hyA
          refine ⟨fun hle => ?_, fun hle => ?_⟩
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m1 y hyM1 hEq.symm
            · exact hnm1 hlt
          · rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hM1_not_m1 y hyM1 hEq
            · exact hm1_min _ hlt
      have hm0_M0 : m0 ∈ M0 := by rw [hM0_eq]; simp
      have hnot_in : m0 ∉ Qinc ∪ Aset := by
        rw [mem_union]; rintro (hQ' | hA')
        · exact (hQ.2 m0 hQ').2.2.1 hm0_M0
        · exact hM1_not_m0 m0 (mem_filter.mp hA').1 rfl
      have hdisj : Disjoint Qinc Aset := by
        rw [disjoint_left]; intro y hyQ hyA
        exact (hQ.2 y hyQ).2.2.2 (mem_filter.mp hyA).1
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot_in, card_union_of_disjoint hdisj, hQ.1] at hle
      have h6 := hinc_le6 m1 (Or.inl (by rw [hM0_eq]; simp))
      omega
    -- Partition `M1 = Aset ∪ Bset ∪ Cset` so `Aset.card + Bset.card + Cset.card = 4`!
    have hABC_sum : Aset.card + Bset.card + Cset.card = 4 := by
      have hAB : Disjoint Aset Bset := by
        rw [disjoint_filter]; intro _ _ h1 h2; exact h1.2 h2.1
      have hAC : Disjoint (Aset ∪ Bset) Cset := by
        rw [disjoint_left]; intro x hx hxC
        rw [mem_union] at hx
        obtain ⟨_, h0, h1⟩ := mem_filter.mp hxC
        rcases hx with hxA | hxB
        · exact (mem_filter.mp hxA).2.2 h1
        · exact (mem_filter.mp hxB).2.2 h0
      have hunion : (Aset ∪ Bset) ∪ Cset = M1 := by
        ext x; simp only [Aset, Bset, Cset, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hx
          rcases hM1_pred x hx with h0 | h1
          · by_cases h1 : m1 < x
            · exact Or.inr ⟨hx, h0, h1⟩
            · exact Or.inl (Or.inl ⟨hx, h0, h1⟩)
          · by_cases h0 : m0 < x
            · exact Or.inr ⟨hx, h0, h1⟩
            · exact Or.inl (Or.inr ⟨hx, h1, h0⟩)
      rw [← hM1_card, ← hunion, card_union_of_disjoint hAC, card_union_of_disjoint hAB]
    -- Zero minimum: `∃ j : Fin 4, uBase (j + 2) = 0`!
    have hmin0 : ∃ j : Fin 4, uBase ⟨j.val + 2, by omega⟩ = 0 := by
      by_cases hq0 : q = 0
      · refine ⟨0, ?_⟩
        have : uBase 2 ≤ q := gapBound_le_q mBase g 2
        change uBase 2 = 0; omega
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        let q0 : P := (g ⟨0, hqpos⟩).val
        have hq0_not : q0 ∉ M0 ∧ q0 ∉ M1 := by
          have h := (g ⟨0, hqpos⟩).property
          rw [hrange_mBase] at h; exact ⟨fun hm => h (Or.inl hm), fun hm => h (Or.inr hm)⟩
        -- Take a minimal element `z` of `{y : P | y < q0 ∧ y ∉ M0}`
        have hnonempty : {y : P | y < q0 ∧ y ∉ M0}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hall_lt_M0 : ∀ i, i < q0 → ∀ j, ¬ j < i := by
            intro i hi
            have hiM0 : i ∈ M0 := by
              by_contra hni
              have : i ∈ ({y : P | y < q0 ∧ y ∉ M0} : Set P) := ⟨hi, hni⟩
              rw [hemp] at this; exact this
            exact (mem_filter.mp hiM0).2
          have hex : ∃ i, i < q0 := by
            by_contra hno_lt
            push Not at hno_lt
            exact hq0_not.1 (mem_filter.mpr ⟨mem_univ _, hno_lt⟩)
          exact hq0_not.2 (mem_filter.mpr ⟨mem_univ _, hex, hall_lt_M0⟩)
        obtain ⟨z, ⟨hzlt, hznotM0⟩, hzmin⟩ := (Set.toFinite _).exists_minimal hnonempty
        have hzM1 : z ∈ M1 := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · by_contra hno_lt; push Not at hno_lt
            exact hznotM0 (mem_filter.mpr ⟨mem_univ _, hno_lt⟩)
          · intro i hiz
            have hiM0 : i ∈ M0 := by
              by_contra hni
              have hle := hzmin ⟨lt_trans hiz hzlt, hni⟩ hiz.le
              exact not_lt_of_ge hle hiz
            exact (mem_filter.mp hiM0).2
        obtain ⟨j, rfl⟩ := hf_surj z hzM1
        refine ⟨j, ?_⟩
        have hbd := ((le_gapBound_iff mBase g ⟨j.val + 2, by omega⟩ (uBase ⟨j.val + 2, by omega⟩)).mp le_rfl).2
          ⟨0, hqpos⟩ (by rw [hmBase_add2 j]; exact hzlt.le)
        dsimp at hbd; omega
    -- Sort `Fin 4` lexicographically by `(typeOf j, uBase (j + 2))` via `Tuple.sort`!
    let key : Fin 4 → ℕ := fun j => 4 * typeOf j + uBase ⟨j.val + 2, by omega⟩
    let σ : Equiv.Perm (Fin 4) := Tuple.sort key
    have hkey_mono : Monotone (key ∘ σ) := Tuple.monotone_sort key
    have htype_mono : Monotone (typeOf ∘ σ) := by
      intro i j hij
      have h1 := hkey_mono hij
      have hi3 := hu_t_le3 (σ i)
      have hj3 := hu_t_le3 (σ j)
      dsimp only [Function.comp_apply, key] at h1
      change typeOf (σ i) ≤ typeOf (σ j); omega
    -- Exact counts `a = Aset.card`, `b = Bset.card`
    let a := Aset.card
    let b := Bset.card
    have hab : a + b ≤ 4 := by omega
    have ha_cnt : (univ.filter fun j : Fin 4 => typeOf (σ j) = 1).card = a := by
      have : (univ.filter fun j : Fin 4 => typeOf (σ j) = 1).card = Aset.card := by
        refine card_bij (fun j _ => fM1 (σ j)) ?_ ?_ ?_
        · intro j hj; exact (htype_1 (σ j)).mp (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact σ.injective (fM1.injective h)
        · intro x hx
          obtain ⟨j, rfl⟩ := hf_surj x (mem_filter.mp hx).1
          exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simp [(htype_1 j).mpr hx]⟩, by simp⟩
      exact this
    have hb_cnt : (univ.filter fun j : Fin 4 => typeOf (σ j) = 2).card = b := by
      have : (univ.filter fun j : Fin 4 => typeOf (σ j) = 2).card = Bset.card := by
        refine card_bij (fun j _ => fM1 (σ j)) ?_ ?_ ?_
        · intro j hj; exact (htype_2 (σ j)).mp (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact σ.injective (fM1.injective h)
        · intro x hx
          obtain ⟨j, rfl⟩ := hf_surj x (mem_filter.mp hx).1
          exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simp [(htype_2 j).mpr hx]⟩, by simp⟩
      exact this
    -- Because `typeOf ∘ σ` is monotone with values in `{1, 2, 3}`, its intervals are `[0, a)`, `[a, a+b)`, `[a+b, 4)`!
    have htype_ge1 : ∀ j : Fin 4, 1 ≤ typeOf (σ j) ∧ typeOf (σ j) ≤ 3 := by
      intro j; dsimp only [typeOf]; split_ifs <;> omega
    have htype_1_iff : ∀ j : Fin 4, typeOf (σ j) = 1 ↔ j.val < a := by
      have hset : (univ.filter fun j : Fin 4 => typeOf (σ j) = 1) = univ.filter fun j : Fin 4 => j.val < a := by
        apply eq_of_subset_of_card_le
        · intro j hj
          rw [mem_filter] at hj ⊢
          refine ⟨mem_univ _, ?_⟩
          by_contra hge
          have hsub : (univ.filter fun k : Fin 4 => k.val ≤ j.val) ⊆
              univ.filter fun k : Fin 4 => typeOf (σ k) = 1 := by
            intro k hk
            rw [mem_filter] at hk ⊢
            have hm := htype_mono (Fin.le_iff_val_le_val.mpr hk.2)
            have hg1 := (htype_ge1 k).1
            exact ⟨mem_univ _, by dsimp at hm; omega⟩
          have hc1 : (univ.filter fun k : Fin 4 => k.val ≤ j.val).card = j.val + 1 := by
            have : (univ.filter fun k : Fin 4 => k.val ≤ j.val).card = (range (j.val + 1)).card := by
              refine card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact mem_range.mpr (by have := (mem_filter.mp hk).2; omega)
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro x hx; rw [mem_range] at hx
                exact ⟨⟨x, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [this, card_range]
          have hc2 := card_le_card hsub
          rw [hc1, ha_cnt] at hc2; omega
        · rw [ha_cnt]
          have hc : (univ.filter fun j : Fin 4 => j.val < a).card = a := by
            have : (univ.filter fun j : Fin 4 => j.val < a).card = (range a).card := by
              refine card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact mem_range.mpr (mem_filter.mp hk).2
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro x hx; rw [mem_range] at hx
                exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
            rw [this, card_range]
          rw [hc]
      intro j
      have := Finset.ext_iff.mp hset j
      simpa only [mem_filter, mem_univ, true_and] using this
    have htype_le2_iff : ∀ j : Fin 4, typeOf (σ j) ≤ 2 ↔ j.val < a + b := by
      have hab_cnt : (univ.filter fun j : Fin 4 => typeOf (σ j) ≤ 2).card = a + b := by
        have hdisj : Disjoint (univ.filter fun j : Fin 4 => typeOf (σ j) = 1)
            (univ.filter fun j : Fin 4 => typeOf (σ j) = 2) := by
          rw [disjoint_filter]; intro _ _ h1 h2; omega
        have hunion : (univ.filter fun j : Fin 4 => typeOf (σ j) = 1) ∪
            (univ.filter fun j : Fin 4 => typeOf (σ j) = 2) =
            univ.filter fun j : Fin 4 => typeOf (σ j) ≤ 2 := by
          ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
          have := htype_ge1 j; omega
        rw [← hunion, card_union_of_disjoint hdisj, ha_cnt, hb_cnt]
      have hset : (univ.filter fun j : Fin 4 => typeOf (σ j) ≤ 2) = univ.filter fun j : Fin 4 => j.val < a + b := by
        apply eq_of_subset_of_card_le
        · intro j hj
          rw [mem_filter] at hj ⊢
          refine ⟨mem_univ _, ?_⟩
          by_contra hge
          have hsub : (univ.filter fun k : Fin 4 => k.val ≤ j.val) ⊆
              univ.filter fun k : Fin 4 => typeOf (σ k) ≤ 2 := by
            intro k hk
            rw [mem_filter] at hk ⊢
            have hm := htype_mono (Fin.le_iff_val_le_val.mpr hk.2)
            exact ⟨mem_univ _, by dsimp at hm; omega⟩
          have hc1 : (univ.filter fun k : Fin 4 => k.val ≤ j.val).card = j.val + 1 := by
            have : (univ.filter fun k : Fin 4 => k.val ≤ j.val).card = (range (j.val + 1)).card := by
              refine card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact mem_range.mpr (by have := (mem_filter.mp hk).2; omega)
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro x hx; rw [mem_range] at hx
                exact ⟨⟨x, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [this, card_range]
          have hc2 := card_le_card hsub
          rw [hc1, hab_cnt] at hc2; omega
        · rw [hab_cnt]
          have hc : (univ.filter fun j : Fin 4 => j.val < a + b).card = a + b := by
            have : (univ.filter fun j : Fin 4 => j.val < a + b).card = (range (a + b)).card := by
              refine card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact mem_range.mpr (mem_filter.mp hk).2
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro x hx; rw [mem_range] at hx
                exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
            rw [this, card_range]
          rw [hc]
      intro j
      have := Finset.ext_iff.mp hset j
      simpa only [mem_filter, mem_univ, true_and] using this
    have hm0_lt_iff : ∀ j : Fin 4, m0 < fM1 (σ j) ↔ aboveM0 a b j = true := by
      intro j
      unfold aboveM0; rw [decide_eq_true_eq]
      have h1 := htype_1_iff j
      have h2 := htype_le2_iff j
      have hg := htype_ge1 j
      have hor := hM1_pred (fM1 (σ j)) (hf_mem (σ j))
      dsimp only [typeOf] at h1 h2 hg
      by_cases c0 : m0 < fM1 (σ j) <;> by_cases c1 : m1 < fM1 (σ j) <;>
        simp [c0, c1] at h1 h2 hg hor ⊢ <;> omega
    have hm1_lt_iff : ∀ j : Fin 4, m1 < fM1 (σ j) ↔ aboveM1 a j = true := by
      intro j
      unfold aboveM1; rw [decide_eq_true_eq]
      have h1 := htype_1_iff j
      have hor := hM1_pred (fM1 (σ j)) (hf_mem (σ j))
      dsimp only [typeOf] at h1
      by_cases c0 : m0 < fM1 (σ j) <;> by_cases c1 : m1 < fM1 (σ j) <;>
        simp [c0, c1] at h1 hor ⊢ <;> omega
    -- Conjugate `mBase` by `σ6 := liftPerm4 σ`!
    let σ6 : Equiv.Perm (Fin 6) := liftPerm4 σ
    let mSort : Fin 6 ↪ P := σ6.toEmbedding.trans mBase
    let u : Fin 6 → ℕ := fun k => uBase (σ6 k)
    have hrel_mSort : ∀ p : Equiv.Perm (Fin 6),
        (∀ t s : Fin 6, mSort t ≤ mSort s → p.symm t ≤ p.symm s) ↔ relABOk a b p := by
      intro p
      have hmS0 : mSort 0 = m0 := by simp [mSort, σ6, liftPerm4_zero, hmBase_0]
      have hmS1 : mSort 1 = m1 := by simp [mSort, σ6, liftPerm4_one, hmBase_1]
      have hmS2 : ∀ j : Fin 4, mSort ⟨j.val + 2, by omega⟩ = fM1 (σ j) := by
        intro j; simp [mSort, σ6, liftPerm4_add2, hmBase_add2]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have hlt : m0 < fM1 (σ j) := (hm0_lt_iff j).mpr hj
          have hle := h 0 ⟨j.val + 2, by omega⟩ (by rw [hmS0, hmS2]; exact hlt.le)
          exact lt_of_le_of_ne hle (fun e => by
            have := p.symm.injective e; have := congrArg Fin.val this; dsimp at this; omega)
        · have hlt : m1 < fM1 (σ j) := (hm1_lt_iff j).mpr hj
          have hle := h 1 ⟨j.val + 2, by omega⟩ (by rw [hmS1, hmS2]; exact hlt.le)
          exact lt_of_le_of_ne hle (fun e => by
            have := p.symm.injective e; have := congrArg Fin.val this; dsimp at this; omega)
      · rintro ⟨h0, h1⟩ t s hts
        rcases eq_or_lt_of_le hts with hEq | hlt
        · rw [mSort.injective hEq]
        · -- Since `M0` is minimal and `M1` is an antichain, `mSort t < mSort s` forces `t ∈ {0, 1}` and `s ≥ 2`!
          have ht_le1 : t = 0 ∨ t = 1 := by
            by_contra hge2
            have ht2 : 2 ≤ t.val := by
              by_contra hlt2
              rcases (by omega : t.val = 0 ∨ t.val = 1) with hv | hv
              · exact hge2 (Or.inl (Fin.ext hv))
              · exact hge2 (Or.inr (Fin.ext hv))
            have htM1 : mSort t ∈ M1 := by
              have ht_eq : t = ⟨(t.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [ht_eq, hmS2 ⟨t.val - 2, by omega⟩]; exact hf_mem _
            rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ 2 ≤ s.val) with hs0 | hs1 | hs2
            · have : s = 0 := Fin.ext hs0; rw [this, hmS0] at hlt; exact hm0_min _ hlt
            · have : s = 1 := Fin.ext hs1; rw [this, hmS1] at hlt; exact hm1_min _ hlt
            · have hsM1 : mSort s ∈ M1 := by
                have hs_eq : s = ⟨(s.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hs_eq, hmS2 ⟨s.val - 2, by omega⟩]; exact hf_mem _
              exact hM1_anti _ htM1 _ hsM1 hlt
          have hs_ge2 : 2 ≤ s.val := by
            by_contra hlt2
            rcases (by omega : s.val = 0 ∨ s.val = 1) with hv | hv
            · have : s = 0 := Fin.ext hv; rw [this, hmS0] at hlt; exact hm0_min _ hlt
            · have : s = 1 := Fin.ext hv; rw [this, hmS1] at hlt; exact hm1_min _ hlt
          let j : Fin 4 := ⟨s.val - 2, by omega⟩
          have hs_eq : s = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hs_eq, hmS2 j] at hlt
          rcases ht_le1 with rfl | rfl
          · rw [hmS0] at hlt
            exact le_of_lt (hs_eq ▸ h0 j ((hm0_lt_iff j).mp hlt))
          · rw [hmS1] at hlt
            exact le_of_lt (hs_eq ▸ h1 j ((hm1_lt_iff j).mp hlt))
    -- Verify `u k ≤ 3`, `u k ≤ q`, and `validVec a b (u 0) ... (u 5) = true`!
    have huq : ∀ k : Fin 6, u k ≤ q := fun k => gapBound_le_q mBase g (σ6 k)
    have hu_t : ∀ j : Fin 4, u ⟨j.val + 2, by omega⟩ = uBase ⟨(σ j).val + 2, by omega⟩ := by
      intro j; dsimp only [u, σ6]; rw [liftPerm4_add2]
    have hu0_eq : u 0 = uBase 0 := rfl
    have hu1_eq : u 1 = uBase 1 := rfl
    have hu_mono0 : ∀ j : Fin 4, aboveM0 a b j = true → u 0 ≤ u ⟨j.val + 2, by omega⟩ := by
      intro j hj
      rw [hu0_eq, hu_t j]
      have hlt : m0 < fM1 (σ j) := (hm0_lt_iff j).mpr hj
      have hle : mBase 0 ≤ mBase ⟨(σ j).val + 2, by omega⟩ := by
        rw [hmBase_0, hmBase_add2]; exact hlt.le
      exact gapBound_mono mBase g hle
    have hu_mono1 : ∀ j : Fin 4, aboveM1 a j = true → u 1 ≤ u ⟨j.val + 2, by omega⟩ := by
      intro j hj
      rw [hu1_eq, hu_t j]
      have hlt : m1 < fM1 (σ j) := (hm1_lt_iff j).mpr hj
      have hle : mBase 1 ≤ mBase ⟨(σ j).val + 2, by omega⟩ := by
        rw [hmBase_1, hmBase_add2]; exact hlt.le
      exact gapBound_mono mBase g hle
    have hu_le3 : ∀ k : Fin 6, u k ≤ 3 := by
      intro k
      rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with h0 | h1 | h2
      · have hk : k = 0 := Fin.ext h0; rw [hk]
        have ha0 : aboveM0 a b 0 = true := by
          unfold aboveM0; rw [decide_eq_true_eq]; change 0 < a ∨ a + b ≤ 0; omega
        exact le_trans (hu_mono0 0 ha0) (by rw [hu_t 0]; exact hu_t_le3 (σ 0))
      · have hk : k = 1 := Fin.ext h1; rw [hk]
        by_cases ha4 : a < 4
        · have h3 : aboveM1 a 3 = true := by unfold aboveM1; rw [decide_eq_true_eq]; change a ≤ 3; omega
          exact le_trans (hu_mono1 3 h3) (by rw [hu_t 3]; exact hu_t_le3 (σ 3))
        · rw [hu1_eq]; omega
      · let j : Fin 4 := ⟨k.val - 2, by omega⟩
        have hk : k = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hk, hu_t j]; exact hu_t_le3 (σ j)
    have hu_lt4 : ∀ k : Fin 6, u k < 4 := fun k => by have := hu_le3 k; omega
    have hu_w_bd : ∀ j : Fin 4, u ⟨j.val + 2, by omega⟩ ≤ if a + b ≤ j.val then 3 else 2 := by
      intro j
      rw [hu_t j]
      split_ifs with hj
      · exact hu_t_le3 (σ j)
      · have hle2 : typeOf (σ j) ≤ 2 := (htype_le2_iff j).mpr (by omega)
        have hge1 := (htype_ge1 j).1
        exact hu_t_le2 (σ j) (by omega)
    have hu_min0 : u 2 = 0 ∨ u 3 = 0 ∨ u 4 = 0 ∨ u 5 = 0 := by
      obtain ⟨j, hj⟩ := hmin0
      have h : ∀ i : Fin 4, u ⟨i.val + 2, by omega⟩ = 0 → u 2 = 0 ∨ u 3 = 0 ∨ u 4 = 0 ∨ u 5 = 0 := by
        intro i hi
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
      exact h (σ.symm j) (by rw [hu_t (σ.symm j)]; simpa using hj)
    have hu_sort : ∀ i j : Fin 4, i ≤ j →
        aboveM0 a b i = aboveM0 a b j → aboveM1 a i = aboveM1 a j →
        u ⟨i.val + 2, by omega⟩ ≤ u ⟨j.val + 2, by omega⟩ := by
      intro i j hij h0eq h1eq
      have hteq : typeOf (σ i) = typeOf (σ j) := by
        have hm0i := hm0_lt_iff i; have hm0j := hm0_lt_iff j
        have hm1i := hm1_lt_iff i; have hm1j := hm1_lt_iff j
        rw [h0eq] at hm0i; rw [h1eq] at hm1i
        dsimp only [typeOf]
        by_cases c0 : m0 < fM1 (σ j) <;> by_cases c1 : m1 < fM1 (σ j)
        · rw [if_pos (hm0i.mpr (hm0j.mp c0)), if_pos (hm1i.mpr (hm1j.mp c1)), if_pos c0, if_pos c1]
        · rw [if_pos (hm0i.mpr (hm0j.mp c0)), if_neg (fun h => c1 (hm1j.mpr (hm1i.mp h))), if_pos c0, if_neg c1]
        · rw [if_neg (fun h => c0 (hm0j.mpr (hm0i.mp h))), if_neg c0]
        · rw [if_neg (fun h => c0 (hm0j.mpr (hm0i.mp h))), if_neg c0]
      have hkm := hkey_mono hij
      dsimp only [Function.comp_apply, key] at hkm
      rw [hu_t i, hu_t j]; omega
    have h_ok0 : ∀ j : Fin 4, aboveM0 a b j = false ∨ u 0 ≤ u ⟨j.val + 2, by omega⟩ := by
      intro j
      cases h : aboveM0 a b j
      · exact Or.inl rfl
      · exact Or.inr (hu_mono0 j h)
    have h_ok1 : ∀ j : Fin 4, aboveM1 a j = false ∨ u 1 ≤ u ⟨j.val + 2, by omega⟩ := by
      intro j
      cases h : aboveM1 a j
      · exact Or.inl rfl
      · exact Or.inr (hu_mono1 j h)
    have h_okS : ∀ i j : Fin 4, i ≤ j →
        ((aboveM0 a b i == aboveM0 a b j) && (aboveM1 a i == aboveM1 a j)) = false ∨
        u ⟨i.val + 2, by omega⟩ ≤ u ⟨j.val + 2, by omega⟩ := by
      intro i j hij
      by_cases h0 : aboveM0 a b i = aboveM0 a b j
      · by_cases h1 : aboveM1 a i = aboveM1 a j
        · exact Or.inr (hu_sort i j hij h0 h1)
        · left; simp [h1]
      · left; simp [h0]
    have hvalid : validVec a b (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = true := by
      unfold validVec
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0_bd, hu1_bd⟩, hu_w_bd 0⟩, hu_w_bd 1⟩, hu_w_bd 2⟩, hu_w_bd 3⟩, hu_min0⟩,
        ⟨⟨⟨h_ok0 0, h_ok0 1⟩, h_ok0 2⟩, h_ok0 3⟩⟩,
        ⟨⟨⟨h_ok1 0, h_ok1 1⟩, h_ok1 2⟩, h_ok1 3⟩⟩,
        h_okS 0 1 (by decide)⟩, h_okS 1 2 (by decide)⟩, h_okS 2 3 (by decide)⟩
    -- Biject `S = insFinset mBase q uBase` with `S' = insFinset mSort q u` by conjugating with `σ6`!
    let S' := insFinset mSort q u
    have hbij_card : ∀ (Q : Equiv.Perm (Fin 6) → Prop),
        (S.filter fun x => Q x.2).card = (S'.filter fun x => Q (x.2.trans σ6)).card := by
      intro Q
      refine card_bij (fun x _ => (fun k => x.1 (σ6 k), x.2.trans σ6.symm)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxS, hQx⟩ := mem_filter.mp hx
        obtain ⟨_, hbd, hmono, hord⟩ := mem_filter.mp hxS
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro k; exact hbd (σ6 k)
        · intro i j hij; simpa using hmono i j hij
        · intro t s hts
          have := hord (σ6 t) (σ6 s) hts
          simpa [Equiv.trans_apply, Equiv.symm_trans_apply] using this
        · simpa [Equiv.trans_assoc] using hQx
      · intro x₁ _ x₂ _ hEq
        have h1 : (fun k => x₁.1 (σ6 k)) = (fun k => x₂.1 (σ6 k)) := congrArg Prod.fst hEq
        have h2 : x₁.2.trans σ6.symm = x₂.2.trans σ6.symm := congrArg Prod.snd hEq
        refine Prod.ext ?_ ?_
        · funext t; have := congrFun h1 (σ6.symm t); simpa using this
        · apply Equiv.ext; intro i
          have := Equiv.congr_fun h2 i
          simp only [Equiv.trans_apply] at this
          exact σ6.symm.injective this
      · intro y hy
        obtain ⟨hyS', hQy⟩ := mem_filter.mp hy
        obtain ⟨_, hbd, hmono, hord⟩ := mem_filter.mp hyS'
        refine ⟨(fun t => y.1 (σ6.symm t), y.2.trans σ6),
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, hQy⟩, ?_⟩
        · intro t
          have := hbd (σ6.symm t)
          simpa [u] using this
        · intro i j hij; simpa using hmono i j hij
        · intro t s hts
          have := hord (σ6.symm t) (σ6.symm s) (by simpa [mSort] using hts)
          simpa [Equiv.trans_apply, Equiv.symm_trans_apply] using this
        · refine Prod.ext (by funext k; simp) (by ext i; simp)
    have hS_eq : S.card = S'.card := by
      have h1 := hbij_card (fun _ => True)
      simpa only [filter_true] using h1
    have hS_lt : ∀ i j : Fin 4,
        (S.filter fun x => x.2.symm ⟨i.val + 2, by omega⟩ < x.2.symm ⟨j.val + 2, by omega⟩).card =
        (S'.filter fun x => x.2.symm ⟨(σ.symm i).val + 2, by omega⟩ < x.2.symm ⟨(σ.symm j).val + 2, by omega⟩).card := by
      intro i j
      have h1 := hbij_card (fun p => p.symm ⟨i.val + 2, by omega⟩ < p.symm ⟨j.val + 2, by omega⟩)
      refine Eq.trans ?_ (h1.trans (congrArg Finset.card ?_))
      · exact congrArg Finset.card (by ext x; simp)
      · ext x; simp only [mem_filter, Equiv.symm_trans_apply, σ6, liftPerm4_symm_add2]
    obtain ⟨hfc_tot, hfc_pair⟩ := insFinset_card_eq_evalShape hab mSort hrel_mSort u huq hu_le3
    have hcert := cert_all hba hab hu_lt4 hvalid σ.symm
    have h01 := hS_lt 0 1
    have h12 := hS_lt 1 2
    have h23 := hS_lt 2 3
    rw [hfc_pair (σ.symm 0) (σ.symm 1) (by intro e; exact absurd (σ.symm.injective e) (by decide))] at h01
    rw [hfc_pair (σ.symm 1) (σ.symm 2) (by intro e; exact absurd (σ.symm.injective e) (by decide))] at h12
    rw [hfc_pair (σ.symm 2) (σ.symm 3) (by intro e; exact absurd (σ.symm.injective e) (by decide))] at h23
    rw [hS_eq, hfc_tot, h01, h12, h23]
    exact hcert
  -- Sum the fiber bound over all `g ∈ linExt (Rest mBase)` and contradict `hsum_gt`!
  have hsum_le :
      ltCnt (fM1 0) (fM1 1) + ltCnt (fM1 1) (fM1 2) + ltCnt (fM1 2) (fM1 3) ≤
        2 * (linExt P).card := by
    rw [hlt_sum 0 1, hlt_sum 1 2, hlt_sum 2 3, htot_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g hg => hfiber_le g hg
  omega

end OMA.Proof_Peczarski_H4

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H4 :=
  OMA.Proof_Peczarski_H4.H4_main
