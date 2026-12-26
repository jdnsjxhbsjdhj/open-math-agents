import OMAStatements.S_sharp_quantum_bell_setting_bound
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open scoped BigOperators ComplexOrder Matrix

/-!
# Sharpness of the Bell locality setting bound for quantum correlations

Original self-contained proof for all `X, A, B ≥ 2` using two explicit integer facets:
- `X = 2`: the grid facet
  `F(f, g) = (1 - [f₀≠0] - [f₁≠0]) g_⋆ + ∑_{i,j≥1} ([f₀=i] - [f₁=j]) g_{i,j} + (A-1)[f₁≠0] ≥ 0`.
- `X ≥ 3`: the cyclic facet indexed by `Unit ⊕ {h : Fin X → Fin A // 2 ≤ wt h}` with constant
  offset `1`, where every `f : Fin X → Fin A` triggers a unique negative term equal to `-1`.

Both facets are violated by `-1/5` by a rational two-qubit Bell-state block `q` with Bob
observables `±(7/10)(Z ± X)`. Mixing `q` with the uniform distribution `p₀` over all
facet-saturating deterministic strategies yields a quantum behavior `(1 - ε) p₀ + ε q` that
violates the facet on all `K` settings while allowing a local model whenever any single Bob
setting `y₀` is removed (proved via the finite-dimensional dual annihilator).
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open OMA.S_sharp_quantum_bell_setting_bound

/-! ## Section 1: Affine functions and general facet-perturbation theorem -/

structure AffineFn (X A : ℕ) [NeZero A] where
  c₀ : ℝ
  c₁ : Fin X → Fin A → ℝ
  hc₀ : ∀ x, c₁ x 0 = 0

def AffineFn.eval {X A : ℕ} [NeZero A] (u : AffineFn X A) (f : Fin X → Fin A) : ℝ :=
  u.c₀ + ∑ x : Fin X, u.c₁ x (f x)

def singleStr {X A : ℕ} [NeZero A] (j : Fin X) (v : Fin A) : Fin X → Fin A :=
  fun r => if r = j then v else 0

def pairStr {X A : ℕ} [NeZero A] (j m : Fin X) (v w : Fin A) : Fin X → Fin A :=
  fun r => if r = j then v else if r = m then w else 0

def wt {X A : ℕ} [NeZero A] (f : Fin X → Fin A) : ℕ :=
  (Finset.univ.filter fun r : Fin X => f r ≠ 0).card

lemma AffineFn.eval_zero {X A : ℕ} [NeZero A] (u : AffineFn X A) :
    u.eval (fun _ => 0) = u.c₀ := by
  simp [AffineFn.eval, u.hc₀]

lemma AffineFn.eval_single {X A : ℕ} [NeZero A] (u : AffineFn X A) (j : Fin X) (v : Fin A) :
    u.eval (singleStr j v) = u.c₀ + u.c₁ j v := by
  unfold AffineFn.eval singleStr
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr, u.hc₀]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma AffineFn.eval_pair {X A : ℕ} [NeZero A] (u : AffineFn X A) {j m : Fin X} (hjm : j ≠ m)
    (v w : Fin A) :
    u.eval (pairStr j m v w) = u.c₀ + u.c₁ j v + u.c₁ m w := by
  unfold AffineFn.eval pairStr
  have : ∑ r : Fin X, u.c₁ r (if r = j then v else if r = m then w else 0) =
      u.c₁ j v + u.c₁ m w := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩)]
    simp only [hjm.symm, ↓reduceIte]
    have h0 : ∑ r ∈ (Finset.univ.erase j).erase m,
        u.c₁ r (if r = j then v else if r = m then w else 0) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hm : r ≠ m := (Finset.mem_erase.mp hr).1
      have hj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hj, hm, u.hc₀]
    rw [h0, add_zero]
  rw [this]; ring

lemma AffineFn.eval_update {X A : ℕ} [NeZero A] (u : AffineFn X A) (f : Fin X → Fin A)
    (j : Fin X) (v : Fin A) :
    u.eval (Function.update f j v) = u.eval f - u.c₁ j (f j) + u.c₁ j v := by
  unfold AffineFn.eval
  have h1 : ∑ x : Fin X, u.c₁ x (Function.update f j v x) =
      u.c₁ j v + ∑ x ∈ Finset.univ.erase j, u.c₁ x (f x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1; apply Finset.sum_congr rfl; intro x hx
    simp [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  have h2 : ∑ x : Fin X, u.c₁ x (f x) =
      u.c₁ j (f j) + ∑ x ∈ Finset.univ.erase j, u.c₁ x (f x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  linarith

structure IntAffine (X A : ℕ) [NeZero A] where
  c₀ : ℤ
  c₁ : Fin X → Fin A → ℤ
  hc₀ : ∀ x, c₁ x 0 = 0

def IntAffine.eval {X A : ℕ} [NeZero A] (ℓ : IntAffine X A) (f : Fin X → Fin A) : ℤ :=
  ℓ.c₀ + ∑ x : Fin X, ℓ.c₁ x (f x)

def IntAffine.toAffineFn {X A : ℕ} [NeZero A] (ℓ : IntAffine X A) : AffineFn X A where
  c₀ := (ℓ.c₀ : ℝ)
  c₁ x a := (ℓ.c₁ x a : ℝ)
  hc₀ x := by simp [ℓ.hc₀]

lemma IntAffine.toAffineFn_eval {X A : ℕ} [NeZero A] (ℓ : IntAffine X A) (f : Fin X → Fin A) :
    ℓ.toAffineFn.eval f = (ℓ.eval f : ℝ) := by
  simp [IntAffine.toAffineFn, IntAffine.eval, AffineFn.eval]

def bellScoreWith {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (c : IntAffine X A)
    (p : Fin X → Y → Fin A → Fin B → ℝ) : ℝ :=
  let b1 : Fin B := ⟨1, hB⟩
  (c.c₀ : ℝ) +
    (∑ x : Fin X, ∑ a : Fin A, (c.c₁ x a : ℝ) * ∑ b : Fin B, p x yRef a b) +
    ∑ y : Y, ((ℓ y).c₀ : ℝ) * (∑ a : Fin A, p 0 y a b1) +
    ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) * p x y a b1

def IsTight {X A : ℕ} [NeZero A] {Y : Type*}
    (ℓ : Y → IntAffine X A) (f : Fin X → Fin A) (g : Y → Fin 2) : Prop :=
  (∀ y, (ℓ y).eval f < 0 → g y = 1) ∧ (∀ y, 0 < (ℓ y).eval f → g y = 0)

def baseStrat {X A : ℕ} [NeZero A] {Y : Type*}
    (ℓ : Y → IntAffine X A) (f : Fin X → Fin A) : Y → Fin 2 :=
  fun y => if (ℓ y).eval f < 0 then 1 else 0

lemma baseStrat_isTight {X A : ℕ} [NeZero A] {Y : Type*}
    (ℓ : Y → IntAffine X A) (f : Fin X → Fin A) :
    IsTight ℓ f (baseStrat ℓ f) :=
  ⟨fun y hy => by simp [baseStrat, hy], fun y hy => by simp [baseStrat, not_lt.mpr (le_of_lt hy)]⟩

def flipStrat {X A : ℕ} [NeZero A] {Y : Type*} [DecidableEq Y]
    (ℓ : Y → IntAffine X A) (f : Fin X → Fin A) (y₀ : Y) : Y → Fin 2 :=
  Function.update (baseStrat ℓ f) y₀ 1

lemma flipStrat_isTight {X A : ℕ} [NeZero A] {Y : Type*} [DecidableEq Y]
    (ℓ : Y → IntAffine X A) (f : Fin X → Fin A) {y₀ : Y} (htie : (ℓ y₀).eval f = 0) :
    IsTight ℓ f (flipStrat ℓ f y₀) := by
  constructor
  · intro y hy
    by_cases h : y = y₀
    · subst h; simp [flipStrat]
    · simp [flipStrat, h, baseStrat, hy]
  · intro y hy
    by_cases h : y = y₀
    · subst h; omega
    · simp [flipStrat, h, baseStrat, not_lt.mpr (le_of_lt hy)]

def detBehav {X A B : ℕ} {Y : Type*}
    (f : Fin X → Fin A) (g : Y → Fin 2) : Fin X → Y → Fin A → Fin B → ℝ :=
  fun x y a b => if f x = a ∧ (g y).val = b.val then 1 else 0

lemma bellScoreWith_linear {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (c : IntAffine X A)
    (p q : Fin X → Y → Fin A → Fin B → ℝ) (t : ℝ) :
    bellScoreWith hB yRef ℓ c (fun x y a b => (1 - t) * p x y a b + t * q x y a b) =
      (1 - t) * bellScoreWith hB yRef ℓ c p + t * bellScoreWith hB yRef ℓ c q := by
  unfold bellScoreWith
  have h1 : (c.c₀ : ℝ) = (1 - t) * (c.c₀ : ℝ) + t * (c.c₀ : ℝ) := by ring
  have h2 : ∑ x : Fin X, ∑ a : Fin A, (c.c₁ x a : ℝ) *
        ∑ b : Fin B, ((1 - t) * p x yRef a b + t * q x yRef a b) =
      (1 - t) * (∑ x, ∑ a, (c.c₁ x a : ℝ) * ∑ b, p x yRef a b) +
      t * (∑ x, ∑ a, (c.c₁ x a : ℝ) * ∑ b, q x yRef a b) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  have h3 : ∑ y : Y, ((ℓ y).c₀ : ℝ) * ∑ a : Fin A,
        ((1 - t) * p 0 y a ⟨1, hB⟩ + t * q 0 y a ⟨1, hB⟩) =
      (1 - t) * (∑ y, ((ℓ y).c₀ : ℝ) * ∑ a, p 0 y a ⟨1, hB⟩) +
      t * (∑ y, ((ℓ y).c₀ : ℝ) * ∑ a, q 0 y a ⟨1, hB⟩) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  have h4 : ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
        ((1 - t) * p x y a ⟨1, hB⟩ + t * q x y a ⟨1, hB⟩) =
      (1 - t) * (∑ y, ∑ x, ∑ a, ((ℓ y).c₁ x a : ℝ) * p x y a ⟨1, hB⟩) +
      t * (∑ y, ∑ x, ∑ a, ((ℓ y).c₁ x a : ℝ) * q x y a ⟨1, hB⟩) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  dsimp only at *
  rw [h2, h3, h4]; ring

lemma bellScoreWith_det {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (c : IntAffine X A)
    (f : Fin X → Fin A) (g : Y → Fin 2) :
    bellScoreWith hB yRef ℓ c (detBehav f g) =
      (c.eval f : ℝ) + ∑ y : Y, if g y = 1 then ((ℓ y).eval f : ℝ) else 0 := by
  unfold bellScoreWith detBehav IntAffine.eval
  push_cast
  have hA : ∀ x : Fin X,
      ∑ a : Fin A, (c.c₁ x a : ℝ) * ∑ b : Fin B,
        (if f x = a ∧ (g yRef).val = b.val then (1 : ℝ) else 0) = (c.c₁ x (f x) : ℝ) := by
    intro x
    rw [Finset.sum_eq_single (f x)]
    · rw [Finset.sum_eq_single ⟨(g yRef).val, by omega⟩]
      · simp
      · intro b _ hb
        simp [show (g yRef).val ≠ b.val from fun h => hb (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB1 : ∀ y : Y,
      ∑ a : Fin A, (if f 0 = a ∧ (g y).val = (1 : ℕ) then (1 : ℝ) else 0) =
        if g y = 1 then 1 else 0 := by
    intro y
    rw [Finset.sum_eq_single (f 0)]
    · cases hgy : g y using Fin.cases with
      | zero => simp
      | succ k => fin_cases k; simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ : ∀ y : Y, ∀ x : Fin X,
      ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
        (if f x = a ∧ (g y).val = (1 : ℕ) then (1 : ℝ) else 0) =
        if g y = 1 then ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
    intro y x
    rw [Finset.sum_eq_single (f x)]
    · cases hgy : g y using Fin.cases with
      | zero => simp
      | succ k => fin_cases k; simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hA, hB1, hJ]
  have hsumY :
      (∑ y : Y, ((ℓ y).c₀ : ℝ) * if g y = 1 then (1 : ℝ) else 0) +
      (∑ y : Y, ∑ x : Fin X, if g y = 1 then ((ℓ y).c₁ x (f x) : ℝ) else 0) =
      ∑ y : Y, if g y = 1 then ((ℓ y).c₀ : ℝ) + ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases hgy : g y = 1 <;> simp [hgy]
  linarith

lemma bellScoreWith_nonneg_of_local {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] [DecidableEq Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (c : IntAffine X A)
    (hc_min : ∀ f : Fin X → Fin A, c.eval f + ∑ y : Y, min ((ℓ y).eval f) 0 = 0)
    (p : Fin X → Y → Fin A → Fin B → ℝ)
    (w : (Fin X → Fin A) → (Y → Fin B) → ℝ)
    (hw_nn : ∀ f g, 0 ≤ w f g)
    (hw_sum : ∑ f : Fin X → Fin A, ∑ g : Y → Fin B, w f g = 1)
    (hp : ∀ x y a b, p x y a b = ∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0) :
    0 ≤ bellScoreWith hB yRef ℓ c p := by
  let b1 : Fin B := ⟨1, hB⟩
  have hscore : bellScoreWith hB yRef ℓ c p =
      ∑ f : Fin X → Fin A, ∑ g : Y → Fin B,
        w f g * ((c.eval f : ℝ) + ∑ y : Y, if g y = b1 then ((ℓ y).eval f : ℝ) else 0) := by
    unfold bellScoreWith IntAffine.eval
    simp_rw [hp]; push_cast
    have hc0 : (c.c₀ : ℝ) = ∑ f, ∑ g, w f g * (c.c₀ : ℝ) := by
      simp_rw [← Finset.sum_mul, hw_sum, one_mul]
    have hA : ∑ x : Fin X, ∑ a : Fin A, (c.c₁ x a : ℝ) * ∑ b : Fin B,
          ∑ f, ∑ g, (if f x = a ∧ g yRef = b then w f g else 0) =
        ∑ f, ∑ g, w f g * ∑ x : Fin X, (c.c₁ x (f x) : ℝ) := by
      calc ∑ x : Fin X, ∑ a : Fin A, (c.c₁ x a : ℝ) * ∑ b : Fin B,
              ∑ f, ∑ g, (if f x = a ∧ g yRef = b then w f g else 0)
          = ∑ x : Fin X, ∑ f, ∑ g, w f g * (c.c₁ x (f x) : ℝ) := by
            apply Finset.sum_congr rfl; intro x _
            have hswap : ∀ a : Fin A,
                (c.c₁ x a : ℝ) * ∑ b : Fin B, ∑ f, ∑ g, (if f x = a ∧ g yRef = b then w f g else 0) =
                ∑ f, ∑ g, (c.c₁ x a : ℝ) * if f x = a then w f g else 0 := by
              intro a
              rw [Finset.sum_comm (s := Finset.univ (α := Fin B))]
              have hinner : ∀ f : Fin X → Fin A,
                  ∑ b : Fin B, ∑ g : Y → Fin B, (if f x = a ∧ g yRef = b then w f g else 0) =
                  ∑ g : Y → Fin B, if f x = a then w f g else 0 := by
                intro f; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro g _
                rw [Finset.sum_eq_single (g yRef)]
                · simp
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [hinner, Finset.mul_sum]
            simp_rw [hswap]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (f x)]
            · simp [mul_comm]
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ f, ∑ g, w f g * ∑ x : Fin X, (c.c₁ x (f x) : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.mul_sum]
    have hB1 : ∑ y : Y, ((ℓ y).c₀ : ℝ) * ∑ a : Fin A,
          ∑ f, ∑ g, (if f 0 = a ∧ g y = b1 then w f g else 0) =
        ∑ f, ∑ g, w f g * ∑ y : Y, if g y = b1 then ((ℓ y).c₀ : ℝ) else 0 := by
      calc ∑ y : Y, ((ℓ y).c₀ : ℝ) * ∑ a : Fin A,
              ∑ f, ∑ g, (if f 0 = a ∧ g y = b1 then w f g else 0)
          = ∑ y : Y, ∑ f, ∑ g, w f g * (if g y = b1 then ((ℓ y).c₀ : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro y _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (f 0)]
            · by_cases hg : g y = b1 <;> simp [hg, mul_comm]
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ f, ∑ g, w f g * ∑ y : Y, if g y = b1 then ((ℓ y).c₀ : ℝ) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.mul_sum]
    have hJ : ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
          ∑ f, ∑ g, (if f x = a ∧ g y = b1 then w f g else 0) =
        ∑ f, ∑ g, w f g * ∑ y : Y, if g y = b1 then ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
      calc ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
              ∑ f, ∑ g, (if f x = a ∧ g y = b1 then w f g else 0)
          = ∑ y : Y, ∑ x : Fin X, ∑ f, ∑ g,
              w f g * (if g y = b1 then ((ℓ y).c₁ x (f x) : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro x _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (f x)]
            · by_cases hg : g y = b1 <;> simp [hg, mul_comm]
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ f, ∑ g, w f g * ∑ y : Y, if g y = b1 then ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
            calc ∑ y : Y, ∑ x : Fin X, ∑ f, ∑ g,
                    w f g * (if g y = b1 then ((ℓ y).c₁ x (f x) : ℝ) else 0)
                = ∑ y : Y, ∑ f, ∑ g, ∑ x : Fin X,
                    w f g * (if g y = b1 then ((ℓ y).c₁ x (f x) : ℝ) else 0) := by
                  apply Finset.sum_congr rfl; intro y _
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f _
                  rw [Finset.sum_comm]
              _ = ∑ f, ∑ g, ∑ y : Y, ∑ x : Fin X,
                    w f g * (if g y = b1 then ((ℓ y).c₁ x (f x) : ℝ) else 0) := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f _
                  rw [Finset.sum_comm]
              _ = ∑ f, ∑ g, w f g * ∑ y : Y, if g y = b1 then ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
                  apply Finset.sum_congr rfl; intro f _
                  apply Finset.sum_congr rfl; intro g _
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
                  by_cases hg : g y = b1 <;> simp [hg, Finset.mul_sum]
    rw [hc0, hA, hB1, hJ]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    congr 1
    have : (∑ y : Y, if g y = b1 then ((ℓ y).c₀ : ℝ) else 0) +
        (∑ y : Y, if g y = b1 then ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0) =
        ∑ y : Y, if g y = b1 then ((ℓ y).c₀ : ℝ) + ∑ x : Fin X, ((ℓ y).c₁ x (f x) : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases hg : g y = b1 <;> simp [hg]
    linarith
  rw [hscore]
  apply Finset.sum_nonneg; intro f _
  apply Finset.sum_nonneg; intro g _
  apply mul_nonneg (hw_nn f g)
  have hmin : (∑ y : Y, min ((ℓ y).eval f) 0) ≤
      ∑ y : Y, if g y = b1 then (ℓ y).eval f else 0 := by
    apply Finset.sum_le_sum; intro y _
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hcast : ((c.eval f + ∑ y : Y, min ((ℓ y).eval f) 0 : ℤ) : ℝ) ≤
      (c.eval f : ℝ) + ∑ y : Y, if g y = b1 then ((ℓ y).eval f : ℝ) else 0 := by
    have := (Int.cast_le (R := ℝ)).mpr hmin
    push_cast at this ⊢
    simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_zero, add_comm] using add_le_add_left this (c.eval f : ℝ)
  rw [hc_min f] at hcast
  simpa using hcast

/-- Reduced non-signaling binary coordinate type on `S : Finset Y`. -/
abbrev RedCoord (X A : ℕ) [NeZero A] {Y : Type*} (S : Finset Y) :=
  Unit ⊕ (Fin X × {a : Fin A // a ≠ 0}) ⊕ S ⊕ (S × Fin X × {a : Fin A // a ≠ 0})

def redVec {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hB : 1 < B)
    {Y : Type*} [Fintype Y] (yRef : Y) (S : Finset Y)
    (p : Fin X → Y → Fin A → Fin B → ℝ) : RedCoord X A S → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl (x, a)) => ∑ b : Fin B, p x yRef a.1 b
  | Sum.inr (Sum.inr (Sum.inl y)) => ∑ a : Fin A, p 0 y.1 a ⟨1, hB⟩
  | Sum.inr (Sum.inr (Sum.inr (y, x, a))) => p x y.1 a.1 ⟨1, hB⟩

def redDet {X A : ℕ} [NeZero X] [NeZero A] {Y : Type*} (S : Finset Y)
    (f : Fin X → Fin A) (g : Y → Fin 2) : RedCoord X A S → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl (x, a)) => if f x = a.1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl y)) => if g y.1 = 1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (y, x, a))) => if f x = a.1 ∧ g y.1 = 1 then 1 else 0

lemma redVec_eq_imp_eq {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hB : 1 < B)
    {Y : Type*} [Fintype Y] (yRef : Y) (S : Finset Y)
    (p q : Fin X → Y → Fin A → Fin B → ℝ)
    (hp_bin : ∀ x y a b, 2 ≤ b.val → p x y a b = 0)
    (hq_bin : ∀ x y a b, 2 ≤ b.val → q x y a b = 0)
    (hp_nsA : ∀ x y₁ y₂ a, ∑ b, p x y₁ a b = ∑ b, p x y₂ a b)
    (hq_nsA : ∀ x y₁ y₂ a, ∑ b, q x y₁ a b = ∑ b, q x y₂ a b)
    (hp_nsB : ∀ x₁ x₂ y b, ∑ a, p x₁ y a b = ∑ a, p x₂ y a b)
    (hq_nsB : ∀ x₁ x₂ y b, ∑ a, q x₁ y a b = ∑ a, q x₂ y a b)
    (hp_tot : ∀ x y, ∑ a, ∑ b, p x y a b = 1)
    (hq_tot : ∀ x y, ∑ a, ∑ b, q x y a b = 1)
    (heq : redVec hB yRef S p = redVec hB yRef S q) :
    ∀ x (y : S) a b, p x y.1 a b = q x y.1 a b := by
  let b0 : Fin B := ⟨0, by omega⟩
  let b1 : Fin B := ⟨1, hB⟩
  have hsum_bin : ∀ (r : Fin X → Y → Fin A → Fin B → ℝ),
      (∀ x y a b, 2 ≤ b.val → r x y a b = 0) →
      ∀ x y a, ∑ b : Fin B, r x y a b = r x y a b0 + r x y a b1 := by
    intro r hr x y a
    have h01 : b0 ≠ b1 := fun h => by have := congr_arg Fin.val h; simp [b0, b1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ b1⟩)]
    have hz : ∑ b ∈ (Finset.univ.erase b0).erase b1, r x y a b = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      have hne1 : b ≠ b1 := (Finset.mem_erase.mp hb).1
      have hne0 : b ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      apply hr; by_contra hlt; push_neg at hlt
      rcases b with ⟨bv, hbv⟩
      interval_cases bv
      · exact hne0 rfl
      · exact hne1 rfl
    rw [hz, add_zero]
  have hA_nz : ∀ x (a : Fin A), a ≠ 0 → ∑ b, p x yRef a b = ∑ b, q x yRef a b := by
    intro x a ha
    exact congrFun heq (Sum.inr (Sum.inl (x, ⟨a, ha⟩)))
  have hA_all : ∀ x (y : Y) (a : Fin A), ∑ b, p x y a b = ∑ b, q x y a b := by
    intro x y a
    rw [hp_nsA x y yRef a, hq_nsA x y yRef a]
    by_cases ha : a = 0
    · subst ha
      have hp1 : ∑ b, p x yRef 0 b + ∑ a ∈ Finset.univ.erase (0 : Fin A), ∑ b, p x yRef a b = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun a => ∑ b, p x yRef a b) (Finset.mem_univ (0 : Fin A))]; exact hp_tot x yRef
      have hq1 : ∑ b, q x yRef 0 b + ∑ a ∈ Finset.univ.erase (0 : Fin A), ∑ b, q x yRef a b = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun a => ∑ b, q x yRef a b) (Finset.mem_univ (0 : Fin A))]; exact hq_tot x yRef
      have heqs : ∑ a ∈ Finset.univ.erase (0 : Fin A), ∑ b, p x yRef a b =
          ∑ a ∈ Finset.univ.erase (0 : Fin A), ∑ b, q x yRef a b :=
        Finset.sum_congr rfl (fun a ha => hA_nz x a (Finset.mem_erase.mp ha).1)
      linarith
    · exact hA_nz x a ha
  have hJ1_nz : ∀ x (y : S) (a : Fin A), a ≠ 0 → p x y.1 a b1 = q x y.1 a b1 := by
    intro x y a ha
    exact congrFun heq (Sum.inr (Sum.inr (Sum.inr (y, x, ⟨a, ha⟩))))
  have hJ1_all : ∀ x (y : S) (a : Fin A), p x y.1 a b1 = q x y.1 a b1 := by
    intro x y a
    by_cases ha : a = 0
    · subst ha
      have hB1 : ∑ a' : Fin A, p x y.1 a' b1 = ∑ a' : Fin A, q x y.1 a' b1 := by
        rw [hp_nsB x 0 y.1 b1, hq_nsB x 0 y.1 b1]
        exact congrFun heq (Sum.inr (Sum.inr (Sum.inl y)))
      have hp1 : p x y.1 0 b1 + ∑ a' ∈ Finset.univ.erase (0 : Fin A), p x y.1 a' b1 = ∑ a', p x y.1 a' b1 :=
        Finset.add_sum_erase Finset.univ (fun a' => p x y.1 a' b1) (Finset.mem_univ (0 : Fin A))
      have hq1 : q x y.1 0 b1 + ∑ a' ∈ Finset.univ.erase (0 : Fin A), q x y.1 a' b1 = ∑ a', q x y.1 a' b1 :=
        Finset.add_sum_erase Finset.univ (fun a' => q x y.1 a' b1) (Finset.mem_univ (0 : Fin A))
      have heqs : ∑ a' ∈ Finset.univ.erase (0 : Fin A), p x y.1 a' b1 =
          ∑ a' ∈ Finset.univ.erase (0 : Fin A), q x y.1 a' b1 :=
        Finset.sum_congr rfl (fun a' ha' => hJ1_nz x y a' (Finset.mem_erase.mp ha').1)
      linarith
    · exact hJ1_nz x y a ha
  intro x y a b
  by_cases hb2 : 2 ≤ b.val
  · rw [hp_bin x y.1 a b hb2, hq_bin x y.1 a b hb2]
  · push_neg at hb2
    rcases b with ⟨bv, hbv⟩
    interval_cases bv
    · have hp01 := hsum_bin p hp_bin x y.1 a
      have hq01 := hsum_bin q hq_bin x y.1 a
      have hAm := hA_all x y.1 a
      have hJ1 := hJ1_all x y a
      have : p x y.1 a b0 = q x y.1 a b0 := by linarith
      exact this
    · exact hJ1_all x y a

/-- Dual-annihilator spanning theorem: if `u y₀ = 0`, vanishing of `u y` on ties, and
`uA f + ∑_{ℓ_y f < 0} u_y f = 0` force `uA = 0` and `u = 0`, then `redDet S` on tight pairs
spans all of `RedCoord X A S → ℝ`. -/
lemma span_tight_eq_top {X A : ℕ} [NeZero X] [NeZero A]
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (ℓ : Y → IntAffine X A) (y₀ : Y)
    (huniq : ∀ (uA : AffineFn X A) (u : Y → AffineFn X A),
      (∀ f, (u y₀).eval f = 0) →
      (∀ y f, (ℓ y).eval f = 0 → (u y).eval f = 0) →
      (∀ f, uA.eval f + ∑ y : Y, (if (ℓ y).eval f < 0 then (u y).eval f else 0) = 0) →
      (∀ f, uA.eval f = 0) ∧ (∀ y f, (u y).eval f = 0)) :
    let S := Finset.univ.erase y₀
    Submodule.span ℝ { v : RedCoord X A S → ℝ |
      ∃ (f : Fin X → Fin A) (g : Y → Fin 2), IsTight ℓ f g ∧ v = redDet S f g } = ⊤ := by
  intro S
  classical
  set W := Submodule.span ℝ { v : RedCoord X A S → ℝ |
    ∃ (f : Fin X → Fin A) (g : Y → Fin 2), IsTight ℓ f g ∧ v = redDet S f g }
  have hdual : ∀ φ : Module.Dual ℝ (RedCoord X A S → ℝ), (∀ v ∈ W, φ v = 0) → φ = 0 := by
    intro φ hφ
    have htight : ∀ f g, IsTight ℓ f g → φ (redDet S f g) = 0 := fun f g hfg =>
      hφ _ (Submodule.subset_span ⟨f, g, hfg, rfl⟩)
    let c₀ : ℝ := φ (Pi.single (Sum.inl ()) 1)
    let α : Fin X → Fin A → ℝ := fun x a =>
      if ha : a ≠ 0 then φ (Pi.single (Sum.inr (Sum.inl (x, ⟨a, ha⟩))) 1) else 0
    let β : Y → ℝ := fun y =>
      if hy : y ∈ S then φ (Pi.single (Sum.inr (Sum.inr (Sum.inl ⟨y, hy⟩))) 1) else 0
    let γ : Y → Fin X → Fin A → ℝ := fun y x a =>
      if h : y ∈ S ∧ a ≠ 0 then φ (Pi.single (Sum.inr (Sum.inr (Sum.inr (⟨y, h.1⟩, x, ⟨a, h.2⟩)))) 1) else 0
    let uA : AffineFn X A := ⟨c₀, α, fun x => by simp [α]⟩
    let u : Y → AffineFn X A := fun y => ⟨β y, γ y, fun x => by simp [γ]⟩
    have hφ_det : ∀ f g,
        φ (redDet S f g) = uA.eval f + ∑ y : Y, (if g y = 1 then (u y).eval f else 0) := by
      intro f g
      have hdecomp : redDet S f g = ∑ k : RedCoord X A S, redDet S f g k • Pi.single k (1 : ℝ) := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk'.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hdecomp, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hs1 : ∑ u0 : Unit, redDet S f g (Sum.inl u0) * φ (Pi.single (Sum.inl u0) 1) = c₀ := by
        simp [redDet, c₀]
      have hs2 : ∑ xa : Fin X × {a : Fin A // a ≠ 0},
          redDet S f g (Sum.inr (Sum.inl xa)) * φ (Pi.single (Sum.inr (Sum.inl xa)) 1) =
          ∑ x : Fin X, α x (f x) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x _
        by_cases hfx : f x = 0
        · simp only [hfx, α, dite_false]
          apply Finset.sum_eq_zero; intro a _
          simp [redDet, hfx, a.2.symm]
        · rw [Finset.sum_eq_single ⟨f x, hfx⟩]
          · simp [redDet, α, hfx]
          · intro a _ ha
            have : f x ≠ a.1 := fun h => ha (Subtype.ext h.symm)
            simp [redDet, this]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hs3 : ∑ y : S,
          redDet S f g (Sum.inr (Sum.inr (Sum.inl y))) *
            φ (Pi.single (Sum.inr (Sum.inr (Sum.inl y))) 1) =
          ∑ y : Y, if g y = 1 then β y else 0 := by
        have hsub : ∑ y : Y, (if g y = 1 then β y else 0) =
            ∑ y ∈ S, (if g y = 1 then β y else 0) := by
          rw [Finset.sum_subset (Finset.subset_univ S)]
          intro y _ hy; simp [β, hy]
        rw [hsub, ← Finset.sum_coe_sort S (fun y => if g y = 1 then β y else 0)]
        apply Finset.sum_congr rfl; intro y _
        by_cases hg : g y.1 = 1 <;> simp [redDet, β, y.2, hg]
      have hs4 : ∑ yxa : S × Fin X × {a : Fin A // a ≠ 0},
          redDet S f g (Sum.inr (Sum.inr (Sum.inr yxa))) *
            φ (Pi.single (Sum.inr (Sum.inr (Sum.inr yxa))) 1) =
          ∑ y : Y, if g y = 1 then ∑ x : Fin X, γ y x (f x) else 0 := by
        have hsub : ∑ y : Y, (if g y = 1 then ∑ x : Fin X, γ y x (f x) else 0) =
            ∑ y ∈ S, (if g y = 1 then ∑ x : Fin X, γ y x (f x) else 0) := by
          rw [Finset.sum_subset (Finset.subset_univ S)]
          intro y _ hy; simp [γ, hy]
        rw [hsub, ← Finset.sum_coe_sort S (fun y => if g y = 1 then ∑ x : Fin X, γ y x (f x) else 0)]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y _
        by_cases hg : g y.1 = 1
        · simp only [hg, ↓reduceIte]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hfx : f x = 0
          · simp only [hfx, γ, ↓reduceDIte, ne_eq, not_true_eq_false, and_false]
            apply Finset.sum_eq_zero; intro a _
            simp [redDet, hfx, Ne.symm a.2]
          · rw [Finset.sum_eq_single ⟨f x, hfx⟩]
            · simp [redDet, γ, y.2, hfx, hg]
            · intro a _ ha
              have : f x ≠ a.1 := fun h => ha (Subtype.ext h.symm)
              simp [redDet, this]
            · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hg, ↓reduceIte]
          apply Finset.sum_eq_zero; intro xa _
          simp [redDet, hg]
      rw [hs1, hs2, hs3, hs4]
      simp only [uA, u, AffineFn.eval]
      have hjoin :
          (∑ y : Y, if g y = 1 then β y else 0) +
          (∑ y : Y, if g y = 1 then ∑ x : Fin X, γ y x (f x) else 0) =
          ∑ y : Y, if g y = 1 then β y + ∑ x : Fin X, γ y x (f x) else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y _
        by_cases hg : g y = 1 <;> simp [hg]
      linarith
    have hu0 : ∀ f, (u y₀).eval f = 0 := by
      intro f
      simp [u, AffineFn.eval, β, γ, S]
    have hties : ∀ y f, (ℓ y).eval f = 0 → (u y).eval f = 0 := by
      intro y f htie
      have h1 := htight f (baseStrat ℓ f) (baseStrat_isTight ℓ f)
      have h2 := htight f (flipStrat ℓ f y) (flipStrat_isTight ℓ f htie)
      rw [hφ_det] at h1 h2
      have hdiff :
          (∑ y' : Y, if flipStrat ℓ f y y' = 1 then (u y').eval f else 0) -
          (∑ y' : Y, if baseStrat ℓ f y' = 1 then (u y').eval f else 0) = (u y).eval f := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
        · simp [flipStrat, baseStrat, htie]
        · intro y' _ hy'; simp [flipStrat, hy']
        · intro h; exact absurd (Finset.mem_univ y) h
      linarith
    have hbase : ∀ f, uA.eval f + ∑ y : Y, (if (ℓ y).eval f < 0 then (u y).eval f else 0) = 0 := by
      intro f
      have h1 := htight f (baseStrat ℓ f) (baseStrat_isTight ℓ f)
      rw [hφ_det] at h1
      convert h1 using 2
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : (ℓ y).eval f < 0 <;> simp [baseStrat, hy]
    obtain ⟨huA_z, hu_z⟩ := huniq uA u hu0 hties hbase
    have hc₀_z : c₀ = 0 := by
      have := huA_z (fun _ => 0); simpa [uA, AffineFn.eval_zero] using this
    have hα_z : ∀ x a, α x a = 0 := by
      intro x a
      have h1 := huA_z (singleStr x a)
      rw [AffineFn.eval_single] at h1
      have : uA.c₀ = 0 := hc₀_z
      linarith
    have hβ_z : ∀ y, β y = 0 := by
      intro y
      have := hu_z y (fun _ => 0); simpa [u, AffineFn.eval_zero] using this
    have hγ_z : ∀ y x a, γ y x a = 0 := by
      intro y x a
      have h1 := hu_z y (singleStr x a)
      rw [AffineFn.eval_single] at h1
      have : (u y).c₀ = 0 := hβ_z y
      linarith
    apply LinearMap.ext; intro v
    have hdecomp : v = ∑ k : RedCoord X A S, v k • Pi.single k (1 : ℝ) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk'.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hdecomp, map_sum, LinearMap.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    rw [map_smul, smul_eq_mul]
    have hk0 : φ (Pi.single k 1) = 0 := by
      rcases k with u0 | (⟨x, a⟩ | (y | ⟨y, x, a⟩))
      · cases u0; exact hc₀_z
      · have := hα_z x a.1; simpa [α, a.2] using this
      · have := hβ_z y.1; simpa [β, y.2] using this
      · have := hγ_z y.1 x a.1; simpa [γ, y.2, a.2] using this
    rw [hk0, mul_zero]
  by_contra hne
  have hne_bot : W.dualAnnihilator ≠ ⊥ := by
    intro hbot
    apply hne
    have htop := congr_arg Submodule.dualCoannihilator hbot
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.dualCoannihilator_bot] at htop
    exact htop
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact hφ_ne (hdual φ (fun v hv => (Submodule.mem_dualAnnihilator _).mp hφ_mem v hv))

/-- Lift a signed linear combination of tight behaviors on `S` to a real weight function
`m : (Fin X → Fin A) → (S → Fin B) → ℝ` matching `q` on `S`. -/
lemma exists_signed_weights_on_S {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] [DecidableEq Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (y₀ : Y)
    (huniq : ∀ (uA : AffineFn X A) (u : Y → AffineFn X A),
      (∀ f, (u y₀).eval f = 0) →
      (∀ y f, (ℓ y).eval f = 0 → (u y).eval f = 0) →
      (∀ f, uA.eval f + ∑ y : Y, (if (ℓ y).eval f < 0 then (u y).eval f else 0) = 0) →
      (∀ f, uA.eval f = 0) ∧ (∀ y f, (u y).eval f = 0))
    (q : Fin X → Y → Fin A → Fin B → ℝ)
    (hq_bin : ∀ x y a b, 2 ≤ b.val → q x y a b = 0)
    (hq_nsA : ∀ x y₁ y₂ a, ∑ b, q x y₁ a b = ∑ b, q x y₂ a b)
    (hq_nsB : ∀ x₁ x₂ y b, ∑ a, q x₁ y a b = ∑ a, q x₂ y a b)
    (hq_tot : ∀ x y, ∑ a, ∑ b, q x y a b = 1) :
    let S := Finset.univ.erase y₀
    ∃ m : (Fin X → Fin A) → (S → Fin B) → ℝ,
      (∀ f g, (∃ gFull : Y → Fin 2, IsTight ℓ f gFull ∧ ∀ y : S, (gFull y.1).val = (g y).val) ∨ m f g = 0) ∧
      (∑ f, ∑ g, m f g = 1) ∧
      (∀ x (y : S) a b, q x y.1 a b = ∑ f, ∑ g, if f x = a ∧ g y = b then m f g else 0) := by
  intro S
  have hspan := span_tight_eq_top ℓ y₀ huniq
  have hmem : redVec hB yRef S q ∈
      Submodule.span ℝ { v : RedCoord X A S → ℝ |
        ∃ (f : Fin X → Fin A) (g : Y → Fin 2), IsTight ℓ f g ∧ v = redDet S f g } := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_iff_exists_finset_subset] at hmem
  obtain ⟨r, t, ht_sub, _, hr_eq⟩ := hmem
  -- For each v ∈ t, pick a tight pair (fv, gv) with redDet S fv gv = v
  choose fv gv hfg_tight hfg_eq using fun (v : t) => ht_sub v.2
  let projB : (Y → Fin 2) → (S → Fin B) := fun g y => ⟨(g y.1).val, by omega⟩
  let m : (Fin X → Fin A) → (S → Fin B) → ℝ := fun f g =>
    ∑ v : t, if fv v = f ∧ projB (gv v) = g then r v.1 else 0
  have hm_supp : ∀ f g,
      (∃ gFull : Y → Fin 2, IsTight ℓ f gFull ∧ ∀ y : S, (gFull y.1).val = (g y).val) ∨ m f g = 0 := by
    intro f g
    by_cases hex : ∃ v : t, fv v = f ∧ projB (gv v) = g
    · obtain ⟨v, hfv, hgv⟩ := hex
      left; refine ⟨gv v, hfv ▸ hfg_tight v, fun y => ?_⟩
      have := congrFun hgv y; exact congr_arg Fin.val this
    · right; apply Finset.sum_eq_zero; intro v _
      simp only [ite_eq_right_iff]; intro h; exact absurd ⟨v, h⟩ hex
  have hm_eval : ∀ k : RedCoord X A S,
      (∑ v : t, r v.1 * redDet S (fv v) (gv v) k) = redVec hB yRef S q k := by
    intro k
    have := congrFun hr_eq k
    rw [Finset.sum_apply] at this
    rw [← this]
    conv_rhs => rw [← Finset.sum_coe_sort t (fun v => (r v • v) k)]
    apply Finset.sum_congr rfl; intro v _
    simp only [Pi.smul_apply, smul_eq_mul, hfg_eq v]
  have hm_sum : ∑ f : Fin X → Fin A, ∑ g : S → Fin B, m f g = 1 := by
    have h0 := hm_eval (Sum.inl ())
    simp only [redDet, redVec, mul_one] at h0
    rw [← h0]
    simp only [m]
    calc ∑ f, ∑ g, ∑ v : t, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0)
        = ∑ f, ∑ v : t, ∑ g, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : t, ∑ f, ∑ g, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0) :=
          Finset.sum_comm
      _ = ∑ v : t, r v.1 := by
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_eq_single (fv v)]
          · rw [Finset.sum_eq_single (projB (gv v))]
            · simp
            · intro g _ hg; simp [Ne.symm hg]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro f _ hf; simp [Ne.symm hf]
          · intro h; exact absurd (Finset.mem_univ _) h
  let qm : Fin X → Y → Fin A → Fin B → ℝ := fun x y a b =>
    if hy : y ∈ S then ∑ f, ∑ g, if f x = a ∧ g ⟨y, hy⟩ = b then m f g else 0 else 0
  have hqm_bin : ∀ x y a b, 2 ≤ b.val → qm x y a b = 0 := by
    intro x y a b hb2
    simp only [qm]
    split_ifs with hy
    · apply Finset.sum_eq_zero; intro f _
      apply Finset.sum_eq_zero; intro g _
      split_ifs with h
      · rcases hm_supp f g with ⟨gF, _, hgF⟩ | hm0
        · have := hgF ⟨y, hy⟩; rw [h.2] at this; omega
        · exact hm0
      · rfl
    · rfl
  have hqm_nsA : ∀ x y₁ y₂ a, y₁ ∈ S → y₂ ∈ S → ∑ b, qm x y₁ a b = ∑ b, qm x y₂ a b := by
    intro x y₁ y₂ a h1 h2
    have hcalc : ∀ (y : Y) (hy : y ∈ S),
        ∑ b : Fin B, qm x y a b = ∑ f, ∑ g, if f x = a then m f g else 0 := by
      intro y hy
      simp only [qm, hy, dite_true]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [Finset.sum_eq_single (g ⟨y, hy⟩)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcalc y₁ h1, hcalc y₂ h2]
  have hqm_nsB : ∀ x₁ x₂ y b, ∑ a, qm x₁ y a b = ∑ a, qm x₂ y a b := by
    intro x₁ x₂ y b
    simp only [qm]
    split_ifs with hy
    · have hcalc : ∀ x, ∑ a : Fin A, ∑ f, ∑ g, (if f x = a ∧ g ⟨y, hy⟩ = b then m f g else 0) =
          ∑ f, ∑ g, if g ⟨y, hy⟩ = b then m f g else 0 := by
        intro x
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro f _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro g _
        rw [Finset.sum_eq_single (f x)]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcalc x₁, hcalc x₂]
    · rfl
  have hqm_tot : ∀ x y, y ∈ S → ∑ a, ∑ b, qm x y a b = 1 := by
    intro x y hy
    simp only [qm, hy, dite_true]
    calc ∑ a, ∑ b, ∑ f, ∑ g, (if f x = a ∧ g ⟨y, hy⟩ = b then m f g else 0)
        = ∑ f, ∑ g, ∑ a, ∑ b, (if f x = a ∧ g ⟨y, hy⟩ = b then m f g else 0) := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin B))]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f _
          rw [Finset.sum_comm]
      _ = ∑ f, ∑ g, m f g := by
          apply Finset.sum_congr rfl; intro f _
          apply Finset.sum_congr rfl; intro g _
          rw [Finset.sum_eq_single (f x)]
          · rw [Finset.sum_eq_single (g ⟨y, hy⟩)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := hm_sum
  have hqm_match : ∀ x (y : S) a b, q x y.1 a b = qm x y.1 a b := by
    -- Match on RedCoord directly!
    have hsum_bin : ∀ (r : Fin X → Y → Fin A → Fin B → ℝ),
        (∀ x y a b, 2 ≤ b.val → r x y a b = 0) →
        ∀ x y a, ∑ b : Fin B, r x y a b = r x y a ⟨0, by omega⟩ + r x y a ⟨1, hB⟩ := by
      intro r hr x y a
      let b0 : Fin B := ⟨0, by omega⟩; let b1 : Fin B := ⟨1, hB⟩
      have h01 : b0 ≠ b1 := fun h => by have := congr_arg Fin.val h; simp [b0, b1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ b1⟩)]
      have hz : ∑ b ∈ (Finset.univ.erase b0).erase b1, r x y a b = 0 := by
        apply Finset.sum_eq_zero; intro b hb
        have hne1 : b ≠ b1 := (Finset.mem_erase.mp hb).1
        have hne0 : b ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        apply hr; by_contra hlt; push Not at hlt
        rcases b with ⟨bv, hbv⟩; interval_cases bv
        · exact hne0 rfl
        · exact hne1 rfl
      rw [hz, add_zero]
    have hA_nz : ∀ x (y : S) (a : Fin A), a ≠ 0 → ∑ b, qm x y.1 a b = ∑ b, q x y.1 a b := by
      intro x y a ha
      have h := hm_eval (Sum.inr (Sum.inl (x, ⟨a, ha⟩)))
      simp only [redVec, redDet] at h
      rw [hq_nsA x y.1 yRef a, ← h]
      calc ∑ b, qm x y.1 a b
          = ∑ f, ∑ g, if f x = a then m f g else 0 := by
            simp only [qm, y.2, dite_true]
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (g y)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ v : t, r v.1 * (if fv v x = a then (1 : ℝ) else 0) := by
            simp only [m]
            calc ∑ f, ∑ g, (if f x = a then ∑ v : t, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0) else 0)
                = ∑ f, ∑ g, ∑ v : t, (if f x = a ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
                  apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
                  by_cases h1 : f x = a <;> simp [h1]
              _ = ∑ v : t, ∑ f, ∑ g, (if f x = a ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
                  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
              _ = ∑ v : t, r v.1 * (if fv v x = a then (1 : ℝ) else 0) := by
                  apply Finset.sum_congr rfl; intro v _
                  rw [Finset.sum_eq_single (fv v)]
                  · rw [Finset.sum_eq_single (projB (gv v))]
                    · by_cases h : fv v x = a <;> simp [h]
                    · intro g _ hg; simp [Ne.symm hg]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro f _ hf; simp [Ne.symm hf]
                  · intro h; exact absurd (Finset.mem_univ _) h
    have hA_all : ∀ x (y : S) (a : Fin A), ∑ b, qm x y.1 a b = ∑ b, q x y.1 a b := by
      intro x y a
      by_cases ha : a = 0
      · subst ha
        have h1 := hqm_tot x y.1 y.2
        have h2 := hq_tot x y.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at h1 h2
        have hs : ∑ a' ∈ Finset.univ.erase 0, ∑ b, qm x y.1 a' b =
            ∑ a' ∈ Finset.univ.erase 0, ∑ b, q x y.1 a' b :=
          Finset.sum_congr rfl (fun a' ha' => hA_nz x y a' (Finset.mem_erase.mp ha').1)
        linarith
      · exact hA_nz x y a ha
    have hJ1_nz : ∀ x (y : S) (a : Fin A), a ≠ 0 → qm x y.1 a ⟨1, hB⟩ = q x y.1 a ⟨1, hB⟩ := by
      intro x y a ha
      have h := hm_eval (Sum.inr (Sum.inr (Sum.inr (y, x, ⟨a, ha⟩))))
      simp only [redVec, redDet] at h
      rw [← h]
      simp only [qm, y.2, dite_true, m]
      calc ∑ f, ∑ g, (if f x = a ∧ g y = ⟨1, hB⟩ then
              ∑ v : t, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0) else 0)
          = ∑ f, ∑ g, ∑ v : t,
              (if f x = a ∧ g y = ⟨1, hB⟩ ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
            apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
            by_cases h : f x = a ∧ g y = ⟨1, hB⟩
            · simp only [h, true_and, ↓reduceIte]
            · simp only [h, ↓reduceIte, false_and, Finset.sum_const_zero]
              rw [Finset.sum_eq_zero]; intro v _; exact if_neg (fun hv => h ⟨hv.1, hv.2.1⟩)
        _ = ∑ v : t, ∑ f, ∑ g,
              (if f x = a ∧ g y = ⟨1, hB⟩ ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
        _ = ∑ v : t, r v.1 * (if fv v x = a ∧ gv v y.1 = 1 then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_eq_single (fv v)]
            · rw [Finset.sum_eq_single (projB (gv v))]
              · have hproj : projB (gv v) y = ⟨1, hB⟩ ↔ gv v y.1 = 1 := by
                  constructor
                  · intro hp; exact Fin.ext (by simpa [projB] using congr_arg Fin.val hp)
                  · intro hp; exact Fin.ext (by simp [projB, hp])
                by_cases h1 : fv v x = a <;> by_cases h2 : gv v y.1 = 1 <;>
                  simp [h1, h2, hproj]
              · intro g _ hg; simp [Ne.symm hg]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro f _ hf; simp [Ne.symm hf]
            · intro h; exact absurd (Finset.mem_univ _) h
    have hB1 : ∀ (y : S), ∑ a, qm 0 y.1 a ⟨1, hB⟩ = ∑ a, q 0 y.1 a ⟨1, hB⟩ := by
      intro y
      have h := hm_eval (Sum.inr (Sum.inr (Sum.inl y)))
      simp only [redVec, redDet] at h
      rw [← h]
      calc ∑ a, qm 0 y.1 a ⟨1, hB⟩
          = ∑ f, ∑ g, if g y = ⟨1, hB⟩ then m f g else 0 := by
            simp only [qm, y.2, dite_true]
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_eq_single (f 0)]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ v : t, r v.1 * (if gv v y.1 = 1 then (1 : ℝ) else 0) := by
            simp only [m]
            calc ∑ f, ∑ g, (if g y = ⟨1, hB⟩ then
                    ∑ v : t, (if fv v = f ∧ projB (gv v) = g then r v.1 else 0) else 0)
                = ∑ f, ∑ g, ∑ v : t,
                    (if g y = ⟨1, hB⟩ ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
                  apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
                  by_cases h : g y = ⟨1, hB⟩ <;> simp [h]
              _ = ∑ v : t, ∑ f, ∑ g,
                    (if g y = ⟨1, hB⟩ ∧ fv v = f ∧ projB (gv v) = g then r v.1 else 0) := by
                  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
              _ = ∑ v : t, r v.1 * (if gv v y.1 = 1 then (1 : ℝ) else 0) := by
                  apply Finset.sum_congr rfl; intro v _
                  rw [Finset.sum_eq_single (fv v)]
                  · rw [Finset.sum_eq_single (projB (gv v))]
                    · have hproj : projB (gv v) y = ⟨1, hB⟩ ↔ gv v y.1 = 1 := by
                        constructor
                        · intro hp; exact Fin.ext (by simpa [projB] using congr_arg Fin.val hp)
                        · intro hp; exact Fin.ext (by simp [projB, hp])
                      by_cases h2 : gv v y.1 = 1 <;> simp [h2, hproj]
                    · intro g _ hg; simp [Ne.symm hg]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro f _ hf; simp [Ne.symm hf]
                  · intro h; exact absurd (Finset.mem_univ _) h
    have hJ1_all : ∀ x (y : S) (a : Fin A), qm x y.1 a ⟨1, hB⟩ = q x y.1 a ⟨1, hB⟩ := by
      intro x y a
      by_cases ha : a = 0
      · subst ha
        have hBx : ∑ a', qm x y.1 a' ⟨1, hB⟩ = ∑ a', q x y.1 a' ⟨1, hB⟩ := by
          rw [hqm_nsB x 0 y.1 ⟨1, hB⟩, hq_nsB x 0 y.1 ⟨1, hB⟩]; exact hB1 y
        have hm0 : qm x y.1 0 ⟨1, hB⟩ + ∑ a' ∈ Finset.univ.erase (0 : Fin A), qm x y.1 a' ⟨1, hB⟩ =
            ∑ a', qm x y.1 a' ⟨1, hB⟩ := Finset.add_sum_erase Finset.univ (fun a' => qm x y.1 a' ⟨1, hB⟩) (Finset.mem_univ (0 : Fin A))
        have hq0 : q x y.1 0 ⟨1, hB⟩ + ∑ a' ∈ Finset.univ.erase (0 : Fin A), q x y.1 a' ⟨1, hB⟩ =
            ∑ a', q x y.1 a' ⟨1, hB⟩ := Finset.add_sum_erase Finset.univ (fun a' => q x y.1 a' ⟨1, hB⟩) (Finset.mem_univ (0 : Fin A))
        have hs : ∑ a' ∈ Finset.univ.erase (0 : Fin A), qm x y.1 a' ⟨1, hB⟩ =
            ∑ a' ∈ Finset.univ.erase (0 : Fin A), q x y.1 a' ⟨1, hB⟩ :=
          Finset.sum_congr rfl (fun a' ha' => hJ1_nz x y a' (Finset.mem_erase.mp ha').1)
        linarith
      · exact hJ1_nz x y a ha
    intro x y a b
    by_cases hb2 : 2 ≤ b.val
    · rw [hq_bin x y.1 a b hb2, hqm_bin x y.1 a b hb2]
    · push Not at hb2; rcases b with ⟨bv, hbv⟩; interval_cases bv
      · have h1 := hsum_bin q hq_bin x y.1 a
        have h2 := hsum_bin qm hqm_bin x y.1 a
        have hAm := hA_all x y a
        have hJ1 := hJ1_all x y a
        linarith
      · exact (hJ1_all x y a).symm
  refine ⟨m, hm_supp, hm_sum, fun x y a b => ?_⟩
  rw [hqm_match x y a b]; simp [qm, y.2]

/-- A finite convex combination of deterministic behaviors is quantum (diagonal state). -/
lemma isQuantum_of_local {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (w : (Fin X → Fin A) → (Y → Fin B) → ℝ)
    (hw_nn : ∀ f g, 0 ≤ w f g)
    (hw_sum : ∑ f, ∑ g, w f g = 1)
    (p : Fin X → Y → Fin A → Fin B → ℝ)
    (hp : ∀ x y a b, p x y a b = ∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0) :
    ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (p x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)) := by
  let ι := (Fin X → Fin A) × (Y → Fin B)
  let d := Fintype.card ι
  let e : Fin d ≃ ι := (Fintype.equivFin ι).symm
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(fun _ => 0, fun _ => 0)⟩
  let ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.diagonal fun ij => if ij.1 = ij.2 then (w (e ij.1).1 (e ij.1).2 : ℂ) else 0
  let M : Fin X → Fin A → Matrix (Fin d) (Fin d) ℂ := fun x a =>
    Matrix.diagonal fun i => if (e i).1 x = a then (1 : ℂ) else 0
  let N : Y → Fin B → Matrix (Fin d) (Fin d) ℂ := fun y b =>
    Matrix.diagonal fun j => if (e j).2 y = b then (1 : ℂ) else 0
  refine ⟨d, d, hd, hd, ρ, M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext ⟨i1, j1⟩ ⟨i2, j2⟩
      simp only [ρ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hi : i1 = i2
      · by_cases hj : j1 = j2
        · subst hi; subst hj; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [hi, hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
    · simp only [ρ, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [Complex.le_def]; constructor
      · simp only [Complex.zero_re]
        rw [show (∑ x : Fin d × Fin d, star (v x) * ((if x.1 = x.2 then (w (e x.1).1 (e x.1).2 : ℂ) else 0) * v x)).re =
            ∑ x : Fin d × Fin d, (star (v x) * ((if x.1 = x.2 then (w (e x.1).1 (e x.1).2 : ℂ) else 0) * v x)).re from
          map_sum Complex.reAddGroupHom _ _]
        apply Finset.sum_nonneg; intro ⟨i, j⟩ _
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Complex.star_def, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
            sub_zero, zero_mul, add_zero]
          nlinarith [hw_nn (e i).1 (e i).2, sq_nonneg (v (i, i)).re, sq_nonneg (v (i, i)).im]
        · simp [hij]
      · simp only [Complex.zero_im]
        rw [show (∑ x : Fin d × Fin d, star (v x) * ((if x.1 = x.2 then (w (e x.1).1 (e x.1).2 : ℂ) else 0) * v x)).im =
            ∑ x : Fin d × Fin d, (star (v x) * ((if x.1 = x.2 then (w (e x.1).1 (e x.1).2 : ℂ) else 0) * v x)).im from
          map_sum Complex.imAddGroupHom _ _]
        symm
        apply Finset.sum_eq_zero; intro ⟨i, j⟩ _
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Complex.star_def, Complex.mul_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        · simp [hij]
  · simp only [ρ, Matrix.trace_diagonal, Fintype.sum_prod_type]
    have : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (w (e i).1 (e i).2 : ℂ) else 0) =
        ∑ i : Fin d, (w (e i).1 (e i).2 : ℂ) := by
      apply Finset.sum_congr rfl; intro i _; simp
    rw [this, e.sum_comp (fun fg => (w fg.1 fg.2 : ℂ))]
    rw [Fintype.sum_prod_type]
    have : (∑ f, ∑ g, (w f g : ℂ)) = ((∑ f, ∑ g, w f g : ℝ) : ℂ) := by
      change (∑ f, ∑ g, Complex.ofRealHom (w f g)) = Complex.ofRealHom (∑ f, ∑ g, w f g)
      rw [map_sum Complex.ofRealHom]; apply Finset.sum_congr rfl; intro f _
      exact (map_sum Complex.ofRealHom _ _).symm
    rw [this, hw_sum]; norm_num
  · intro x a
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext i j; simp only [M, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp only [M, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [Complex.le_def]; constructor
      · simp only [Complex.zero_re]
        rw [show (∑ i : Fin d, star (v i) * ((if (e i).1 x = a then (1 : ℂ) else 0) * v i)).re =
            ∑ i : Fin d, (star (v i) * ((if (e i).1 x = a then (1 : ℂ) else 0) * v i)).re from
          map_sum Complex.reAddGroupHom _ _]
        apply Finset.sum_nonneg; intro i _
        split_ifs
        · simp only [one_mul, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
        · simp
      · simp only [Complex.zero_im]
        rw [show (∑ i : Fin d, star (v i) * ((if (e i).1 x = a then (1 : ℂ) else 0) * v i)).im =
            ∑ i : Fin d, (star (v i) * ((if (e i).1 x = a then (1 : ℂ) else 0) * v i)).im from
          map_sum Complex.imAddGroupHom _ _]
        symm
        apply Finset.sum_eq_zero; intro i _
        split_ifs
        · simp only [one_mul, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        · simp
  · intro x; ext i j; simp only [M, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      rw [Finset.sum_eq_single ((e i).1 x)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp [h]
  · intro y b
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext i j; simp only [N, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp only [N, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [Complex.le_def]; constructor
      · simp only [Complex.zero_re]
        rw [show (∑ j : Fin d, star (v j) * ((if (e j).2 y = b then (1 : ℂ) else 0) * v j)).re =
            ∑ j : Fin d, (star (v j) * ((if (e j).2 y = b then (1 : ℂ) else 0) * v j)).re from
          map_sum Complex.reAddGroupHom _ _]
        apply Finset.sum_nonneg; intro j _
        split_ifs
        · simp only [one_mul, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg (v j).re, sq_nonneg (v j).im]
        · simp
      · simp only [Complex.zero_im]
        rw [show (∑ j : Fin d, star (v j) * ((if (e j).2 y = b then (1 : ℂ) else 0) * v j)).im =
            ∑ j : Fin d, (star (v j) * ((if (e j).2 y = b then (1 : ℂ) else 0) * v j)).im from
          map_sum Complex.imAddGroupHom _ _]
        symm
        apply Finset.sum_eq_zero; intro j _
        split_ifs
        · simp only [one_mul, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        · simp
  · intro y; ext i j; simp only [N, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      rw [Finset.sum_eq_single ((e i).2 y)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp [h]
  · intro x y a b
    have hdiag : Matrix.kroneckerMap (· * ·) (M x a) (N y b) =
        Matrix.diagonal fun ij : Fin d × Fin d =>
          (if (e ij.1).1 x = a then (1 : ℂ) else 0) * (if (e ij.2).2 y = b then (1 : ℂ) else 0) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [M, N, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    rw [hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_prod_type]
    have : ∑ i : Fin d, ∑ j : Fin d,
          (if i = j then (w (e i).1 (e i).2 : ℂ) else 0) *
          ((if (e i).1 x = a then (1 : ℂ) else 0) * (if (e j).2 y = b then (1 : ℂ) else 0)) =
        ∑ i : Fin d, if (e i).1 x = a ∧ (e i).2 y = b then (w (e i).1 (e i).2 : ℂ) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · by_cases h1 : (e i).1 x = a <;> by_cases h2 : (e i).2 y = b <;> simp [h1, h2]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, e.sum_comp (fun fg => if fg.1 x = a ∧ fg.2 y = b then (w fg.1 fg.2 : ℂ) else 0),
        Fintype.sum_prod_type, hp x y a b]
    change Complex.ofRealHom (∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0) = _
    rw [map_sum Complex.ofRealHom]
    apply Finset.sum_congr rfl; intro f _
    rw [map_sum Complex.ofRealHom]
    apply Finset.sum_congr rfl; intro g _
    split_ifs <;> simp

/-- Direct-sum convexity of quantum behaviors (for arbitrary `Y`). -/
lemma isQuantum_mix {X A B : ℕ} {Y : Type*} [Fintype Y]
    {p q : Fin X → Y → Fin A → Fin B → ℝ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hp : ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (p x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)))
    (hq : ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (q x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b))) :
    ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (((1 - ε) * p x y a b + ε * q x y a b : ℝ) : ℂ) =
        Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)) := by
  obtain ⟨dA1, dB1, hdA1, hdB1, ρ1, M1, N1, hρ1, htr1, hM1, hMs1, hN1, hNs1, hP1⟩ := hp
  obtain ⟨dA2, dB2, hdA2, hdB2, ρ2, M2, N2, hρ2, htr2, hM2, hMs2, hN2, hNs2, hP2⟩ := hq
  let eA : Fin (dA1 + dA2) ≃ Fin dA1 ⊕ Fin dA2 := finSumFinEquiv.symm
  let eB : Fin (dB1 + dB2) ≃ Fin dB1 ⊕ Fin dB2 := finSumFinEquiv.symm
  let ρ : Matrix (Fin (dA1 + dA2) × Fin (dB1 + dB2)) (Fin (dA1 + dA2) × Fin (dB1 + dB2)) ℂ :=
    fun ⟨i1, j1⟩ ⟨i2, j2⟩ =>
      match eA i1, eB j1, eA i2, eB j2 with
      | Sum.inl a1, Sum.inl b1, Sum.inl a2, Sum.inl b2 => ((1 - ε : ℝ) : ℂ) * ρ1 (a1, b1) (a2, b2)
      | Sum.inr a1, Sum.inr b1, Sum.inr a2, Sum.inr b2 => (ε : ℂ) * ρ2 (a1, b1) (a2, b2)
      | _, _, _, _ => 0
  let M : Fin X → Fin A → Matrix (Fin (dA1 + dA2)) (Fin (dA1 + dA2)) ℂ := fun x a i1 i2 =>
    match eA i1, eA i2 with
    | Sum.inl a1, Sum.inl a2 => M1 x a a1 a2
    | Sum.inr a1, Sum.inr a2 => M2 x a a1 a2
    | _, _ => 0
  let N : Y → Fin B → Matrix (Fin (dB1 + dB2)) (Fin (dB1 + dB2)) ℂ := fun y b j1 j2 =>
    match eB j1, eB j2 with
    | Sum.inl b1, Sum.inl b2 => N1 y b b1 b2
    | Sum.inr b1, Sum.inr b2 => N2 y b b1 b2
    | _, _ => 0
  -- Helper: block-diagonal PSD for any direct sum of matrices
  have hblk_psd : ∀ {n1 n2 : ℕ} (e : Fin (n1 + n2) ≃ Fin n1 ⊕ Fin n2)
      (A1 : Matrix (Fin n1) (Fin n1) ℂ) (A2 : Matrix (Fin n2) (Fin n2) ℂ),
      A1.PosSemidef → A2.PosSemidef →
      (Matrix.of fun i j => match e i, e j with
        | Sum.inl a, Sum.inl b => A1 a b
        | Sum.inr a, Sum.inr b => A2 a b
        | _, _ => 0).PosSemidef := by
    intro n1 n2 e A1 A2 h1 h2
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      cases hi : e i <;> cases hj : e j
      · simpa using congr_fun₂ h1.1 _ _
      · simp
      · simp
      · simpa using congr_fun₂ h2.1 _ _
    · intro x
      let x1 : Fin n1 → ℂ := fun a => x (e.symm (Sum.inl a))
      let x2 : Fin n2 → ℂ := fun a => x (e.symm (Sum.inr a))
      have heq : star x ⬝ᵥ (Matrix.of fun i j => match e i, e j with
            | Sum.inl a, Sum.inl b => A1 a b
            | Sum.inr a, Sum.inr b => A2 a b
            | _, _ => 0).mulVec x =
          star x1 ⬝ᵥ A1.mulVec x1 + star x2 ⬝ᵥ A2.mulVec x2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        rw [← e.symm.sum_comp, Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl; intro a _
          simp only [Equiv.apply_symm_apply, x1, Pi.star_apply]
          congr 1; rw [← e.symm.sum_comp, Fintype.sum_sum_type]
          simp [Equiv.apply_symm_apply]
        · apply Finset.sum_congr rfl; intro a _
          simp only [Equiv.apply_symm_apply, x2, Pi.star_apply]
          congr 1; rw [← e.symm.sum_comp, Fintype.sum_sum_type]
          simp [Equiv.apply_symm_apply]
      rw [heq]
      have hz1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 x1
      have hz2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 x2
      rw [Complex.le_def] at hz1 hz2 ⊢
      exact ⟨add_nonneg hz1.1 hz2.1, by simp [← hz1.2, ← hz2.2]⟩
  refine ⟨dA1 + dA2, dB1 + dB2, by omega, by omega, ρ, M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ρ.PosSemidef
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext ⟨i1, j1⟩ ⟨i2, j2⟩
      change star (ρ (i2, j2) (i1, j1)) = ρ (i1, j1) (i2, j2)
      dsimp only [ρ]
      cases hi1 : eA i1 with
      | inl a1 => cases hj1 : eB j1 with
        | inl b1 => cases hi2 : eA i2 with
          | inl a2 => cases hj2 : eB j2 with
            | inl b2 =>
              have hh := congr_fun₂ hρ1.1 (a1, b1) (a2, b2)
              change star (ρ1 (a2, b2) (a1, b1)) = ρ1 (a1, b1) (a2, b2) at hh
              rw [star_mul', hh]; simp [mul_comm]
            | inr b2 => simp
          | inr a2 => simp
        | inr b1 => simp
      | inr a1 => cases hj1 : eB j1 with
        | inl b1 => simp
        | inr b1 => cases hi2 : eA i2 with
          | inl a2 => simp
          | inr a2 => cases hj2 : eB j2 with
            | inl b2 => simp
            | inr b2 =>
              have hh := congr_fun₂ hρ2.1 (a1, b1) (a2, b2)
              change star (ρ2 (a2, b2) (a1, b1)) = ρ2 (a1, b1) (a2, b2) at hh
              rw [star_mul', hh]; simp [mul_comm]
    · intro x
      let x1 : Fin dA1 × Fin dB1 → ℂ := fun ab => x (eA.symm (Sum.inl ab.1), eB.symm (Sum.inl ab.2))
      let x2 : Fin dA2 × Fin dB2 → ℂ := fun ab => x (eA.symm (Sum.inr ab.1), eB.symm (Sum.inr ab.2))
      have heq : star x ⬝ᵥ ρ.mulVec x =
          ((1 - ε : ℝ) : ℂ) * (star x1 ⬝ᵥ ρ1.mulVec x1) + (ε : ℂ) * (star x2 ⬝ᵥ ρ2.mulVec x2) := by
        let eAB : Fin (dA1 + dA2) × Fin (dB1 + dB2) ≃ (Fin dA1 ⊕ Fin dA2) × (Fin dB1 ⊕ Fin dB2) :=
          Equiv.prodCongr eA eB
        simp only [dotProduct, Matrix.mulVec, ρ, Pi.star_apply]
        have hpart : ∀ (f : (Fin dA1 ⊕ Fin dA2) → (Fin dB1 ⊕ Fin dB2) → ℂ),
            (∑ a : Fin dA1 ⊕ Fin dA2, ∑ b : Fin dB1 ⊕ Fin dB2, f a b) =
            (∑ a1, ∑ b1, f (Sum.inl a1) (Sum.inl b1)) +
            (∑ a1, ∑ b2, f (Sum.inl a1) (Sum.inr b2)) +
            (∑ a2, ∑ b1, f (Sum.inr a2) (Sum.inl b1)) +
            (∑ a2, ∑ b2, f (Sum.inr a2) (Sum.inr b2)) := by
          intro f; rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring
        let term : (Fin dA1 ⊕ Fin dA2) → (Fin dB1 ⊕ Fin dB2) → ℂ := fun a b =>
          star (x (eAB.symm (a, b))) *
            ∑ ij2 : Fin (dA1 + dA2) × Fin (dB1 + dB2),
              (match eA (eAB.symm (a, b)).1, eB (eAB.symm (a, b)).2, eA ij2.1, eB ij2.2 with
              | Sum.inl x1, Sum.inl y1, Sum.inl x2, Sum.inl y2 => ((1 - ε : ℝ) : ℂ) * ρ1 (x1, y1) (x2, y2)
              | Sum.inr x1, Sum.inr y1, Sum.inr x2, Sum.inr y2 => (ε : ℂ) * ρ2 (x1, y1) (x2, y2)
              | _, _, _, _ => 0) * x ij2
        have hstep0 : (∑ ij1 : Fin (dA1 + dA2) × Fin (dB1 + dB2),
            star (x ij1) * ∑ ij2 : Fin (dA1 + dA2) × Fin (dB1 + dB2),
              (match eA ij1.1, eB ij1.2, eA ij2.1, eB ij2.2 with
              | Sum.inl x1, Sum.inl y1, Sum.inl x2, Sum.inl y2 => ((1 - ε : ℝ) : ℂ) * ρ1 (x1, y1) (x2, y2)
              | Sum.inr x1, Sum.inr y1, Sum.inr x2, Sum.inr y2 => (ε : ℂ) * ρ2 (x1, y1) (x2, y2)
              | _, _, _, _ => 0) * x ij2) =
            ∑ a : Fin dA1 ⊕ Fin dA2, ∑ b : Fin dB1 ⊕ Fin dB2, term a b := by
          rw [← eAB.symm.sum_comp, Fintype.sum_prod_type]
        rw [hstep0, hpart term]
        have hz1 : ∑ a1 : Fin dA1, ∑ b2 : Fin dB2, term (Sum.inl a1) (Sum.inr b2) = 0 := by
          simp [term, eAB]
        have hz2 : ∑ a2 : Fin dA2, ∑ b1 : Fin dB1, term (Sum.inr a2) (Sum.inl b1) = 0 := by
          simp [term, eAB]
        rw [hz1, hz2, add_zero, add_zero]
        congr 1
        · rw [Finset.mul_sum, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro a1 _
          apply Finset.sum_congr rfl; intro b1 _
          dsimp only [term]
          rw [← eAB.symm.sum_comp, Fintype.sum_prod_type, hpart]
          simp only [eAB, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.apply_symm_apply, x1,
            Pi.star_apply, Prod.map_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a2 _
          apply Finset.sum_congr rfl; intro b2 _; ring
        · rw [Finset.mul_sum, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro a1 _
          apply Finset.sum_congr rfl; intro b1 _
          dsimp only [term]
          rw [← eAB.symm.sum_comp, Fintype.sum_prod_type, hpart]
          simp only [eAB, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.apply_symm_apply, x2,
            Pi.star_apply, Prod.map_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
          rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a2 _
          apply Finset.sum_congr rfl; intro b2 _; ring
      rw [heq]
      have h1nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ1).2 x1
      have h2nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ2).2 x2
      rw [Complex.le_def] at h1nn h2nn ⊢
      constructor
      · simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at h1nn h2nn ⊢
        nlinarith [h1nn.1, h2nn.1]
      · simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at h1nn h2nn ⊢
        rw [← h1nn.2, ← h2nn.2]; ring
  · -- trace ρ = 1
    let eAB := Equiv.prodCongr eA eB
    simp only [Matrix.trace, Matrix.diag, ρ]
    rw [← eAB.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [eAB, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.apply_symm_apply, Finset.sum_const_zero, add_zero, zero_add, ← Finset.mul_sum]
    have ht1 : ∑ a : Fin dA1, ∑ b : Fin dB1, ρ1 (a, b) (a, b) = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using htr1
    have ht2 : ∑ a : Fin dA2, ∑ b : Fin dB2, ρ2 (a, b) (a, b) = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using htr2
    rw [ht1, ht2]; push_cast; ring
  · intro x a; exact hblk_psd eA (M1 x a) (M2 x a) (hM1 x a) (hM2 x a)
  · intro x; ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    cases hi : eA i with
    | inl a1 => cases hj : eA j with
      | inl a2 =>
        have hh := congr_fun₂ (hMs1 x) a1 a2
        rw [Matrix.sum_apply, Matrix.one_apply] at hh
        have hij : i = j ↔ a1 = a2 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact eA.injective (hi.trans hj.symm)
        simpa [M, hi, hj, hij] using hh
      | inr a2 =>
        have : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
        simp [M, hi, hj, this]
    | inr a1 => cases hj : eA j with
      | inl a2 =>
        have : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
        simp [M, hi, hj, this]
      | inr a2 =>
        have hh := congr_fun₂ (hMs2 x) a1 a2
        rw [Matrix.sum_apply, Matrix.one_apply] at hh
        have hij : i = j ↔ a1 = a2 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; exact eA.injective (hi.trans hj.symm)
        simpa [M, hi, hj, hij] using hh
  · intro y b; exact hblk_psd eB (N1 y b) (N2 y b) (hN1 y b) (hN2 y b)
  · intro y; ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    cases hi : eB i with
    | inl b1 => cases hj : eB j with
      | inl b2 =>
        have hh := congr_fun₂ (hNs1 y) b1 b2
        rw [Matrix.sum_apply, Matrix.one_apply] at hh
        have hij : i = j ↔ b1 = b2 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact eB.injective (hi.trans hj.symm)
        simpa [N, hi, hj, hij] using hh
      | inr b2 =>
        have : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
        simp [N, hi, hj, this]
    | inr b1 => cases hj : eB j with
      | inl b2 =>
        have : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
        simp [N, hi, hj, this]
      | inr b2 =>
        have hh := congr_fun₂ (hNs2 y) b1 b2
        rw [Matrix.sum_apply, Matrix.one_apply] at hh
        have hij : i = j ↔ b1 = b2 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; exact eB.injective (hi.trans hj.symm)
        simpa [N, hi, hj, hij] using hh
  · -- Born rule trace
    intro x y a b
    let eAB := Equiv.prodCongr eA eB
    have htr : Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)) =
        ((1 - ε : ℝ) : ℂ) * Matrix.trace (ρ1 * Matrix.kroneckerMap (· * ·) (M1 x a) (N1 y b)) +
        (ε : ℂ) * Matrix.trace (ρ2 * Matrix.kroneckerMap (· * ·) (M2 x a) (N2 y b)) := by
      simp only [Matrix.trace, Matrix.diag]
      rw [← eAB.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have hz12 : ∑ a1 : Fin dA1, ∑ b2 : Fin dB2,
          (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b))
            (eAB.symm (Sum.inl a1, Sum.inr b2)) (eAB.symm (Sum.inl a1, Sum.inr b2)) = 0 :=
        Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b2 _ => by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun ij2 _ => by
            simp only [ρ, eAB, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
              Equiv.apply_symm_apply]
            cases eA ij2.1 <;> cases eB ij2.2 <;> simp
      have hz21 : ∑ a2 : Fin dA2, ∑ b1 : Fin dB1,
          (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b))
            (eAB.symm (Sum.inr a2, Sum.inl b1)) (eAB.symm (Sum.inr a2, Sum.inl b1)) = 0 :=
        Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b1 _ => by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun ij2 _ => by
            simp only [ρ, eAB, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
              Equiv.apply_symm_apply]
            cases eA ij2.1 <;> cases eB ij2.2 <;> simp
      rw [hz12, hz21, add_zero, zero_add]
      congr 1
      · rw [Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro b1 _
        rw [Matrix.mul_apply, Matrix.mul_apply, ← eAB.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        simp only [Matrix.kroneckerMap_apply, ρ, M, N, eAB, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a2 _
        apply Finset.sum_congr rfl; intro b2 _
        refine (congrArg ((((1 - ε : ℝ) : ℂ) * ρ1 (a1, b1) (a2, b2)) * ·) ?_).trans (mul_assoc _ _ _)
        exact (Matrix.kroneckerMap_apply _ _ _ _ _).trans (by simp)
      · rw [Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro b1 _
        rw [Matrix.mul_apply, Matrix.mul_apply, ← eAB.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        simp only [Matrix.kroneckerMap_apply, ρ, M, N, eAB, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a2 _
        apply Finset.sum_congr rfl; intro b2 _
        refine (congrArg (((ε : ℂ) * ρ2 (a1, b1) (a2, b2)) * ·) ?_).trans (mul_assoc _ _ _)
        exact (Matrix.kroneckerMap_apply _ _ _ _ _).trans (by simp)
    rw [htr, ← hP1 x y a b, ← hP2 x y a b]
    push_cast; ring

/-- Master theorem: given an integer facet `(ℓ, c)` with tight-face uniqueness and a quantum
binary behavior `q` with `bellScoreWith q < 0`, there exists a quantum behavior nonlocal on all
of `Y` yet local on `univ.erase y₀` for every `y₀ : Y`! -/
lemma sharp_from_facet {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hB : 1 < B) {Y : Type*} [Fintype Y] [DecidableEq Y] (yRef : Y)
    (ℓ : Y → IntAffine X A) (c : IntAffine X A)
    (hc_min : ∀ f : Fin X → Fin A, c.eval f + ∑ y : Y, min ((ℓ y).eval f) 0 = 0)
    (huniq : ∀ (y₀ : Y) (uA : AffineFn X A) (u : Y → AffineFn X A),
      (∀ f, (u y₀).eval f = 0) →
      (∀ y f, (ℓ y).eval f = 0 → (u y).eval f = 0) →
      (∀ f, uA.eval f + ∑ y : Y, (if (ℓ y).eval f < 0 then (u y).eval f else 0) = 0) →
      (∀ f, uA.eval f = 0) ∧ (∀ y f, (u y).eval f = 0))
    (q : Fin X → Y → Fin A → Fin B → ℝ)
    (hq_q : ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (q x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)))
    (hq_bin : ∀ x y a b, 2 ≤ b.val → q x y a b = 0)
    (hq_nsA : ∀ x y₁ y₂ a, ∑ b, q x y₁ a b = ∑ b, q x y₂ a b)
    (hq_nsB : ∀ x₁ x₂ y b, ∑ a, q x₁ y a b = ∑ a, q x₂ y a b)
    (hq_tot : ∀ x y, ∑ a, ∑ b, q x y a b = 1)
    (hq_viol : bellScoreWith hB yRef ℓ c q < 0) :
    ∃ p : Fin X → Y → Fin A → Fin B → ℝ,
      (∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
        (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
        (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
        ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
        (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
        (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
        ∀ x y a b, (p x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b))) ∧
      (¬ ∃ w : (Fin X → Fin A) → (Y → Fin B) → ℝ,
        (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g = 1) ∧
        ∀ x y a b, p x y a b = ∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0) ∧
      ∀ y₀ : Y, ∃ w : (Fin X → Fin A) → (↥(Finset.univ.erase y₀) → Fin B) → ℝ,
        (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g = 1) ∧
        ∀ x (y : ↥(Finset.univ.erase y₀)) a b,
          p x y.1 a b = ∑ f, ∑ g, if f x = a ∧ g y = b then w f g else 0 := by
  classical
  -- Set of ALL tight pairs (f, g : Y → Fin 2)
  let T : Finset ((Fin X → Fin A) × (Y → Fin 2)) :=
    Finset.univ.filter fun fg => IsTight ℓ fg.1 fg.2
  have hT_pos : 0 < T.card := by
    apply Finset.card_pos.mpr
    exact ⟨(fun _ => 0, baseStrat ℓ (fun _ => 0)), by simp [T, baseStrat_isTight]⟩
  have hT_pos_r : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_pos
  -- Uniform weight w₀ over T (embedded in Fin B)
  let projB : (Y → Fin 2) → (Y → Fin B) := fun g y => ⟨(g y).val, by omega⟩
  let w₀ : (Fin X → Fin A) → (Y → Fin B) → ℝ := fun f g =>
    ∑ fg ∈ T, if fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0
  have hw₀_nn : ∀ f g, 0 ≤ w₀ f g := fun f g =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hw₀_sum : ∑ f, ∑ g, w₀ f g = 1 := by
    simp only [w₀]
    calc ∑ f, ∑ g, ∑ fg ∈ T, (if fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0)
        = ∑ f, ∑ fg ∈ T, ∑ g, (if fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0) := by
          apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
      _ = ∑ fg ∈ T, ∑ f, ∑ g, (if fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0) :=
          Finset.sum_comm
      _ = ∑ _fg ∈ T, (1 / (T.card : ℝ)) := by
          apply Finset.sum_congr rfl; intro fg _
          rw [Finset.sum_eq_single fg.1]
          · rw [Finset.sum_eq_single (projB fg.2)]
            · simp
            · intro g _ hg; simp [Ne.symm hg]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro f _ hf; simp [Ne.symm hf]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := by simp [ne_of_gt hT_pos_r]
  let p₀ : Fin X → Y → Fin A → Fin B → ℝ := fun x y a b =>
    ∑ f, ∑ g, if f x = a ∧ g y = b then w₀ f g else 0
  have hp₀_score : bellScoreWith hB yRef ℓ c p₀ = 0 := by
    -- Express p₀ as uniform average over T of detBehav fg.1 fg.2
    have hscore_avg : bellScoreWith hB yRef ℓ c p₀ =
        (1 / (T.card : ℝ)) * ∑ fg ∈ T, bellScoreWith hB yRef ℓ c (detBehav fg.1 fg.2) := by
      have hp₀_eq : ∀ x y a b, p₀ x y a b =
          (1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 x y a b := by
        intro x y a b
        simp only [p₀, w₀, detBehav, Finset.mul_sum]
        calc ∑ f, ∑ g, (if f x = a ∧ g y = b then
                ∑ fg ∈ T, (if fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0) else 0)
            = ∑ f, ∑ g, ∑ fg ∈ T,
                (if f x = a ∧ g y = b ∧ fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0) := by
              apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
              by_cases h : f x = a ∧ g y = b
              · simp only [h, true_and, ↓reduceIte]
              · simp only [h, ↓reduceIte, false_and, Finset.sum_const_zero]
                rw [Finset.sum_eq_zero]; intro fg _; exact if_neg (fun hf => h ⟨hf.1, hf.2.1⟩)
          _ = ∑ fg ∈ T, ∑ f, ∑ g,
                (if f x = a ∧ g y = b ∧ fg.1 = f ∧ projB fg.2 = g then (1 / (T.card : ℝ)) else 0) := by
              rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          _ = ∑ fg ∈ T, (1 / (T.card : ℝ)) * (if fg.1 x = a ∧ (fg.2 y).val = b.val then 1 else 0) := by
              apply Finset.sum_congr rfl; intro fg _
              rw [Finset.sum_eq_single fg.1]
              · rw [Finset.sum_eq_single (projB fg.2)]
                · have : projB fg.2 y = b ↔ (fg.2 y).val = b.val := by
                    simp [projB, Fin.ext_iff]
                  by_cases h1 : fg.1 x = a <;> by_cases h2 : (fg.2 y).val = b.val <;>
                    simp [h1, h2, this]
                · intro g _ hg; simp [Ne.symm hg]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro f _ hf; simp [Ne.symm hf]
              · intro h; exact absurd (Finset.mem_univ _) h
      unfold bellScoreWith
      simp_rw [hp₀_eq]
      have hc0 : (c.c₀ : ℝ) = (1 / (T.card : ℝ)) * ∑ _fg ∈ T, (c.c₀ : ℝ) := by
        simp [ne_of_gt hT_pos_r]
      have hA_eq : ∑ x : Fin X, ∑ a : Fin A, (c.c₁ x a : ℝ) *
            ∑ b : Fin B, (1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 x yRef a b =
          (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ x : Fin X, ∑ a : Fin A,
            (c.c₁ x a : ℝ) * ∑ b : Fin B, detBehav fg.1 fg.2 x yRef a b := by
        have hstep : ∀ x a, ∑ b : Fin B, (1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 x yRef a b =
            (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ b : Fin B, detBehav fg.1 fg.2 x yRef a b := by
          intro x a; rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hstep, mul_left_comm _ (1 / (T.card : ℝ)), ← Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      have hB_eq : ∑ y : Y, ((ℓ y).c₀ : ℝ) *
            ∑ a : Fin A, (1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 0 y a ⟨1, hB⟩ =
          (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ y : Y,
            ((ℓ y).c₀ : ℝ) * ∑ a : Fin A, detBehav fg.1 fg.2 0 y a ⟨1, hB⟩ := by
        have hstep : ∀ y, ∑ a : Fin A, (1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 0 y a ⟨1, hB⟩ =
            (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ a : Fin A, detBehav fg.1 fg.2 0 y a ⟨1, hB⟩ := by
          intro y; rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hstep, mul_left_comm _ (1 / (T.card : ℝ)), ← Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hJ_eq : ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
            ((1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 x y a ⟨1, hB⟩) =
          (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A,
            ((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩ := by
        calc ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ((ℓ y).c₁ x a : ℝ) *
                ((1 / (T.card : ℝ)) * ∑ fg ∈ T, detBehav fg.1 fg.2 x y a ⟨1, hB⟩)
            = ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ∑ fg ∈ T,
                (1 / (T.card : ℝ)) * (((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩) := by
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro a _
              rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
          _ = ∑ fg ∈ T, ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A,
                (1 / (T.card : ℝ)) * (((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩) := by
              calc ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A, ∑ fg ∈ T,
                      (1 / (T.card : ℝ)) * (((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩)
                  = ∑ y : Y, ∑ fg ∈ T, ∑ x : Fin X, ∑ a : Fin A,
                      (1 / (T.card : ℝ)) * (((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩) := by
                    apply Finset.sum_congr rfl; intro y _
                    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
                _ = ∑ fg ∈ T, ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A,
                      (1 / (T.card : ℝ)) * (((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩) :=
                    Finset.sum_comm
          _ = (1 / (T.card : ℝ)) * ∑ fg ∈ T, ∑ y : Y, ∑ x : Fin X, ∑ a : Fin A,
                ((ℓ y).c₁ x a : ℝ) * detBehav fg.1 fg.2 x y a ⟨1, hB⟩ := by
              simp_rw [← Finset.mul_sum]
      rw [hc0, hA_eq, hB_eq, hJ_eq, ← mul_add, ← mul_add, ← mul_add]
      congr 1; simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro fg _
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hT_pos_r]
    rw [hscore_avg]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro fg hfg
    have ht : IsTight ℓ fg.1 fg.2 := (Finset.mem_filter.mp hfg).2
    rw [bellScoreWith_det]
    have hsum : (∑ y : Y, if fg.2 y = 1 then (ℓ y).eval fg.1 else 0) =
        ∑ y : Y, min ((ℓ y).eval fg.1) 0 := by
      apply Finset.sum_congr rfl; intro y _
      rcases lt_trichotomy ((ℓ y).eval fg.1) 0 with hn | hz | hp
      · rw [ht.1 y hn, if_pos rfl, min_eq_left (le_of_lt hn)]
      · rw [hz]; simp
      · rw [ht.2 y hp, if_neg (by decide), min_eq_right (le_of_lt hp)]
    have hcast : (c.eval fg.1 : ℝ) + (∑ y : Y, if fg.2 y = 1 then ((ℓ y).eval fg.1 : ℝ) else 0) =
        ((c.eval fg.1 + ∑ y : Y, min ((ℓ y).eval fg.1) 0 : ℤ) : ℝ) := by
      rw [← hsum]; push_cast; rfl
    rw [hcast, hc_min fg.1]; simp
  -- Choose signed weights m y₀ for every y₀ : Y
  choose m hm_supp hm_sum hm_match using fun (y₀ : Y) =>
    exists_signed_weights_on_S hB yRef ℓ y₀ (huniq y₀) q hq_bin hq_nsA hq_nsB hq_tot
  -- Pick ε small enough to absorb every negative entry of m y₀ using w₀ ≥ 1/T.card on T
  let M : ℝ := ∑ y₀ : Y, ∑ f : Fin X → Fin A, ∑ g : ↥(Finset.univ.erase y₀) → Fin B, |m y₀ f g|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := 1 / (1 + (T.card : ℝ) * (M + 1))
  have hdenom_pos : 0 < 1 + (T.card : ℝ) * (M + 1) := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    rw [div_lt_one hdenom_pos]
    have : 0 < (T.card : ℝ) * (M + 1) := by positivity
    linarith
  let p : Fin X → Y → Fin A → Fin B → ℝ := fun x y a b => (1 - ε) * p₀ x y a b + ε * q x y a b
  refine ⟨p, ?_, ?_, ?_⟩
  · exact isQuantum_mix (le_of_lt hε_pos) (le_of_lt hε_lt1)
      (isQuantum_of_local hB w₀ hw₀_nn hw₀_sum p₀ (fun _ _ _ _ => rfl)) hq_q
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    have hnn := bellScoreWith_nonneg_of_local hB yRef ℓ c hc_min p w hw_nn hw_sum hw_eq
    have hlin := bellScoreWith_linear hB yRef ℓ c p₀ q ε
    rw [hp₀_score, mul_zero, zero_add] at hlin
    have hneg : bellScoreWith hB yRef ℓ c p < 0 := by
      change bellScoreWith hB yRef ℓ c (fun x y a b => (1 - ε) * p₀ x y a b + ε * q x y a b) < 0
      rw [hlin]; exact mul_neg_of_pos_of_neg hε_pos hq_viol
    linarith
  · intro y₀
    let S : Finset Y := Finset.univ.erase y₀
    -- Marginalize w₀ onto S: w₀S f gS = ∑_{g : Y → Fin B, restrict g = gS} w₀ f g
    let restrict : (Y → Fin B) → (S → Fin B) := fun g y => g y.1
    let w₀S : (Fin X → Fin A) → (S → Fin B) → ℝ := fun f gS =>
      ∑ g : Y → Fin B, if restrict g = gS then w₀ f g else 0
    let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun f gS =>
      (1 - ε) * w₀S f gS + ε * m y₀ f gS
    refine ⟨w, ?_, ?_, ?_⟩
    · intro f gS
      rcases hm_supp y₀ f gS with ⟨gFull, hgF_tight, hgF_res⟩ | hm0
      · -- Show w₀S f gS ≥ 1 / T.card using the witness (f, gFull) ∈ T!
        have hw₀S_lb : 1 / (T.card : ℝ) ≤ w₀S f gS := by
          have hmemT : (f, gFull) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgF_tight⟩
          have hres : restrict (projB gFull) = gS := by
            funext y; exact Fin.ext (hgF_res y)
          calc 1 / (T.card : ℝ)
              = (if (f, gFull).1 = f ∧ projB (f, gFull).2 = projB gFull then (1 / (T.card : ℝ)) else 0) := by simp
            _ ≤ w₀ f (projB gFull) :=
                Finset.single_le_sum (f := fun fg => if fg.1 = f ∧ projB fg.2 = projB gFull then (1 / (T.card : ℝ)) else 0)
                  (fun _ _ => by split_ifs <;> positivity) hmemT
            _ ≤ w₀S f gS := by
                have hle := Finset.single_le_sum (f := fun g => if restrict g = gS then w₀ f g else 0)
                  (fun g _ => by split_ifs; exact hw₀_nn f g; exact le_refl 0)
                  (Finset.mem_univ (projB gFull))
                rwa [if_pos hres] at hle
        have hm_abs : |m y₀ f gS| ≤ M := by
          have h1 : |m y₀ f gS| ≤ ∑ g' : ↥S → Fin B, |m y₀ f g'| :=
            Finset.single_le_sum (f := fun g' : ↥S → Fin B => |m y₀ f g'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ gS)
          have h2 : (∑ g' : ↥S → Fin B, |m y₀ f g'|) ≤
              ∑ f' : Fin X → Fin A, ∑ g' : ↥S → Fin B, |m y₀ f' g'| :=
            Finset.single_le_sum (f := fun f' : Fin X → Fin A => ∑ g' : ↥S → Fin B, |m y₀ f' g'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)
          have h3 : (∑ f' : Fin X → Fin A, ∑ g' : ↥S → Fin B, |m y₀ f' g'|) ≤ M :=
            Finset.single_le_sum
              (f := fun y' : Y => ∑ f' : Fin X → Fin A, ∑ g' : ↥(Finset.univ.erase y') → Fin B, |m y' f' g'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y₀)
          exact le_trans h1 (le_trans h2 h3)
        have hm_lb : -M ≤ m y₀ f gS := by linarith [neg_abs_le (m y₀ f gS), hm_abs]
        have h1 : 0 ≤ (1 - ε) * (1 / (T.card : ℝ)) + ε * (-M) := by
          have h1me : 1 - ε = ((T.card : ℝ) * (M + 1)) / (1 + (T.card : ℝ) * (M + 1)) := by
            simp only [ε]; field_simp; ring
          rw [h1me]
          have hsimp : ((T.card : ℝ) * (M + 1)) / (1 + (T.card : ℝ) * (M + 1)) * (1 / (T.card : ℝ)) +
              1 / (1 + (T.card : ℝ) * (M + 1)) * (-M) = 1 / (1 + (T.card : ℝ) * (M + 1)) := by
            field_simp [ne_of_gt hT_pos_r]; ring
          rw [hsimp]; positivity
        have h2 : (1 - ε) * (1 / (T.card : ℝ)) ≤ (1 - ε) * w₀S f gS :=
          mul_le_mul_of_nonneg_left hw₀S_lb (by linarith)
        have h3 : ε * (-M) ≤ ε * m y₀ f gS := mul_le_mul_of_nonneg_left hm_lb (le_of_lt hε_pos)
        linarith
      · have hw₀S_nn : 0 ≤ w₀S f gS := Finset.sum_nonneg fun g _ => by
          split_ifs; exact hw₀_nn f g; exact le_refl 0
        rw [show w f gS = (1 - ε) * w₀S f gS + ε * m y₀ f gS from rfl, hm0, mul_zero, add_zero]
        exact mul_nonneg (by linarith) hw₀S_nn
    · have hw₀S_sum : ∑ f, ∑ gS, w₀S f gS = 1 := by
        rw [← hw₀_sum]
        apply Finset.sum_congr rfl; intro f _
        simp only [w₀S]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro g _
        rw [Finset.sum_eq_single (restrict g)]
        · simp
        · intro gS _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₀S_sum, hm_sum y₀]; ring
    · intro x y a b
      have hp₀S : p₀ x y.1 a b = ∑ f, ∑ gS, if f x = a ∧ gS y = b then w₀S f gS else 0 := by
        simp only [p₀, w₀S]
        apply Finset.sum_congr rfl; intro f _
        calc ∑ g : Y → Fin B, (if f x = a ∧ g y.1 = b then w₀ f g else 0)
            = ∑ g : Y → Fin B, ∑ gS : ↥S → Fin B,
                (if f x = a ∧ gS y = b ∧ restrict g = gS then w₀ f g else 0) := by
              apply Finset.sum_congr rfl; intro g _
              rw [Finset.sum_eq_single (restrict g)]
              · simp [restrict]
              · intro gS _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ gS : ↥S → Fin B, ∑ g : Y → Fin B,
                (if f x = a ∧ gS y = b ∧ restrict g = gS then w₀ f g else 0) := Finset.sum_comm
          _ = ∑ gS : ↥S → Fin B, (if f x = a ∧ gS y = b then
                ∑ g : Y → Fin B, (if restrict g = gS then w₀ f g else 0) else 0) := by
              apply Finset.sum_congr rfl; intro gS _
              by_cases h : f x = a ∧ gS y = b
              · simp only [h, true_and, ↓reduceIte]
              · simp only [h, ↓reduceIte, false_and, Finset.sum_const_zero]
                rw [Finset.sum_eq_zero]; intro g _; exact if_neg (fun hg => h ⟨hg.1, hg.2.1⟩)
      change (1 - ε) * p₀ x y.1 a b + ε * q x y.1 a b = _
      rw [hp₀S, hm_match y₀ x y a b]
      simp only [w, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro f _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro gS _
      by_cases h : f x = a ∧ gS y = b <;> simp [h]

end OMA.Physics.sharp_quantum_bell_setting_bound
/-! ## Section 2: Rational two-qubit singlet block violating CHSH by `-1/5` -/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open OMA.S_sharp_quantum_bell_setting_bound

/-- The rational 2×2 qubit effect `(I + s₀ (7/10) Z + s₁ (7/10) X) / 2`. -/
noncomputable def bobEff (s0 s1 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + s0 * (7 / 10 : ℝ)) / 2 : ℝ) : ℂ), (((s1 * (7 / 10 : ℝ)) / 2 : ℝ) : ℂ);
     (((s1 * (7 / 10 : ℝ)) / 2 : ℝ) : ℂ), (((1 - s0 * (7 / 10 : ℝ)) / 2 : ℝ) : ℂ)]

lemma bobEff_add_neg (s0 s1 : ℝ) : bobEff s0 s1 + bobEff (-s0) (-s1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bobEff, Matrix.one_apply] <;> push_cast <;> ring

lemma bobEff_psd {s0 s1 : ℝ} (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) :
    (bobEff s0 s1).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bobEff, Matrix.conjTranspose_apply]
  · intro v
    have hre : (star v ⬝ᵥ (bobEff s0 s1).mulVec v).im = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bobEff, Complex.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hval : (star v ⬝ᵥ (bobEff s0 s1).mulVec v).re =
        ((1 + s0 * (7 / 10 : ℝ)) / 2) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
        ((1 - s0 * (7 / 10 : ℝ)) / 2) * ((v 1).re ^ 2 + (v 1).im ^ 2) +
        (s1 * (7 / 10 : ℝ)) * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bobEff, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re]
      ring
    rw [Complex.le_def]
    refine ⟨?_, hre.symm⟩
    simp only [Complex.zero_re, hval]
    set a := (v 0).re; set b := (v 0).im; set c := (v 1).re; set d := (v 1).im
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
    · have : ((1 + 1 * (7 / 10 : ℝ)) / 2) * (a ^ 2 + b ^ 2) + ((1 - 1 * (7 / 10 : ℝ)) / 2) * (c ^ 2 + d ^ 2) +
          (1 * (7 / 10 : ℝ)) * (a * c + b * d) =
          (17 / 20) * (a + (7 / 17) * c) ^ 2 + (1 / 170) * c ^ 2 +
          (17 / 20) * (b + (7 / 17) * d) ^ 2 + (1 / 170) * d ^ 2 := by ring
      rw [this]; positivity
    · have : ((1 + 1 * (7 / 10 : ℝ)) / 2) * (a ^ 2 + b ^ 2) + ((1 - 1 * (7 / 10 : ℝ)) / 2) * (c ^ 2 + d ^ 2) +
          ((-1) * (7 / 10 : ℝ)) * (a * c + b * d) =
          (17 / 20) * (a - (7 / 17) * c) ^ 2 + (1 / 170) * c ^ 2 +
          (17 / 20) * (b - (7 / 17) * d) ^ 2 + (1 / 170) * d ^ 2 := by ring
      rw [this]; positivity
    · have : ((1 + (-1) * (7 / 10 : ℝ)) / 2) * (a ^ 2 + b ^ 2) + ((1 - (-1) * (7 / 10 : ℝ)) / 2) * (c ^ 2 + d ^ 2) +
          (1 * (7 / 10 : ℝ)) * (a * c + b * d) =
          (17 / 20) * (c + (7 / 17) * a) ^ 2 + (1 / 170) * a ^ 2 +
          (17 / 20) * (d + (7 / 17) * b) ^ 2 + (1 / 170) * b ^ 2 := by ring
      rw [this]; positivity
    · have : ((1 + (-1) * (7 / 10 : ℝ)) / 2) * (a ^ 2 + b ^ 2) + ((1 - (-1) * (7 / 10 : ℝ)) / 2) * (c ^ 2 + d ^ 2) +
          ((-1) * (7 / 10 : ℝ)) * (a * c + b * d) =
          (17 / 20) * (c - (7 / 17) * a) ^ 2 + (1 / 170) * a ^ 2 +
          (17 / 20) * (d - (7 / 17) * b) ^ 2 + (1 / 170) * b ^ 2 := by ring
      rw [this]; positivity

/-- Bell state `ρ = |Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellRho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun ab1 ab2 => if ab1.1 = ab1.2 ∧ ab2.1 = ab2.2 then (1 / 2 : ℂ) else 0

lemma bellRho_psd : bellRho.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [bellRho, Matrix.conjTranspose_apply]
    split_ifs <;> simp_all [and_comm]
  · intro v
    have hq : star v ⬝ᵥ bellRho.mulVec v =
        (1 / 2 : ℂ) * (star (v (0, 0) + v (1, 1)) * (v (0, 0) + v (1, 1))) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, bellRho]
      ring
    rw [hq, Complex.le_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (v (0, 0) + v (1, 1)).re, sq_nonneg (v (0, 0) + v (1, 1)).im]
    · simp only [Complex.zero_im, Complex.mul_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, add_zero,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring

lemma bellRho_trace : Matrix.trace bellRho = 1 := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, bellRho]

lemma bellRho_born (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (bellRho * Matrix.kroneckerMap (· * ·) M N) =
      (1 / 2 : ℂ) * (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, bellRho, Matrix.kroneckerMap_apply]
  ring

/-- Alice's active measurement effects: `Z` on `x = 0`, `X` on `x = 1`, trivial `|0⟩` on `x ≥ 2`. -/
noncomputable def aliceM {X A : ℕ} (x : Fin X) (a : Fin A) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x.val = 0 then
    if a.val = 0 then !![1, 0; 0, 0]
    else if a.val = 1 then !![0, 0; 0, 1]
    else 0
  else if x.val = 1 then
    if a.val = 0 then !![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ); ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    else if a.val = 1 then !![((1 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ); ((-1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    else 0
  else if a.val = 0 then 1 else 0

lemma aliceM_psd {X A : ℕ} (x : Fin X) (a : Fin A) : (aliceM x a).PosSemidef := by
  have h10 : (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], fun v => ?_⟩
    have hq : star v ⬝ᵥ (!![(1 : ℂ), 0; 0, 0]).mulVec v = star (v 0) * v 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hq, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im], by ring⟩
  have h01 : (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], fun v => ?_⟩
    have hq : star v ⬝ᵥ (!![(0 : ℂ), 0; 0, 1]).mulVec v = star (v 1) * v 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hq, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im], by ring⟩
  have hp : (!![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ); ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], fun v => ?_⟩
    have hq : star v ⬝ᵥ (!![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ);
        ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]).mulVec v =
        (1 / 2 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div,
      zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 0 + v 1).re, sq_nonneg (v 0 + v 1).im], by ring⟩
  have hm : (!![((1 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ); ((-1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], fun v => ?_⟩
    have hq : star v ⬝ᵥ (!![((1 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ);
        ((-1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]).mulVec v =
        (1 / 2 : ℂ) * (star (v 0 - v 1) * (v 0 - v 1)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div,
      zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 0 - v 1).re, sq_nonneg (v 0 - v 1).im], by ring⟩
  have h1_psd : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v => ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im],
      by ring⟩
  unfold aliceM
  split_ifs
  · exact h10
  · exact h01
  · exact Matrix.PosSemidef.zero
  · exact hp
  · exact hm
  · exact Matrix.PosSemidef.zero
  · exact h1_psd
  · exact Matrix.PosSemidef.zero

lemma aliceM_sum {X A : ℕ} (hA : 2 ≤ A) (x : Fin X) : ∑ a : Fin A, aliceM x a = 1 := by
  let a0 : Fin A := ⟨0, by omega⟩
  let a1 : Fin A := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := fun h => by have := congr_arg Fin.val h; simp [a0, a1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ a1⟩)]
  have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1, aliceM x a = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
    have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
    simp [aliceM, h0, h1]
  rw [hz, add_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [aliceM, a0, a1, Matrix.one_apply] <;> split_ifs <;> norm_num

/-- Our explicit rational Bell behavior `q` parameterized by `sStar ∈ {1, -1}` (`-1` for `X = 2`,
`+1` for `X ≥ 3`), active settings `yS ≠ yC`, and deterministic output map `detB` for other `y`. -/
noncomputable def ratBellQ {X A B : ℕ} {Y : Type*} [DecidableEq Y]
    (sStar : ℝ) (yS yC : Y) (detB : Y → Bool) : Fin X → Y → Fin A → Fin B → ℝ :=
  fun x y a b =>
    if 2 ≤ b.val then 0
    else if y = yS then
      if x.val = 0 then
        if a.val = 0 then (if b.val = 1 then (1 + sStar * (7 / 10)) / 4 else (1 - sStar * (7 / 10)) / 4)
        else if a.val = 1 then (if b.val = 1 then (1 - sStar * (7 / 10)) / 4 else (1 + sStar * (7 / 10)) / 4)
        else 0
      else if x.val = 1 then
        if a.val = 0 then (if b.val = 1 then (1 + sStar * (7 / 10)) / 4 else (1 - sStar * (7 / 10)) / 4)
        else if a.val = 1 then (if b.val = 1 then (1 - sStar * (7 / 10)) / 4 else (1 + sStar * (7 / 10)) / 4)
        else 0
      else if a.val = 0 then 1 / 2 else 0
    else if y = yC then
      if x.val = 0 then
        if a.val = 0 then (if b.val = 1 then 17 / 40 else 3 / 40)
        else if a.val = 1 then (if b.val = 1 then 3 / 40 else 17 / 40)
        else 0
      else if x.val = 1 then
        if a.val = 0 then (if b.val = 1 then 3 / 40 else 17 / 40)
        else if a.val = 1 then (if b.val = 1 then 17 / 40 else 3 / 40)
        else 0
      else if a.val = 0 then 1 / 2 else 0
    else
      if (b.val = 1) = detB y then
        if x.val < 2 then if a.val < 2 then 1 / 2 else 0
        else if a.val = 0 then 1 else 0
      else 0

lemma ratBellQ_quantum {X A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    {sStar : ℝ} (hsStar : sStar = 1 ∨ sStar = -1)
    {yS yC : Y} (hySC : yS ≠ yC) (detB : Y → Bool) :
    ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ y b, (N y b).PosSemidef) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (ratBellQ sStar yS yC detB x y a b : ℂ) =
        Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b)) := by
  let N : Y → Fin B → Matrix (Fin 2) (Fin 2) ℂ := fun y b =>
    if 2 ≤ b.val then 0
    else if y = yS then
      if b.val = 1 then bobEff sStar sStar else bobEff (-sStar) (-sStar)
    else if y = yC then
      if b.val = 1 then bobEff 1 (-1) else bobEff (-1) 1
    else
      if (b.val = 1) = detB y then 1 else 0
  have h1_psd : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v => ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im],
      by ring⟩
  refine ⟨2, 2, by decide, by decide, bellRho, aliceM, N, bellRho_psd, bellRho_trace,
    aliceM_psd, aliceM_sum hA, ?_, ?_, ?_⟩
  · intro y b; simp only [N]
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact bobEff_psd hsStar hsStar
    · exact bobEff_psd (by rcases hsStar with rfl | rfl <;> simp) (by rcases hsStar with rfl | rfl <;> simp)
    · exact bobEff_psd (Or.inl rfl) (Or.inr rfl)
    · exact bobEff_psd (Or.inr rfl) (Or.inl rfl)
    · exact h1_psd
    · exact Matrix.PosSemidef.zero
  · intro y
    let b0 : Fin B := ⟨0, by omega⟩; let b1 : Fin B := ⟨1, by omega⟩
    have h01 : b0 ≠ b1 := fun h => by have := congr_arg Fin.val h; simp [b0, b1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ b1⟩)]
    have hz : ∑ b ∈ (Finset.univ.erase b0).erase b1, N y b = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      have hne1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hne0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
      have h2 : 2 ≤ b.val := by omega
      simp [N, h2]
    rw [hz, add_zero]
    by_cases h1 : y = yS
    · simp only [N, b0, b1, h1, ↓reduceIte, show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 1) by decide,
        show (0 : ℕ) ≠ 1 by decide]
      rw [add_comm]; exact bobEff_add_neg sStar sStar
    · by_cases h2 : y = yC
      · simp only [N, b0, b1, h1, h2, hySC.symm, ↓reduceIte, show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 1) by decide,
          show (0 : ℕ) ≠ 1 by decide]
        rw [add_comm]; simpa only [neg_neg] using bobEff_add_neg 1 (-1)
      · cases hd : detB y <;>
          simp [N, b0, b1, h1, h2, hd]
  · intro x y a b
    rw [bellRho_born]
    simp only [N, ratBellQ]
    by_cases hb2 : 2 ≤ b.val
    · simp [hb2]
    · simp only [hb2, ↓reduceIte]
      have hb01 : b.val = 0 ∨ b.val = 1 := by omega
      by_cases hy1 : y = yS
      · simp only [hy1, ↓reduceIte]
        rcases hb01 with hb | hb <;>
          by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
          by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
          simp [aliceM, bobEff, hb, hx0, hx1, ha0, ha1,
            show ¬(x.val < 2) ↔ x.val ≠ 0 ∧ x.val ≠ 1 by omega,
            show ¬(a.val < 2) ↔ a.val ≠ 0 ∧ a.val ≠ 1 by omega] <;> ring
      · by_cases hy2 : y = yC
        · simp only [hy1, hy2, hySC.symm, ↓reduceIte]
          rcases hb01 with hb | hb <;>
            by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
            by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
            simp [aliceM, bobEff, hb, hx0, hx1, ha0, ha1,
              show ¬(x.val < 2) ↔ x.val ≠ 0 ∧ x.val ≠ 1 by omega,
              show ¬(a.val < 2) ↔ a.val ≠ 0 ∧ a.val ≠ 1 by omega] <;> norm_num
        · simp only [hy1, hy2, ↓reduceIte]
          cases hd : detB y <;> rcases hb01 with hb | hb <;>
            by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
            by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
            simp [aliceM, hb, hd, hx0, hx1, ha0, ha1, Matrix.one_apply, show ¬(x.val < 2) ↔ x.val ≠ 0 ∧ x.val ≠ 1 by omega, show ¬(a.val < 2) ↔ a.val ≠ 0 ∧ a.val ≠ 1 by omega] <;> norm_num <;> try ring <;> try omega

lemma ratBellQ_ns {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hX : 2 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (sStar : ℝ) (yS yC : Y) (hySC : yS ≠ yC) (detB : Y → Bool) :
    let q := ratBellQ (X := X) (A := A) (B := B) sStar yS yC detB
    (∀ x y a b, 2 ≤ b.val → q x y a b = 0) ∧
    (∀ x y₁ y₂ a, ∑ b, q x y₁ a b = ∑ b, q x y₂ a b) ∧
    (∀ x₁ x₂ y b, ∑ a, q x₁ y a b = ∑ a, q x₂ y a b) ∧
    (∀ x y, ∑ a, ∑ b, q x y a b = 1) := by
  intro q
  let b0 : Fin B := ⟨0, by omega⟩; let b1 : Fin B := ⟨1, by omega⟩
  let a0 : Fin A := ⟨0, by omega⟩; let a1 : Fin A := ⟨1, by omega⟩
  have h01b : b0 ≠ b1 := fun h => by have := congr_arg Fin.val h; simp [b0, b1] at this
  have h01a : a0 ≠ a1 := fun h => by have := congr_arg Fin.val h; simp [a0, a1] at this
  have hbin : ∀ x y a b, 2 ≤ b.val → q x y a b = 0 := fun x y a b hb => by simp [q, ratBellQ, hb]
  have hsumB : ∀ x y a, ∑ b : Fin B, q x y a b = q x y a b0 + q x y a b1 := by
    intro x y a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01b.symm, Finset.mem_univ b1⟩)]
    have hz : ∑ b ∈ (Finset.univ.erase b0).erase b1, q x y a b = 0 :=
      Finset.sum_eq_zero fun b hb => hbin x y a b (by
        have h1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have h0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
        omega)
    rw [hz, add_zero]
  have hmargA : ∀ x y a, ∑ b : Fin B, q x y a b =
      if x.val < 2 then if a.val < 2 then (1 / 2 : ℝ) else 0
      else if a.val = 0 then 1 else 0 := by
    intro x y a; rw [hsumB]
    by_cases hy1 : y = yS
    · by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
        by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
        simp [q, ratBellQ, hy1, b0, b1, hx0, hx1, ha0, ha1,
          show ¬(x.val < 2) ↔ x.val ≠ 0 ∧ x.val ≠ 1 by omega,
          show ¬(a.val < 2) ↔ a.val ≠ 0 ∧ a.val ≠ 1 by omega] <;>
        (try simp [show x.val < 2 by omega, show a.val < 2 by omega]) <;>
        (try simp [show ¬(x.val < 2) by omega]) <;>
        (try simp [show ¬(x.val ≤ 1) by omega]) <;>
        (try simp [show ¬(a.val < 2) by omega]) <;> (try ring) <;> (try omega)
    · by_cases hy2 : y = yC
      · by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
          by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
          simp [q, ratBellQ, hy1, hy2, hySC.symm, b0, b1, hx0, hx1, ha0, ha1,
            show ¬(x.val < 2) ↔ x.val ≠ 0 ∧ x.val ≠ 1 by omega,
            show ¬(a.val < 2) ↔ a.val ≠ 0 ∧ a.val ≠ 1 by omega] <;>
          (try simp [show x.val < 2 by omega, show a.val < 2 by omega]) <;>
          (try simp [show ¬(x.val < 2) by omega]) <;>
          (try simp [show ¬(a.val < 2) by omega]) <;> (try norm_num) <;> (try omega)
      · cases hd : detB y <;> simp [q, ratBellQ, hy1, hy2, hd, b0, b1]
  have hsumA : ∀ x y b, ∑ a : Fin A, q x y a b = q x y a0 b + q x y a1 b := by
    intro x y b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
    have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1, q x y a b = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
        have h2 : ¬(a.val < 2) := by omega
        simp [q, ratBellQ, h0, h1, h2]
    rw [hz, add_zero]
  have hmargB : ∀ x y b, ∑ a : Fin A, q x y a b =
      if 2 ≤ b.val then 0
      else if y = yS ∨ y = yC then (1 / 2 : ℝ)
      else if (b.val = 1) = detB y then 1 else 0 := by
    intro x y b; rw [hsumA]
    by_cases hb2 : 2 ≤ b.val
    · simp [q, ratBellQ, hb2]
    · have hb01 : b.val = 0 ∨ b.val = 1 := by omega
      by_cases hy1 : y = yS
      · rcases hb01 with hb | hb <;>
          by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
          simp [q, ratBellQ, hb2, hb, hy1, a0, a1, hx0, hx1, hySC] <;>
          (try simp [show ¬(x.val ≤ 1) by omega]) <;>
          (try simp [show ¬(x.val < 2) by omega]) <;> norm_num <;> try ring
      · by_cases hy2 : y = yC
        · rcases hb01 with hb | hb <;>
            by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
            simp [q, ratBellQ, hb2, hb, hy1, hy2, hySC.symm, a0, a1, hx0, hx1] <;>
            (try simp [show ¬(x.val ≤ 1) by omega]) <;>
            (try simp [show ¬(x.val < 2) by omega]) <;> norm_num <;> try ring
        · cases hd : detB y <;> rcases hb01 with hb | hb <;>
            by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;>
            simp [q, ratBellQ, hb2, hb, hy1, hy2, hd, a0, a1, hx0, hx1] <;>
            (try simp [show ¬(x.val ≤ 1) by omega]) <;>
            (try simp [show ¬(x.val < 2) by omega]) <;> norm_num <;> try ring <;> try omega
  refine ⟨hbin, fun x y₁ y₂ a => by rw [hmargA, hmargA], fun x₁ x₂ y b => by rw [hmargB, hmargB], ?_⟩
  intro x y; simp_rw [hmargA]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
  have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1,
      (if x.val < 2 then if a.val < 2 then (1 / 2 : ℝ) else 0 else if a.val = 0 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => by
      have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
      simp [show ¬(a.val < 2) by omega, h0]
  rw [hz, add_zero]; by_cases hx : x.val < 2 <;> simp [a0, a1, hx] <;> norm_num

/-! ## Section 3: The `X = 2` Grid Facet (all `A, B ≥ 2`) -/

abbrev GridY (A : ℕ) := Unit ⊕ (Fin (A - 1) × Fin (A - 1))

lemma gridY_card (A : ℕ) (hA : 2 ≤ A) : Fintype.card (GridY A) = bellK 2 A := by
  simp only [GridY, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, bellK]
  have hsq : A ^ 2 = (A - 1) * (A - 1) + 2 * (A - 1) + 1 := by
    zify [show 1 ≤ A by omega]; ring
  omega

def gridEll (A : ℕ) [NeZero A] (hA : 2 ≤ A) : GridY A → IntAffine 2 A
  | Sum.inl () =>
      ⟨1, fun _ a => if a ≠ 0 then -1 else 0, fun _ => by simp⟩
  | Sum.inr (i, j) =>
      let ii : Fin A := ⟨i.val + 1, by omega⟩
      let jj : Fin A := ⟨j.val + 1, by omega⟩
      ⟨0, fun x a => if x = 0 then (if a = ii then 1 else 0) else (if a = jj then -1 else 0),
       fun x => by fin_cases x <;> simp [ii, jj, Fin.ext_iff]⟩

def gridC (A : ℕ) [NeZero A] : IntAffine 2 A :=
  ⟨0, fun x a => if x = 1 ∧ a ≠ 0 then (A - 1 : ℤ) else 0, fun _ => by simp⟩

lemma grid_hc_min (A : ℕ) [NeZero A] (hA : 2 ≤ A) (f : Fin 2 → Fin A) :
    (gridC A).eval f + ∑ y : GridY A, min ((gridEll A hA y).eval f) 0 = 0 := by
  rw [Fintype.sum_sum_type]
  have hstar : ∑ u : Unit, min ((gridEll A hA (Sum.inl u)).eval f) 0 =
      min (1 - (if f 0 ≠ 0 then (1 : ℤ) else 0) - (if f 1 ≠ 0 then 1 else 0)) 0 := by
    simp only [Fintype.sum_unique, gridEll, IntAffine.eval, Fin.sum_univ_two]
    congr 1; by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;> simp [h0, h1]
  have hpair : ∑ ij : Fin (A - 1) × Fin (A - 1),
      min ((gridEll A hA (Sum.inr ij)).eval f) 0 =
      - ∑ i : Fin (A - 1), ∑ j : Fin (A - 1),
          if (f 0).val ≠ i.val + 1 ∧ (f 1).val = j.val + 1 then (1 : ℤ) else 0 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [gridEll, IntAffine.eval, Fin.sum_univ_two, zero_add, Fin.ext_iff]
    by_cases h0 : (f 0).val = i.val + 1 <;> by_cases h1 : (f 1).val = j.val + 1 <;> simp [h0, h1]
  have hc : (gridC A).eval f = if f 1 ≠ 0 then (A - 1 : ℤ) else 0 := by
    simp [gridC, IntAffine.eval, Fin.sum_univ_two]
  rw [hstar, hpair, hc]
  by_cases h1 : f 1 = 0
  · have hz : ∑ i : Fin (A - 1), ∑ j : Fin (A - 1),
        (if (f 0).val ≠ i.val + 1 ∧ (f 1).val = j.val + 1 then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _; simp [h1]
    rw [hz]; simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, neg_zero, add_zero, sub_zero]
    by_cases h0 : f 0 = 0 <;> simp [h0]
  · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]
    let j0 : Fin (A - 1) := ⟨(f 1).val - 1, by
      have : (f 1).val ≠ 0 := fun h => h1 (Fin.ext h); omega⟩
    have hsumj : ∀ i : Fin (A - 1),
        ∑ j : Fin (A - 1), (if (f 0).val ≠ i.val + 1 ∧ (f 1).val = j.val + 1 then (1 : ℤ) else 0) =
        if (f 0).val ≠ i.val + 1 then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single j0]
      · have hj : (f 1).val = j0.val + 1 := by
          have : (f 1).val ≠ 0 := fun h => h1 (Fin.ext h); simp [j0]; omega
        simp [hj]
      · intro j _ hj
        have : (f 1).val ≠ j.val + 1 := fun h => hj (Fin.ext (by simp [j0]; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsumj]
    by_cases h0 : f 0 = 0
    · simp only [h0, Fin.val_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (A - 1 : ℤ) = ((A - 1 : ℕ) : ℤ) := by omega
      simp [this]
    · let i0 : Fin (A - 1) := ⟨(f 0).val - 1, by
        have : (f 0).val ≠ 0 := fun h => h0 (Fin.ext h); omega⟩
      have hsumi : ∑ i : Fin (A - 1), (if (f 0).val ≠ i.val + 1 then (1 : ℤ) else 0) =
          ((A - 1 : ℕ) : ℤ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi : (f 0).val = i0.val + 1 := by
          have : (f 0).val ≠ 0 := fun h => h0 (Fin.ext h); simp [i0]; omega
        simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have heq : ∑ i ∈ Finset.univ.erase i0, (if i0.val + 1 ≠ i.val + 1 then (1 : ℤ) else 0) =
            ∑ _i ∈ Finset.univ.erase i0, (1 : ℤ) := by
          apply Finset.sum_congr rfl; intro i hi'
          have : i0.val ≠ i.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h.symm)
          simp [this]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin]
        simp [Nat.cast_sub (show 1 ≤ A - 1 by omega)]
      rw [hsumi]; simp [h0, h1]; omega

lemma grid_uniq (A : ℕ) [NeZero A] (hA : 2 ≤ A) (y₀ : GridY A)
    (uA : AffineFn 2 A) (u : GridY A → AffineFn 2 A)
    (hu0 : ∀ f, (u y₀).eval f = 0)
    (hties : ∀ y f, (gridEll A hA y).eval f = 0 → (u y).eval f = 0)
    (hbase : ∀ f, uA.eval f + ∑ y : GridY A, (if (gridEll A hA y).eval f < 0 then (u y).eval f else 0) = 0) :
    (∀ f, uA.eval f = 0) ∧ (∀ y f, (u y).eval f = 0) := by
  -- Step 1: u (star) = lamS • gridEll (star)
  let lamS : ℝ := (u (Sum.inl ())).c₀
  have hS : ∀ f, (u (Sum.inl ())).eval f = lamS * ((gridEll A hA (Sum.inl ())).eval f : ℝ) := by
    have hc1 : ∀ x (a : Fin A), a ≠ 0 → (u (Sum.inl ())).c₁ x a = -lamS := by
      intro x a ha
      have ht : (gridEll A hA (Sum.inl ())).eval (singleStr x a) = 0 := by
        fin_cases x <;> simp [gridEll, IntAffine.eval, Fin.sum_univ_two, singleStr, ha]
      have h := hties (Sum.inl ()) (singleStr x a) ht
      rw [AffineFn.eval_single] at h; simp only [lamS]; linarith
    intro f; simp only [AffineFn.eval, gridEll, IntAffine.eval, Fin.sum_univ_two, Int.cast_add,
      Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero]
    have h0 : (u (Sum.inl ())).c₁ 0 (f 0) = lamS * (if f 0 ≠ 0 then -1 else 0) := by
      by_cases hf : f 0 = 0
      · simp [hf, (u (Sum.inl ())).hc₀]
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, mul_neg, mul_one]; exact hc1 0 (f 0) hf
    have h1 : (u (Sum.inl ())).c₁ 1 (f 1) = lamS * (if f 1 ≠ 0 then -1 else 0) := by
      by_cases hf : f 1 = 0
      · simp [hf, (u (Sum.inl ())).hc₀]
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, mul_neg, mul_one]; exact hc1 1 (f 1) hf
    rw [h0, h1]; simp only [lamS]; ring
  -- Step 2: u (i, j) = lamP (i, j) • gridEll (i, j)
  let lamP : Fin (A - 1) × Fin (A - 1) → ℝ := fun ij =>
    (u (Sum.inr ij)).c₁ 0 ⟨ij.1.val + 1, by omega⟩
  have hP : ∀ ij : Fin (A - 1) × Fin (A - 1), ∀ f,
      (u (Sum.inr ij)).eval f = lamP ij * ((gridEll A hA (Sum.inr ij)).eval f : ℝ) := by
    intro ⟨i, j⟩
    let ii : Fin A := ⟨i.val + 1, by omega⟩
    let jj : Fin A := ⟨j.val + 1, by omega⟩
    have hii : ii ≠ 0 := fun h => by have := congr_arg Fin.val h; simp [ii] at this
    have hjj : jj ≠ 0 := fun h => by have := congr_arg Fin.val h; simp [jj] at this
    have hc0 : (u (Sum.inr (i, j))).c₀ = 0 := by
      have ht : (gridEll A hA (Sum.inr (i, j))).eval (fun _ => 0) = 0 := by
        simp [gridEll, IntAffine.eval, Fin.sum_univ_two, ii, jj, hii.symm, hjj.symm]
      have h := hties (Sum.inr (i, j)) (fun _ => 0) ht
      simpa [AffineFn.eval_zero] using h
    have ha0 : ∀ a : Fin A, a ≠ ii → (u (Sum.inr (i, j))).c₁ 0 a = 0 := by
      intro a ha
      have ht : (gridEll A hA (Sum.inr (i, j))).eval (singleStr 0 a) = 0 := by
        simp [gridEll, IntAffine.eval, Fin.sum_univ_two, singleStr, ii, jj, ha, hjj.symm]
      have h := hties (Sum.inr (i, j)) (singleStr 0 a) ht
      rw [AffineFn.eval_single, hc0, zero_add] at h; exact h
    have ha1 : ∀ b : Fin A, b ≠ jj → (u (Sum.inr (i, j))).c₁ 1 b = 0 := by
      intro b hb
      have ht : (gridEll A hA (Sum.inr (i, j))).eval (singleStr 1 b) = 0 := by
        simp [gridEll, IntAffine.eval, Fin.sum_univ_two, singleStr, ii, jj, hb, hii.symm]
      have h := hties (Sum.inr (i, j)) (singleStr 1 b) ht
      rw [AffineFn.eval_single, hc0, zero_add] at h; exact h
    have hbj : (u (Sum.inr (i, j))).c₁ 1 jj = -lamP (i, j) := by
      have ht : (gridEll A hA (Sum.inr (i, j))).eval (pairStr 0 1 ii jj) = 0 := by
        simp [gridEll, IntAffine.eval, Fin.sum_univ_two, pairStr, ii, jj]
      have h := hties (Sum.inr (i, j)) (pairStr 0 1 ii jj) ht
      rw [AffineFn.eval_pair _ (by decide : (0 : Fin 2) ≠ 1), hc0, zero_add] at h
      simp only [lamP, ii]; linarith
    intro f
    simp only [AffineFn.eval, gridEll, IntAffine.eval, Fin.sum_univ_two, hc0, zero_add,
      Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have h0 : (u (Sum.inr (i, j))).c₁ 0 (f 0) = lamP (i, j) * (if f 0 = ii then 1 else 0) := by
      by_cases hf : f 0 = ii
      · simp [hf, lamP, ii]
      · simp [hf, ha0 (f 0) hf]
    have h1 : (u (Sum.inr (i, j))).c₁ 1 (f 1) = lamP (i, j) * (if f 1 = jj then -1 else 0) := by
      by_cases hf : f 1 = jj
      · simp [hf, hbj]
      · simp [hf, ha1 (f 1) hf]
    rw [h0, h1]; simp only [ii, jj, add_comm (1 : ℕ)]; ring
  -- Step 3: Base equation implies lamP (i, j) = lamS for all (i, j)!
  have hbase_simp : ∀ f : Fin 2 → Fin A,
      uA.eval f +
        (if f 0 ≠ 0 ∧ f 1 ≠ 0 then -lamS else 0) +
        (∑ ij : Fin (A - 1) × Fin (A - 1),
          if (f 0).val ≠ ij.1.val + 1 ∧ (f 1).val = ij.2.val + 1 then -lamP ij else 0) = 0 := by
    intro f
    have h := hbase f
    rw [Fintype.sum_sum_type] at h
    have hs1 : ∑ u0 : Unit, (if (gridEll A hA (Sum.inl u0)).eval f < 0 then (u (Sum.inl u0)).eval f else 0) =
        if f 0 ≠ 0 ∧ f 1 ≠ 0 then -lamS else 0 := by
      simp only [Fintype.sum_unique, hS]
      simp only [gridEll, IntAffine.eval, Fin.sum_univ_two]
      by_cases h0 : f 0 ≠ 0 <;> by_cases h1 : f 1 ≠ 0 <;> simp [h0, h1]
    have hs2 : ∑ ij : Fin (A - 1) × Fin (A - 1),
        (if (gridEll A hA (Sum.inr ij)).eval f < 0 then (u (Sum.inr ij)).eval f else 0) =
        ∑ ij : Fin (A - 1) × Fin (A - 1),
          if (f 0).val ≠ ij.1.val + 1 ∧ (f 1).val = ij.2.val + 1 then -lamP ij else 0 := by
      apply Finset.sum_congr rfl; intro ⟨i, j⟩ _
      rw [hP]
      simp only [gridEll, IntAffine.eval, Fin.sum_univ_two, zero_add, Fin.ext_iff]
      by_cases h0 : (f 0).val = i.val + 1 <;> by_cases h1 : (f 1).val = j.val + 1 <;> simp [h0, h1]
    rw [hs1, hs2] at h; linarith
  have huA_00 : uA.c₀ = 0 := by
    have h := hbase_simp (fun _ => 0)
    have hz : ∑ ij : Fin (A - 1) × Fin (A - 1), (if (0 : ℕ) = ij.2.val + 1 then -lamP ij else 0) = 0 := by
      apply Finset.sum_eq_zero; intro ij _; simp
    simp [AffineFn.eval_zero, Fin.val_zero, hz] at h; exact h
  have huA_i0 : ∀ i : Fin A, uA.c₁ 0 i = 0 := by
    intro i
    have h := hbase_simp (singleStr 0 i)
    rw [AffineFn.eval_single, huA_00, zero_add] at h
    have hz : ∑ ij : Fin (A - 1) × Fin (A - 1),
        (if (singleStr (0 : Fin 2) i 0).val ≠ ij.1.val + 1 ∧ (singleStr (0 : Fin 2) i 1).val = ij.2.val + 1 then -lamP ij else 0) = 0 := by
      apply Finset.sum_eq_zero; intro ij _; simp [singleStr]
    simp only [singleStr, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
      and_false, Fin.val_zero] at h
    have hz' : ∑ ij : Fin (A - 1) × Fin (A - 1),
        (if ¬i.val = ij.1.val + 1 ∧ (0 : ℕ) = ij.2.val + 1 then -lamP ij else 0) = 0 := by
      apply Finset.sum_eq_zero; intro ij _; simp
    rw [hz'] at h; linarith
  have hlam_eq : ∀ i j : Fin (A - 1), lamP (i, j) = lamS := by
    intro i j
    let ii : Fin A := ⟨i.val + 1, by omega⟩
    let jj : Fin A := ⟨j.val + 1, by omega⟩
    have hii : ii ≠ 0 := fun h => by have := congr_arg Fin.val h; simp [ii] at this
    have hjj : jj ≠ 0 := fun h => by have := congr_arg Fin.val h; simp [jj] at this
    have h0j := hbase_simp (singleStr 1 jj)
    have hij := hbase_simp (pairStr 0 1 ii jj)
    rw [AffineFn.eval_single, huA_00, zero_add] at h0j
    rw [AffineFn.eval_pair _ (by decide : (0 : Fin 2) ≠ 1), huA_00, huA_i0 ii, zero_add, zero_add] at hij
    simp only [singleStr, pairStr, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      ne_eq, not_true_eq_false, false_and, hjj, hii, and_self, true_and] at h0j hij
    have hdiff :
        (∑ ij : Fin (A - 1) × Fin (A - 1),
          if (0 : ℕ) ≠ ij.1.val + 1 ∧ j.val + 1 = ij.2.val + 1 then -lamP ij else 0) -
        (∑ ij : Fin (A - 1) × Fin (A - 1),
          if i.val + 1 ≠ ij.1.val + 1 ∧ j.val + 1 = ij.2.val + 1 then -lamP ij else 0) =
        -lamP (i, j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (i, j)]
      · simp
      · intro ⟨i', j'⟩ _ hne
        by_cases hj' : j' = j
        · subst hj'
          have hi' : i' ≠ i := fun h => hne (by subst h; rfl)
          have hne_val : i.val + 1 ≠ i'.val + 1 := fun h => hi' (Fin.ext (by omega))
          have hne_i : i.val ≠ i'.val := fun h => hi' (Fin.ext h.symm)
          simp [hne_val, hne_i]
        · have hne_j : j.val + 1 ≠ j'.val + 1 := fun h => hj' (Fin.ext (by omega))
          have hne_jv : j.val ≠ j'.val := fun h => hj' (Fin.ext h.symm)
          simp [hne_j, hne_jv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h0j' : uA.c₁ 1 jj +
        ∑ ij : Fin (A - 1) × Fin (A - 1),
          (if (0 : ℕ) ≠ ij.1.val + 1 ∧ j.val + 1 = ij.2.val + 1 then -lamP ij else 0) = 0 := by
      simpa [jj] using h0j
    have hij' : uA.c₁ 1 jj + -lamS +
        ∑ ij : Fin (A - 1) × Fin (A - 1),
          (if i.val + 1 ≠ ij.1.val + 1 ∧ j.val + 1 = ij.2.val + 1 then -lamP ij else 0) = 0 := by
      simpa [ii, jj] using hij
    linarith
  have hlamS_z : lamS = 0 := by
    cases y₀ with
    | inl u0 =>
      cases u0
      have := hu0 (fun _ => 0)
      rw [hS] at this
      simp [gridEll, IntAffine.eval, Fin.sum_univ_two] at this
      exact this
    | inr ij =>
      rcases ij with ⟨i, j⟩
      have := hu0 (singleStr 1 ⟨j.val + 1, by omega⟩)
      rw [hP] at this
      have hev : (gridEll A hA (Sum.inr (i, j))).eval (singleStr 1 ⟨j.val + 1, by omega⟩) = -1 := by
        simp only [gridEll, IntAffine.eval, Fin.sum_univ_two, zero_add, singleStr,
          show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Fin.ext_iff, Fin.val_zero,
          show (0 : ℕ) ≠ i.val + 1 by omega]
        norm_num
      rw [hev] at this
      have : lamP (i, j) = 0 := by push_cast at this; linarith
      rw [hlam_eq] at this; exact this
  have hlamP_z : ∀ ij, lamP ij = 0 := fun ⟨i, j⟩ => by rw [hlam_eq, hlamS_z]
  have hu_z : ∀ y f, (u y).eval f = 0 := by
    intro y f; cases y with
    | inl u0 => cases u0; rw [hS, hlamS_z, zero_mul]
    | inr ij => rw [hP, hlamP_z, zero_mul]
  refine ⟨fun f => ?_, hu_z⟩
  have h := hbase f
  have hz : ∑ y : GridY A, (if (gridEll A hA y).eval f < 0 then (u y).eval f else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by split_ifs <;> simp [hu_z]
  rw [hz, add_zero] at h; exact h

lemma sharp_grid (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Fin 2 → Fin (bellK 2 A) → Fin A → Fin B → ℝ,
      IsQuantumBehavior 2 A B p ∧
      ¬ IsLocalOn 2 A B Finset.univ p ∧
      ∀ y₀ : Fin (bellK 2 A), IsLocalOn 2 A B (Finset.univ.erase y₀) p := by
  haveI : NeZero A := ⟨by omega⟩
  haveI : NeZero B := ⟨by omega⟩
  let i0 : Fin (A - 1) := ⟨0, by omega⟩
  let yS : GridY A := Sum.inl ()
  let yC : GridY A := Sum.inr (i0, i0)
  have hySC : yS ≠ yC := Sum.inl_ne_inr
  let detB : GridY A → Bool := fun y =>
    match y with
    | Sum.inr (i, j) => decide (0 < i.val ∧ j.val = 0)
    | Sum.inl () => false
  let q := ratBellQ (X := 2) (A := A) (B := B) (-1) yS yC detB
  obtain ⟨hq_bin, hq_nsA, hq_nsB, hq_tot⟩ := ratBellQ_ns (X := 2) (by decide) hA hB (-1) yS yC hySC detB
  have hq_viol : bellScoreWith (by omega : 1 < B) yS (gridEll A hA) (gridC A) q < 0 := by
    let b1 : Fin B := ⟨1, by omega⟩
    let a0 : Fin A := ⟨0, by omega⟩; let a1 : Fin A := ⟨1, by omega⟩
    have h01a : a0 ≠ a1 := fun h => by have := congr_arg Fin.val h; simp [a0, a1] at this
    have hq_sum_nonzero : ∀ x : Fin 2, ∑ a : Fin A, (if a ≠ 0 then (1 : ℝ) else 0) * ∑ b, q x yS a b = 1 / 2 := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
      have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1,
          (if a ≠ 0 then (1 : ℝ) else 0) * ∑ b, q x yS a b = 0 := by
        apply Finset.sum_eq_zero; intro a ha
        have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
        have : ∑ b : Fin B, q x yS a b = 0 := Finset.sum_eq_zero fun b _ => by
          simp [q, ratBellQ, h0, h1]
        rw [this, mul_zero]
      rw [hz, add_zero]
      have ha1_m : ∑ b : Fin B, q x yS a1 b = 1 / 2 := by
        let b0 : Fin B := ⟨0, by omega⟩
        have h01b : b0 ≠ b1 := fun h => by have := congr_arg Fin.val h; simp [b0, b1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01b.symm, Finset.mem_univ b1⟩)]
        have hbz : ∑ b ∈ (Finset.univ.erase b0).erase b1, q x yS a1 b = 0 :=
          Finset.sum_eq_zero fun b hb => hq_bin x yS a1 b (by
            have h1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have h0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
            omega)
        rw [hbz, add_zero]; fin_cases x <;> simp [q, ratBellQ, a1, b0, b1] <;> norm_num
      simp [a0, a1, ha1_m]
    have hq_b1_S : ∑ a : Fin A, q 0 yS a b1 = 1 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
      have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1, q 0 yS a b1 = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          simp [q, ratBellQ, h0, h1]
      rw [hz, add_zero]; simp [q, ratBellQ, a0, a1, b1]; norm_num
    have hq_val : bellScoreWith (by omega : 1 < B) yS (gridEll A hA) (gridC A) q = -1 / 5 := by
      unfold bellScoreWith
      have ht1 : ((gridC A).c₀ : ℝ) = 0 := by simp [gridC]
      have ht2 : ∑ x : Fin 2, ∑ a : Fin A, ((gridC A).c₁ x a : ℝ) * ∑ b : Fin B, q x yS a b =
          ((A - 1 : ℕ) : ℝ) / 2 := by
        rw [Fin.sum_univ_two]
        have hx0 : ∑ a : Fin A, ((gridC A).c₁ 0 a : ℝ) * ∑ b, q 0 yS a b = 0 := by simp [gridC]
        have hx1 : ∑ a : Fin A, ((gridC A).c₁ 1 a : ℝ) * ∑ b, q 1 yS a b =
            ((A - 1 : ℕ) : ℝ) * ∑ a : Fin A, (if a ≠ 0 then (1 : ℝ) else 0) * ∑ b, q 1 yS a b := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          simp only [gridC, true_and]
          by_cases ha : a ≠ 0
          · simp [ha, Int.cast_sub, Nat.cast_sub (show 1 ≤ A by omega)]
          · simp [ha]
        rw [hx0, zero_add, hx1, hq_sum_nonzero 1]; ring
      have ht3 : ∑ y : GridY A, ((gridEll A hA y).c₀ : ℝ) * ∑ a : Fin A, q 0 y a b1 = 1 / 2 := by
        rw [Fintype.sum_sum_type]; simp [gridEll, yS, hq_b1_S]
      have ht4 : ∑ y : GridY A, ∑ x : Fin 2, ∑ a : Fin A, ((gridEll A hA y).c₁ x a : ℝ) * q x y a b1 =
          -17 / 20 - 14 / 40 - (((A - 1 : ℕ) : ℝ) - 1) / 2 := by
        rw [Fintype.sum_sum_type]
        have hS4 : ∑ u : Unit, ∑ x : Fin 2, ∑ a : Fin A, ((gridEll A hA (Sum.inl u)).c₁ x a : ℝ) * q x (Sum.inl u) a b1 =
            -17 / 20 := by
          simp only [Fintype.sum_unique, gridEll, Fin.sum_univ_two]
          have hq1 : ∀ x : Fin 2, ∑ a : Fin A, (if a ≠ 0 then (-1 : ℝ) else 0) * q x yS a b1 = -17 / 40 := by
            intro x
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
            have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1,
                (if a ≠ 0 then (-1 : ℝ) else 0) * q x yS a b1 = 0 :=
              Finset.sum_eq_zero fun a ha => by
                have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
                have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
                simp [q, ratBellQ, h0, h1]
            rw [hz, add_zero]; fin_cases x <;> simp [q, ratBellQ, a0, a1, b1] <;> norm_num
          have hcast : ∀ x : Fin 2, ∑ a : Fin A, ((if a ≠ 0 then (-1 : ℤ) else 0) : ℝ) * q x yS a b1 =
              ∑ a : Fin A, (if a ≠ 0 then (-1 : ℝ) else 0) * q x yS a b1 := fun x =>
            Finset.sum_congr rfl fun a _ => by by_cases ha : a ≠ 0 <;> simp [ha]
          have hs_eq : (∑ a : Fin A, ((if a ≠ 0 then (-1 : ℤ) else 0) : ℝ) * q 0 (Sum.inl default) a b1) +
              (∑ a : Fin A, ((if a ≠ 0 then (-1 : ℤ) else 0) : ℝ) * q 1 (Sum.inl default) a b1) = -17 / 20 := by
            show (∑ a : Fin A, ((if a ≠ 0 then (-1 : ℤ) else 0) : ℝ) * q 0 yS a b1) +
              (∑ a : Fin A, ((if a ≠ 0 then (-1 : ℤ) else 0) : ℝ) * q 1 yS a b1) = -17 / 20
            rw [hcast 0, hcast 1, hq1 0, hq1 1]; norm_num
          simpa [Int.cast_ite] using hs_eq
        have hP4 : ∑ ij : Fin (A - 1) × Fin (A - 1), ∑ x : Fin 2, ∑ a : Fin A,
            ((gridEll A hA (Sum.inr ij)).c₁ x a : ℝ) * q x (Sum.inr ij) a b1 =
            -14 / 40 - (((A - 1 : ℕ) : ℝ) - 1) / 2 := by
          rw [Fintype.sum_prod_type]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hi0 : ∑ j : Fin (A - 1), ∑ x : Fin 2, ∑ a : Fin A,
              ((gridEll A hA (Sum.inr (i0, j))).c₁ x a : ℝ) * q x (Sum.inr (i0, j)) a b1 = -14 / 40 := by
            rw [Finset.sum_eq_single i0]
            · rw [Fin.sum_univ_two]
              have h0 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i0, i0))).c₁ 0 a : ℝ) * q 0 yC a b1 = 3 / 40 := by
                rw [Finset.sum_eq_single a1]
                · simp [gridEll, i0, a1, yC, q, ratBellQ, b1, hySC.symm]
                · intro a _ ha
                  have hne : a ≠ ⟨1, by omega⟩ := ha
                  simp [gridEll, i0, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              have h1 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i0, i0))).c₁ 1 a : ℝ) * q 1 yC a b1 = -17 / 40 := by
                rw [Finset.sum_eq_single a1]
                · simp [gridEll, i0, a1, yC, q, ratBellQ, b1, hySC.symm]; ring
                · intro a _ ha
                  have hne : a ≠ ⟨1, by omega⟩ := ha
                  simp [gridEll, i0, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              change (∑ a, ((gridEll A hA (Sum.inr (i0, i0))).c₁ 0 a : ℝ) * q 0 yC a b1) +
                (∑ a, ((gridEll A hA (Sum.inr (i0, i0))).c₁ 1 a : ℝ) * q 1 yC a b1) = -14 / 40
              rw [h0, h1]; norm_num
            · intro j _ hj
              have hneC : (Sum.inr (i0, j) : GridY A) ≠ yC := by simp [yC, hj]
              have hneS : (Sum.inr (i0, j) : GridY A) ≠ yS := Sum.inr_ne_inl
              rw [Fin.sum_univ_two]
              have h0 : q 0 (Sum.inr (i0, j)) ⟨i0.val + 1, by omega⟩ b1 = 0 := by
                simp [q, ratBellQ, hneS, hneC, detB, i0, b1]
              have h1 : q 1 (Sum.inr (i0, j)) ⟨j.val + 1, by omega⟩ b1 = 0 := by
                have hj2 : ¬(j.val + 1 < 2) := by
                  have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega
                simp [q, ratBellQ, hneS, hneC, detB, i0, b1, hj2]
              have hs0 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i0, j))).c₁ 0 a : ℝ) * q 0 (Sum.inr (i0, j)) a b1 = 0 := by
                rw [Finset.sum_eq_single ⟨i0.val + 1, by omega⟩]
                · simp [h0]
                · intro a _ ha; simp [gridEll, ha]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hs1 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i0, j))).c₁ 1 a : ℝ) * q 1 (Sum.inr (i0, j)) a b1 = 0 := by
                rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
                · simp [h1]
                · intro a _ ha; simp [gridEll, ha]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hs0, hs1, add_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hi_rest : ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin (A - 1), ∑ x : Fin 2, ∑ a : Fin A,
              ((gridEll A hA (Sum.inr (i, j))).c₁ x a : ℝ) * q x (Sum.inr (i, j)) a b1 =
              -(((A - 1 : ℕ) : ℝ) - 1) / 2 := by
            have hterm : ∀ i ∈ Finset.univ.erase i0,
                ∑ j : Fin (A - 1), ∑ x : Fin 2, ∑ a : Fin A,
                  ((gridEll A hA (Sum.inr (i, j))).c₁ x a : ℝ) * q x (Sum.inr (i, j)) a b1 = -1 / 2 := by
              intro i hi
              have hi_pos : 0 < i.val := by
                have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
              rw [Finset.sum_eq_single i0]
              · have hneC : (Sum.inr (i, i0) : GridY A) ≠ yC := by simp [yC, show i ≠ i0 from (Finset.mem_erase.mp hi).1]
                have hneS : (Sum.inr (i, i0) : GridY A) ≠ yS := Sum.inr_ne_inl
                rw [Fin.sum_univ_two]
                have hs0 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i, i0))).c₁ 0 a : ℝ) * q 0 (Sum.inr (i, i0)) a b1 = 0 := by
                  rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
                  · have hi2 : ¬(i.val + 1 < 2) := by omega
                    simp [q, ratBellQ, hneS, hneC, detB, i0, b1, hi_pos, hi2]
                  · intro a _ ha; simp [gridEll, ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hs1 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i, i0))).c₁ 1 a : ℝ) * q 1 (Sum.inr (i, i0)) a b1 = -1 / 2 := by
                  rw [Finset.sum_eq_single ⟨i0.val + 1, by omega⟩]
                  · simp [gridEll, q, ratBellQ, hneS, hneC, detB, i0, b1, hi_pos]; norm_num
                  · intro a _ ha; simp [gridEll, ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hs0, hs1, zero_add]
              · intro j _ hj
                have hneC : (Sum.inr (i, j) : GridY A) ≠ yC := by simp [yC, show i ≠ i0 from (Finset.mem_erase.mp hi).1]
                have hneS : (Sum.inr (i, j) : GridY A) ≠ yS := Sum.inr_ne_inl
                have hj_ne : j.val ≠ 0 := fun h => hj (Fin.ext h)
                rw [Fin.sum_univ_two]
                have hs0 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i, j))).c₁ 0 a : ℝ) * q 0 (Sum.inr (i, j)) a b1 = 0 := by
                  rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
                  · simp [q, ratBellQ, hneS, hneC, detB, b1, hj_ne]
                  · intro a _ ha; simp [gridEll, ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hs1 : ∑ a : Fin A, ((gridEll A hA (Sum.inr (i, j))).c₁ 1 a : ℝ) * q 1 (Sum.inr (i, j)) a b1 = 0 := by
                  rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
                  · simp [q, ratBellQ, hneS, hneC, detB, b1, hj_ne]
                  · intro a _ ha; simp [gridEll, ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hs0, hs1, add_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl hterm, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            have : ((A - 1 - 1 : ℕ) : ℝ) = ((A - 1 : ℕ) : ℝ) - 1 := by
              have : 1 ≤ A - 1 := by omega
              rw [Nat.cast_sub this]; simp
            rw [nsmul_eq_mul, this]; ring
          rw [hi0, hi_rest]; ring
        rw [hS4, hP4]; ring
      dsimp only; rw [ht1, ht2, ht3, ht4]; ring
    linarith
  obtain ⟨p, hp_q, hp_nl, hp_loc⟩ := sharp_from_facet (by omega : 1 < B) yS (gridEll A hA) (gridC A)
    (grid_hc_min A hA) (grid_uniq A hA) q (ratBellQ_quantum hA hB (Or.inr rfl) hySC detB)
    hq_bin hq_nsA hq_nsB hq_tot hq_viol
  -- Transport from GridY A to Fin (bellK 2 A) along Fintype.equivFinOfCardEq
  let e : GridY A ≃ Fin (bellK 2 A) := Fintype.equivFinOfCardEq (gridY_card A hA)
  refine ⟨fun x y a b => p x (e.symm y) a b, ?_, ?_, ?_⟩
  · obtain ⟨dA, dB, hdA, hdB, ρ, M, N, hρ, htr, hM, hMs, hN, hNs, hP⟩ := hp_q
    exact ⟨dA, dB, hdA, hdB, ρ, M, fun y b => N (e.symm y) b, hρ, htr, hM, hMs,
      fun y b => hN (e.symm y) b, fun y => hNs (e.symm y), fun x y a b => hP x (e.symm y) a b⟩
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    apply hp_nl
    let eU : ↥(Finset.univ : Finset (Fin (bellK 2 A))) ≃ GridY A :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans e.symm
    let eG : (GridY A → Fin B) ≃ (↥(Finset.univ : Finset (Fin (bellK 2 A))) → Fin B) :=
      Equiv.arrowCongr eU.symm (Equiv.refl _)
    refine ⟨fun f g => w f (eG g), fun f g => hw_nn f (eG g), ?_, ?_⟩
    · rw [← hw_sum]; apply Finset.sum_congr rfl; intro f _; exact eG.sum_comp (w f)
    · intro x y a b
      have := hw_eq x ⟨e y, Finset.mem_univ _⟩ a b
      simp only [Equiv.symm_apply_apply] at this
      rw [this]; apply Finset.sum_congr rfl; intro f _
      have hg_eq : ∀ g : GridY A → Fin B, g y = eG g ⟨e y, Finset.mem_univ _⟩ := fun _ => by
        simp [eG, eU]
      dsimp only; simp_rw [hg_eq]
      symm; exact eG.sum_comp (fun g => if f x = a ∧ g ⟨e y, Finset.mem_univ _⟩ = b then w f g else 0)
  · intro y₀
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hp_loc (e.symm y₀)
    let S₁ : Finset (GridY A) := Finset.univ.erase (e.symm y₀)
    let S₂ : Finset (Fin (bellK 2 A)) := Finset.univ.erase y₀
    let eS : S₁ ≃ S₂ :=
      { toFun := fun y => ⟨e y.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (e.injective (by simpa using h)), Finset.mem_univ _⟩⟩
        invFun := fun y => ⟨e.symm y.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (by simpa using congr_arg e h), Finset.mem_univ _⟩⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    let eG : (S₂ → Fin B) ≃ (S₁ → Fin B) := Equiv.arrowCongr eS.symm (Equiv.refl _)
    refine ⟨fun f g => w f (eG g), fun f g => hw_nn f (eG g), ?_, ?_⟩
    · rw [← hw_sum]; apply Finset.sum_congr rfl; intro f _; exact eG.sum_comp (w f)
    · intro x y a b
      have := hw_eq x (eS.symm y) a b
      have heq_y : p x (e.symm y.1) a b = p x (eS.symm y).1 a b := rfl
      dsimp only; rw [heq_y, this]; apply Finset.sum_congr rfl; intro f _
      have hg_eq : ∀ g : S₂ → Fin B, g y = eG g (eS.symm y) := fun _ => by simp [eG, eS]
      simp_rw [hg_eq]
      symm; exact eG.sum_comp (fun g => if f x = a ∧ g (eS.symm y) = b then w f g else 0)

end OMA.Physics.sharp_quantum_bell_setting_bound
/-! ## Section 4: The `X ≥ 3` Cyclic Facet (all `X ≥ 3`, `A, B ≥ 2`) -/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open OMA.S_sharp_quantum_bell_setting_bound

/-- Cyclic successor `r ↦ (r + 1) mod X`. -/
def cSucc {X : ℕ} [NeZero X] (r : Fin X) : Fin X :=
  ⟨(r.val + 1) % X, Nat.mod_lt _ (NeZero.pos X)⟩

/-- Cyclic predecessor `r ↦ (r + X - 1) mod X`. -/
def cPred {X : ℕ} [NeZero X] (r : Fin X) : Fin X :=
  ⟨(r.val + (X - 1)) % X, Nat.mod_lt _ (NeZero.pos X)⟩

lemma cSucc_cPred {X : ℕ} [NeZero X] (r : Fin X) : cSucc (cPred r) = r := by
  ext; simp only [cSucc, cPred]
  have hX : 0 < X := NeZero.pos X
  have hr : r.val < X := r.isLt
  have : ((r.val + (X - 1)) % X + 1) % X = (r.val + (X - 1) + 1) % X := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [this, show r.val + (X - 1) + 1 = r.val + X by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma cPred_cSucc {X : ℕ} [NeZero X] (r : Fin X) : cPred (cSucc r) = r := by
  ext; simp only [cSucc, cPred]
  have hX : 0 < X := NeZero.pos X
  have hr : r.val < X := r.isLt
  have : ((r.val + 1) % X + (X - 1)) % X = (r.val + 1 + (X - 1)) % X := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [this, show r.val + 1 + (X - 1) = r.val + X by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma cSucc_ne_self {X : ℕ} [NeZero X] (hX : 3 ≤ X) (r : Fin X) : cSucc r ≠ r := by
  intro h; have hv := congr_arg Fin.val h; simp only [cSucc] at hv
  have hr := r.isLt
  by_cases hlast : r.val + 1 < X
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have : r.val + 1 = X := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma cSucc_cSucc_ne_self {X : ℕ} [NeZero X] (hX : 3 ≤ X) (r : Fin X) : cSucc (cSucc r) ≠ r := by
  intro h; have hv := congr_arg Fin.val h; simp only [cSucc] at hv
  have : ((r.val + 1) % X + 1) % X = (r.val + 2) % X := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [this] at hv
  have hr := r.isLt
  by_cases h2 : r.val + 2 < X
  · rw [Nat.mod_eq_of_lt h2] at hv; omega
  · have : (r.val + 2) % X = r.val + 2 - X := by
      have hsub : r.val + 2 = (r.val + 2 - X) + X := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this] at hv; omega

lemma cSucc_injective {X : ℕ} [NeZero X] : Function.Injective (cSucc (X := X)) := by
  intro a b h; have := congr_arg cPred h; simpa [cPred_cSucc] using this

/-- The adjacent equal-nonzero-pair string `v • e_{k+1} + v • e_{k+2}`. -/
def cycPair {X A : ℕ} [NeZero X] [NeZero A] (k : Fin X) (v : Fin A) : Fin X → Fin A :=
  pairStr (cSucc k) (cSucc (cSucc k)) v v

lemma cycPair_wt {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (k : Fin X) {v : Fin A} (hv : v ≠ 0) :
    wt (cycPair k v) = 2 := by
  have hne : cSucc k ≠ cSucc (cSucc k) := (cSucc_ne_self hX (cSucc k)).symm
  have hset : (Finset.univ.filter fun r : Fin X => cycPair k v r ≠ 0) =
      {cSucc k, cSucc (cSucc k)} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, cycPair, pairStr]
    by_cases h1 : r = cSucc k
    · subst h1; simp only [↓reduceIte, true_or, iff_true]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩
    · by_cases h2 : r = cSucc (cSucc k)
      · subst h2; simp only [h1, ↓reduceIte, or_true, iff_true]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, hv]⟩
      · simp only [h1, h2, ↓reduceIte, or_self, iff_false]
        intro hm; exact (Finset.mem_filter.mp hm).2 (by simp [h1, h2])
  unfold wt; rw [hset, Finset.card_pair hne]

lemma cycPair_injective {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X)
    {k1 k2 : Fin X} {v1 v2 : Fin A} (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0)
    (heq : cycPair k1 v1 = cycPair k2 v2) : k1 = k2 ∧ v1 = v2 := by
  have hsupp : ({cSucc k1, cSucc (cSucc k1)} : Finset (Fin X)) = {cSucc k2, cSucc (cSucc k2)} := by
    ext r
    have := congr_arg (· ≠ 0) (congrFun heq r)
    simp only [cycPair, pairStr] at this
    by_cases h1 : r = cSucc k1 <;> by_cases h2 : r = cSucc (cSucc k1) <;>
      by_cases h3 : r = cSucc k2 <;> by_cases h4 : r = cSucc (cSucc k2) <;>
      simp_all [hv1, hv2]
  have hmem : cSucc k1 ∈ ({cSucc k2, cSucc (cSucc k2)} : Finset (Fin X)) := by
    rw [← hsupp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hk : k1 = k2 := by
    rcases hmem with h1 | h2
    · exact cSucc_injective h1
    · exfalso
      have hmem2 : cSucc (cSucc k1) ∈ ({cSucc k2, cSucc (cSucc k2)} : Finset (Fin X)) := by
        rw [← hsupp]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h3 | h4
      · rw [h2] at h3
        exact cSucc_cSucc_ne_self hX (cSucc k2) h3
      · have : cSucc k1 = cSucc k2 := cSucc_injective h4
        rw [h2] at this
        exact cSucc_ne_self hX (cSucc k2) this
  subst hk
  have hv : v1 = v2 := by
    have := congrFun heq (cSucc k1)
    simpa [cycPair, pairStr] using this
  exact ⟨rfl, hv⟩

/-- Index type of Bob settings for `X ≥ 3`: `star` plus all strings of weight `≥ 2`. -/
abbrev CycY (X A : ℕ) [NeZero A] := Unit ⊕ {h : Fin X → Fin A // 2 ≤ wt h}

lemma cycY_card (X A : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) :
    haveI : NeZero A := ⟨by omega⟩
    Fintype.card (CycY X A) = bellK X A := by
  haveI : NeZero A := ⟨by omega⟩
  have hwt0 : (Finset.univ.filter fun f : Fin X → Fin A => wt f = 0).card = 1 := by
    have hset : (Finset.univ.filter fun f : Fin X → Fin A => wt f = 0) = {fun _ => 0} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, wt,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
      constructor
      · intro h; funext r; exact h (by trivial)
      · intro h r _; simp [h]
    rw [hset, Finset.card_singleton]
  have hwt1 : (Finset.univ.filter fun f : Fin X → Fin A => wt f = 1).card = X * (A - 1) := by
    let e : Fin X × {v : Fin A // v ≠ 0} ≃ {f : Fin X → Fin A // wt f = 1} :=
      { toFun := fun ⟨j, v⟩ => ⟨singleStr j v.1, by
          unfold wt
          have : (Finset.univ.filter fun r : Fin X => singleStr j v.1 r ≠ 0) = {j} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleStr]
            by_cases hr : r = j <;> simp [hr, v.2]
          rw [this, Finset.card_singleton]⟩
        invFun := fun ⟨f, hf⟩ =>
          let j := (Finset.card_eq_one.mp hf).choose
          have hj : (Finset.univ.filter fun r : Fin X => f r ≠ 0) = {j} :=
            (Finset.card_eq_one.mp hf).choose_spec
          have hfj : f j ≠ 0 := by
            have : j ∈ Finset.univ.filter fun r => f r ≠ 0 := by rw [hj]; simp
            exact (Finset.mem_filter.mp this).2
          (j, ⟨f j, hfj⟩)
        left_inv := fun ⟨j, v⟩ => by
          have hw1 : wt (singleStr j v.1) = 1 := by
            unfold wt
            have : (Finset.univ.filter fun r : Fin X => singleStr j v.1 r ≠ 0) = {j} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleStr]
              by_cases hr : r = j <;> simp [hr, v.2]
            rw [this, Finset.card_singleton]
          have hspec : (Finset.univ.filter fun r : Fin X => singleStr j v.1 r ≠ 0) =
              {(Finset.card_eq_one.mp hw1).choose} :=
            (Finset.card_eq_one.mp hw1).choose_spec
          have hj' : (Finset.card_eq_one.mp hw1).choose = j := by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hw1
            have hmem : (Finset.card_eq_one.mp hw1).choose ∈
                Finset.univ.filter fun r : Fin X => singleStr j v.1 r ≠ 0 := by
              have hs := (Finset.card_eq_one.mp hw1).choose_spec
              have h1 : (Finset.card_eq_one.mp hw1).choose ∈ {(Finset.card_eq_one.mp hw1).choose} :=
                Finset.mem_singleton_self _
              exact (Finset.ext_iff.mp hs _).mpr h1
            have hne := (Finset.mem_filter.mp hmem).2
            by_contra hcon; exact hne (by dsimp [singleStr]; exact if_neg hcon)
          apply Prod.ext hj'
          apply Subtype.ext; change singleStr j v.1 _ = v.1; rw [hj']; simp [singleStr]
        right_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext r
          have hspec := (Finset.card_eq_one.mp hf).choose_spec
          simp only [singleStr]
          by_cases hr : r = (Finset.card_eq_one.mp hf).choose
          · simp [hr]
          · simp only [hr, ↓reduceIte]
            by_contra hne
            have : r ∈ Finset.univ.filter fun r => f r ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
            rw [hspec, Finset.mem_singleton] at this; exact hr this }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    have hcard_nz : Fintype.card {v : Fin A // v ≠ 0} = A - 1 := by
      have := Fintype.card_subtype_compl (fun v : Fin A => v = 0)
      simpa [Fintype.card_unique] using this
    rw [hcard_nz]
  have hpart :
      (Finset.univ.filter fun f : Fin X → Fin A => wt f = 0).card +
      (Finset.univ.filter fun f : Fin X → Fin A => wt f = 1).card +
      (Finset.univ.filter fun f : Fin X → Fin A => 2 ≤ wt f).card = A ^ X := by
    have hdisj01 : Disjoint (Finset.univ.filter fun f : Fin X → Fin A => wt f = 0)
                            (Finset.univ.filter fun f : Fin X → Fin A => wt f = 1) := by
      rw [Finset.disjoint_filter]; intro f _ h0 h1; omega
    have hdisj012 : Disjoint ((Finset.univ.filter fun f : Fin X → Fin A => wt f = 0) ∪
                              (Finset.univ.filter fun f : Fin X → Fin A => wt f = 1))
                             (Finset.univ.filter fun f : Fin X → Fin A => 2 ≤ wt f) := by
      rw [Finset.disjoint_left]; intro f hf h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf h2
      omega
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012]
    have huniv :
        (Finset.univ.filter fun f : Fin X → Fin A => wt f = 0) ∪
        (Finset.univ.filter fun f : Fin X → Fin A => wt f = 1) ∪
        (Finset.univ.filter fun f : Fin X → Fin A => 2 ≤ wt f) = Finset.univ := by
      ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [CycY, Fintype.card_sum, Fintype.card_unit, bellK, ← Fintype.card_subtype] at *
  rw [hwt0, hwt1] at hpart
  omega

/-- The `cyc(k, v)` affine functional: `[f_k≠0] - [f_{k+1}=v] + [f_{k+2}∉{0,v}] + ∑_{r∉{k,k+1,k+2}} [f_r≠0]`. -/
def cycPairAff {X A : ℕ} [NeZero X] [NeZero A] (k : Fin X) (v : Fin A) : IntAffine X A where
  c₀ := 0
  c₁ r a :=
    if a = 0 then 0
    else if r = cSucc k then (if a = v then -1 else 0)
    else if r = cSucc (cSucc k) then (if a ≠ 0 ∧ a ≠ v then 1 else 0)
    else (if a ≠ 0 then 1 else 0)
  hc₀ _ := rfl

private lemma cycPairAff_c1 {X A : ℕ} [NeZero X] [NeZero A] (k : Fin X) {v : Fin A} (hv : v ≠ 0)
    (r : Fin X) (a : Fin A) :
    (cycPairAff k v).c₁ r a =
      if r = cSucc k then (if a = v then -1 else 0)
      else if r = cSucc (cSucc k) then (if a ≠ 0 ∧ a ≠ v then 1 else 0)
      else (if a ≠ 0 then 1 else 0) := by
  unfold cycPairAff; dsimp only
  by_cases ha : a = 0
  · subst ha; by_cases h1 : r = cSucc k <;> by_cases h2 : r = cSucc (cSucc k) <;> simp [h1, h2, hv.symm]
  · simp [ha]

/-- The `cell(h)` affine functional: `(wt h - 1) - ∑_{h_r≠0} [f_r=h_r] + ∑_{h_r=0} [f_r≠0]`. -/
def cellAff {X A : ℕ} [NeZero X] [NeZero A] (h : Fin X → Fin A) : IntAffine X A where
  c₀ := (wt h : ℤ) - 1
  c₁ r a := if h r ≠ 0 then (if a = h r then -1 else 0) else (if a ≠ 0 then 1 else 0)
  hc₀ r := by
    by_cases hr : h r = 0
    · simp [hr]
    · simp [hr, Ne.symm hr]

/-- The `star` affine functional: `-1 + ∑_r [f_r ≠ 0]`. -/
def starAff (X A : ℕ) [NeZero A] : IntAffine X A where
  c₀ := -1
  c₁ _ a := if a ≠ 0 then 1 else 0
  hc₀ _ := by simp

noncomputable def cycEll (X A : ℕ) [NeZero X] [NeZero A] : CycY X A → IntAffine X A
  | Sum.inl () => starAff X A
  | Sum.inr ⟨h, _⟩ =>
      if hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ h = cycPair k v then
        cycPairAff hcyc.choose hcyc.choose_spec.choose
      else cellAff h

def cycC (X A : ℕ) [NeZero A] : IntAffine X A :=
  ⟨1, fun _ _ => 0, fun _ => rfl⟩

/-- Unique `y : CycY X A` with `(cycEll y).eval f < 0`. -/
noncomputable def ownerY {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (f : Fin X → Fin A) : CycY X A :=
  if h0 : wt f = 0 then Sum.inl ()
  else if h1 : wt f = 1 then
    let j := (Finset.card_eq_one.mp h1).choose
    Sum.inr ⟨cycPair (cPred j) (f j), by
      have hj : (Finset.univ.filter fun r : Fin X => f r ≠ 0) = {j} :=
        (Finset.card_eq_one.mp h1).choose_spec
      have hfj : f j ≠ 0 := by
        have hm : j ∈ Finset.univ.filter (fun r : Fin X => f r ≠ 0) := by rw [hj]; simp
        exact (Finset.mem_filter.mp hm).2
      rw [cycPair_wt hX (cPred j) hfj]⟩
  else Sum.inr ⟨f, by omega⟩

lemma cycPairAff_eval_lt_zero {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X)
    (k : Fin X) {v : Fin A} (hv : v ≠ 0) (f : Fin X → Fin A) :
    (cycPairAff k v).eval f < 0 ↔ f = singleStr (cSucc k) v ∨ f = cycPair k v := by
  have h12 : cSucc k ≠ cSucc (cSucc k) := (cSucc_ne_self hX (cSucc k)).symm
  have hev : (cycPairAff k v).eval f =
      (if f (cSucc k) = v then (-1 : ℤ) else 0) +
      (if f (cSucc (cSucc k)) ≠ 0 ∧ f (cSucc (cSucc k)) ≠ v then (1 : ℤ) else 0) +
      ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
        (if f r ≠ 0 then (1 : ℤ) else 0) := by
    unfold IntAffine.eval
    simp_rw [cycPairAff_c1 k hv]
    change (0 : ℤ) + _ = _
    rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (cSucc k))]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ (cSucc (cSucc k))⟩)]
    simp only [h12.symm, ↓reduceIte]
    have hrest : ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
        (if r = cSucc k then if f r = v then (-1 : ℤ) else 0
         else if r = cSucc (cSucc k) then if f r ≠ 0 ∧ f r ≠ v then 1 else 0
         else if f r ≠ 0 then 1 else 0) =
        ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
          (if f r ≠ 0 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl; intro r hr
      have hm : r ≠ cSucc (cSucc k) := (Finset.mem_erase.mp hr).1
      have hj : r ≠ cSucc k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hj, hm]
    rw [hrest]; ring
  have hsum_nn : 0 ≤ ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
      (if f r ≠ 0 then (1 : ℤ) else 0) := Finset.sum_nonneg fun _ _ => by split_ifs <;> omega
  constructor
  · intro hlt
    rw [hev] at hlt
    have hfj : f (cSucc k) = v := by by_contra h; split_ifs at hlt <;> omega
    have hfm : f (cSucc (cSucc k)) = 0 ∨ f (cSucc (cSucc k)) = v := by
      by_contra h; push Not at h; split_ifs at hlt <;> omega
    have hrest0 : ∀ r, r ≠ cSucc k → r ≠ cSucc (cSucc k) → f r = 0 := by
      intro r hr1 hr2
      have hmem : r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)) :=
        Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ _⟩⟩
      have hle := Finset.single_le_sum (f := fun r => if f r ≠ 0 then (1 : ℤ) else 0)
        (fun _ _ => by split_ifs <;> omega) hmem
      split_ifs at hlt hle <;> try omega
    rcases hfm with hm0 | hmv
    · left; funext r; simp only [singleStr]
      by_cases h1 : r = cSucc k
      · simp [h1, hfj]
      · by_cases h2 : r = cSucc (cSucc k)
        · simp [h2, h12.symm, hm0]
        · simp [h1, hrest0 r h1 h2]
    · right; funext r; simp only [cycPair, pairStr]
      by_cases h1 : r = cSucc k
      · simp [h1, hfj]
      · by_cases h2 : r = cSucc (cSucc k)
        · simp [h1, h2, hmv]
        · simp [h1, h2, hrest0 r h1 h2]
  · intro h; rw [hev]
    rcases h with rfl | rfl
    · have hsum_eq : ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
          (if singleStr (cSucc k) v r ≠ 0 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hj : r ≠ cSucc k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [singleStr, hj]
      rw [hsum_eq]
      simp only [singleStr, ↓reduceIte, h12.symm, ne_eq, not_true_eq_false, false_and]
      norm_num
    · have hsum_eq : ∑ r ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
          (if cycPair k v r ≠ 0 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hm : r ≠ cSucc (cSucc k) := (Finset.mem_erase.mp hr).1
          have hj : r ≠ cSucc k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [cycPair, pairStr, hj, hm]
      rw [hsum_eq]
      simp only [cycPair, pairStr, ↓reduceIte, h12.symm, ne_eq, not_true_eq_false, and_false]
      norm_num

lemma cellAff_eval_lt_zero {X A : ℕ} [NeZero X] [NeZero A] (h f : Fin X → Fin A) :
    (cellAff h).eval f < 0 ↔ f = h := by
  unfold cellAff IntAffine.eval
  have hsplit : ∑ r : Fin X, (if h r ≠ 0 then if f r = h r then (-1 : ℤ) else 0
                              else if f r ≠ 0 then 1 else 0) =
      -(∑ r : Fin X, if h r ≠ 0 ∧ f r = h r then (1 : ℤ) else 0) +
       (∑ r : Fin X, if h r = 0 ∧ f r ≠ 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    by_cases hhr : h r = 0 <;> by_cases hfr : f r = 0 <;> by_cases heq : f r = h r <;> simp_all
  rw [hsplit]
  have hle : ∑ r : Fin X, (if h r ≠ 0 ∧ f r = h r then (1 : ℤ) else 0) ≤ (wt h : ℤ) := by
    unfold wt
    have hcard : (∑ r : Fin X, if h r ≠ 0 ∧ f r = h r then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun r : Fin X => h r ≠ 0 ∧ f r = h r).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [hcard]
    exact_mod_cast Finset.card_le_card (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.1)
  have hnn : 0 ≤ ∑ r : Fin X, (if h r = 0 ∧ f r ≠ 0 then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> omega
  constructor
  · intro hlt
    change (wt h : ℤ) - 1 + _ < 0 at hlt
    have heq_wt : ∑ r : Fin X, (if h r ≠ 0 ∧ f r = h r then (1 : ℤ) else 0) = (wt h : ℤ) := by omega
    have hz_off : ∑ r : Fin X, (if h r = 0 ∧ f r ≠ 0 then (1 : ℤ) else 0) = 0 := by omega
    funext r
    by_cases hhr : h r = 0
    · have hle_r := Finset.single_le_sum (f := fun r => if h r = 0 ∧ f r ≠ 0 then (1 : ℤ) else 0)
        (fun _ _ => by split_ifs <;> omega) (Finset.mem_univ r)
      rw [hz_off] at hle_r
      by_contra hne; simp [hhr, hne] at hle_r; exact absurd hle_r (by omega)
    · have hsub : (Finset.univ.filter fun r : Fin X => h r ≠ 0 ∧ f r = h r) =
          (Finset.univ.filter fun r : Fin X => h r ≠ 0) := by
        apply Finset.eq_of_subset_of_card_le
        · intro r' hr'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢; exact hr'.1
        · unfold wt at heq_wt
          have : (Finset.univ.filter fun r : Fin X => h r ≠ 0 ∧ f r = h r).card =
              (Finset.univ.filter fun r : Fin X => h r ≠ 0).card := by
            have hcast : ((Finset.univ.filter fun r : Fin X => h r ≠ 0 ∧ f r = h r).card : ℤ) =
                ((Finset.univ.filter fun r : Fin X => h r ≠ 0).card : ℤ) := by
              simpa [Finset.sum_boole] using heq_wt
            exact_mod_cast hcast
          omega
      have hmem : r ∈ Finset.univ.filter fun r : Fin X => h r ≠ 0 ∧ f r = h r := by
        rw [hsub]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhr⟩
      exact (Finset.mem_filter.mp hmem).2.2
  · rintro rfl
    have h1 : ∑ r : Fin X, (if f r ≠ 0 ∧ f r = f r then (1 : ℤ) else 0) = (wt f : ℤ) := by
      unfold wt
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ => by by_cases h : f r = 0 <;> simp [h]
    have h2 : ∑ r : Fin X, (if f r = 0 ∧ f r ≠ 0 then (1 : ℤ) else 0) = 0 := by simp
    change (wt f : ℤ) - 1 + _ < 0
    rw [h1, h2]; omega

private lemma sum_ne_zero_eq_wt {X A : ℕ} [NeZero A] (f : Fin X → Fin A) :
    ∑ r : Fin X, (if f r ≠ 0 then (1 : ℤ) else 0) = (wt f : ℤ) := by
  unfold wt
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by by_cases h : f r = 0 <;> simp [h]

private lemma wt_eq_one_apply_ne_zero {X A : ℕ} [NeZero A] {f : Fin X → Fin A} (h1 : wt f = 1) :
    f (Finset.card_eq_one.mp h1).choose ≠ 0 := by
  have hspec := (Finset.card_eq_one.mp h1).choose_spec
  have hmem : (Finset.card_eq_one.mp h1).choose ∈ ({(Finset.card_eq_one.mp h1).choose} : Finset (Fin X)) :=
    Finset.mem_singleton_self _
  rw [← hspec] at hmem
  exact (Finset.mem_filter.mp hmem).2

lemma cycEll_neg_iff {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X)
    (y : CycY X A) (f : Fin X → Fin A) :
    (cycEll X A y).eval f < 0 ↔ y = ownerY hX f := by
  cases y with
  | inl u0 =>
    cases u0
    have hst : (starAff X A).eval f = (wt f : ℤ) - 1 := by
      unfold starAff IntAffine.eval
      dsimp only
      rw [sum_ne_zero_eq_wt]; ring
    simp only [cycEll, hst, ownerY]
    by_cases h0 : wt f = 0 <;> by_cases h1 : wt f = 1 <;> simp [h0, h1] <;> omega
  | inr hw =>
    rcases hw with ⟨h, hh⟩
    simp only [cycEll]
    by_cases hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ h = cycPair k v
    · simp only [dif_pos hcyc]
      have hspec := hcyc.choose_spec.choose_spec
      set k := hcyc.choose; set v := hcyc.choose_spec.choose
      rw [cycPairAff_eval_lt_zero hX k hspec.1 f]
      constructor
      · intro hf
        rcases hf with rfl | rfl
        · have hw1 : wt (singleStr (cSucc k) v) = 1 := by
            unfold wt
            have : (Finset.univ.filter fun r : Fin X => singleStr (cSucc k) v r ≠ 0) = {cSucc k} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleStr]
              by_cases hr : r = cSucc k <;> simp [hr, hspec.1]
            rw [this, Finset.card_singleton]
          unfold ownerY; simp only [show wt (singleStr (cSucc k) v) ≠ 0 by omega, dite_false, dif_pos hw1]
          have hch := (Finset.card_eq_one.mp hw1).choose_spec
          have hj_eq : (Finset.card_eq_one.mp hw1).choose = cSucc k := by
            have hmem : (Finset.card_eq_one.mp hw1).choose ∈ ({(Finset.card_eq_one.mp hw1).choose} : Finset (Fin X)) :=
              Finset.mem_singleton_self _
            rw [← hch] at hmem
            have hne := (Finset.mem_filter.mp hmem).2
            by_contra hc; exact hne (by dsimp [singleStr]; exact if_neg hc)
          congr 1; apply Subtype.ext; dsimp only; rw [hj_eq, cPred_cSucc]
          have hs : singleStr (cSucc k) v (cSucc k) = v := by simp [singleStr]
          rw [hs, hspec.2]
        · have hw2 : wt (cycPair k v) = 2 := cycPair_wt hX k hspec.1
          unfold ownerY; simp only [show wt (cycPair k v) ≠ 0 by omega,
            show wt (cycPair k v) ≠ 1 by omega, dite_false]
          congr 1; apply Subtype.ext; exact hspec.2
      · intro heq
        unfold ownerY at heq
        by_cases h0 : wt f = 0
        · simp [h0] at heq
        · by_cases h1 : wt f = 1
          · simp only [dif_neg h0, dif_pos h1, Sum.inr.injEq, Subtype.mk.injEq] at heq
            have hj_eq := (Finset.card_eq_one.mp h1).choose_spec
            set j := (Finset.card_eq_one.mp h1).choose
            have hfj : f j ≠ 0 := wt_eq_one_apply_ne_zero h1
            have heq2 : cycPair k v = cycPair (cPred j) (f j) := by rw [← hspec.2, heq]
            obtain ⟨hk, hv⟩ := cycPair_injective hX hspec.1 hfj heq2
            rw [hk, hv, cSucc_cPred]
            left; funext r; simp only [singleStr]
            by_cases hr : r = j
            · simp [hr]
            · simp only [hr, ↓reduceIte]; by_contra hne
              have : r ∈ Finset.univ.filter fun r => f r ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hj_eq, Finset.mem_singleton] at this; exact hr this
          · simp only [dif_neg h0, dif_neg h1, Sum.inr.injEq, Subtype.mk.injEq] at heq
            right; rw [← heq, hspec.2]
    · simp only [dif_neg hcyc]
      rw [cellAff_eval_lt_zero h f]
      constructor
      · rintro rfl; unfold ownerY
        simp only [show wt f ≠ 0 by omega, show wt f ≠ 1 by omega, dite_false]
      · intro heq; unfold ownerY at heq
        by_cases h0 : wt f = 0
        · simp [h0] at heq
        · by_cases h1 : wt f = 1
          · simp only [dif_neg h0, dif_pos h1, Sum.inr.injEq, Subtype.mk.injEq] at heq
            exfalso; apply hcyc
            have hfj : f (Finset.card_eq_one.mp h1).choose ≠ 0 := wt_eq_one_apply_ne_zero h1
            exact ⟨cPred _, f _, hfj, heq⟩
          · simp only [dif_neg h0, dif_neg h1, Sum.inr.injEq, Subtype.mk.injEq] at heq
            exact heq.symm

private lemma cycEll_cycPair {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X)
    (k : Fin X) {v : Fin A} (hv : v ≠ 0) :
    cycEll X A (Sum.inr ⟨cycPair k v, by rw [cycPair_wt hX k hv]⟩) = cycPairAff k v := by
  have hcyc : ∃ k' : Fin X, ∃ v' : Fin A, v' ≠ 0 ∧ cycPair k v = cycPair k' v' := ⟨k, v, hv, rfl⟩
  simp only [cycEll, dif_pos hcyc]
  obtain ⟨hk', hv'⟩ := cycPair_injective hX hcyc.choose_spec.choose_spec.1 hv
    hcyc.choose_spec.choose_spec.2.symm
  exact congr_arg₂ cycPairAff hk' hv'

lemma cycEll_owner_eq_neg_one {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (f : Fin X → Fin A) :
    (cycEll X A (ownerY hX f)).eval f = -1 := by
  unfold ownerY
  by_cases h0 : wt f = 0
  · simp only [dif_pos h0, cycEll, starAff, IntAffine.eval]
    have hs := sum_ne_zero_eq_wt f
    change (-1 : ℤ) + ∑ r : Fin X, (if f r ≠ 0 then (1 : ℤ) else 0) = -1
    rw [hs, h0]; norm_num
  · by_cases h1 : wt f = 1
    · simp only [dif_neg h0, dif_pos h1, cycEll]
      set j := (Finset.card_eq_one.mp h1).choose
      have hj_eq := (Finset.card_eq_one.mp h1).choose_spec
      have hfj : f j ≠ 0 := wt_eq_one_apply_ne_zero h1
      have hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ cycPair (cPred j) (f j) = cycPair k v :=
        ⟨cPred j, f j, hfj, rfl⟩
      simp only [dif_pos hcyc]
      obtain ⟨hk, hv⟩ := cycPair_injective hX hcyc.choose_spec.choose_spec.1 hfj
        hcyc.choose_spec.choose_spec.2.symm
      rw [congr_arg₂ cycPairAff hk hv]
      have hf_eq : f = singleStr j (f j) := by
        funext r; simp only [singleStr]
        by_cases hr : r = j
        · simp [hr]
        · simp only [hr, ↓reduceIte]; by_contra hne
          have : r ∈ Finset.univ.filter fun r => f r ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hj_eq, Finset.mem_singleton] at this; exact hr this
      have h12 : cSucc (cPred j) ≠ cSucc (cSucc (cPred j)) := (cSucc_ne_self hX (cSucc (cPred j))).symm
      unfold IntAffine.eval
      simp_rw [cycPairAff_c1 (cPred j) hfj]
      change (0 : ℤ) + _ = -1
      rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hsum_z : ∑ r ∈ Finset.univ.erase j,
          (if r = cSucc (cPred j) then if f r = f j then (-1 : ℤ) else 0
           else if r = cSucc (cSucc (cPred j)) then if f r ≠ 0 ∧ f r ≠ f j then 1 else 0
           else if f r ≠ 0 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have hr' : r ≠ j := (Finset.mem_erase.mp hr).1
        rw [hf_eq]; simp [singleStr, cSucc_cPred, hr']
      rw [hsum_z, add_zero, cSucc_cPred]; simp
    · simp only [dif_neg h0, dif_neg h1, cycEll]
      by_cases hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ f = cycPair k v
      · simp only [dif_pos hcyc]
        have hspec := hcyc.choose_spec.choose_spec
        set k := hcyc.choose; set v := hcyc.choose_spec.choose
        have h12 : cSucc k ≠ cSucc (cSucc k) := (cSucc_ne_self hX (cSucc k)).symm
        change (cycPairAff k v).eval f = -1
        rw [hspec.2]
        unfold IntAffine.eval
        simp_rw [cycPairAff_c1 k hspec.1]
        change (0 : ℤ) + _ = -1
        rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (cSucc k))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ (cSucc (cSucc k))⟩)]
        simp only [cycPair, pairStr, ↓reduceIte, h12.symm, ne_eq, not_true_eq_false, and_false]
        have hz : (∑ x ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
            if x = cSucc k then if (if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = v then (-1 : ℤ) else 0
            else if x = cSucc (cSucc k) then if ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = 0 ∧ ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = v then 1 else 0
            else if ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = 0 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hm : r ≠ cSucc (cSucc k) := (Finset.mem_erase.mp hr).1
            have hj : r ≠ cSucc k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [hj, hm]
        change (if (if cSucc k = cSucc k then v else if cSucc k = cSucc (cSucc k) then v else 0) = v then (-1 : ℤ) else 0) +
          ((if ¬(if cSucc (cSucc k) = cSucc k then v else if cSucc (cSucc k) = cSucc (cSucc k) then v else 0) = 0 ∧
               ¬(if cSucc (cSucc k) = cSucc k then v else if cSucc (cSucc k) = cSucc (cSucc k) then v else 0) = v then 1 else 0) +
            ∑ x ∈ (Finset.univ.erase (cSucc k)).erase (cSucc (cSucc k)),
              if x = cSucc k then if (if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = v then (-1 : ℤ) else 0
              else if x = cSucc (cSucc k) then if ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = 0 ∧ ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = v then 1 else 0
              else if ¬(if x = cSucc k then v else if x = cSucc (cSucc k) then v else 0) = 0 then 1 else 0) = -1
        rw [hz]; simp [h12.symm]
      · simp only [dif_neg hcyc, cellAff, IntAffine.eval]
        have h1' : ∑ r : Fin X, (if f r ≠ 0 then (-1 : ℤ) else 0) = -(wt f : ℤ) := by
          rw [← sum_ne_zero_eq_wt f, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun r _ => by by_cases hr : f r = 0 <;> simp [hr]
        change ((wt f : ℤ) - 1) + ∑ r : Fin X, (if f r ≠ 0 then (if True then (-1 : ℤ) else 0) else (if f r ≠ 0 then 1 else 0)) = -1
        have hsimp : ∑ r : Fin X, (if f r ≠ 0 then (if True then (-1 : ℤ) else 0) else (if f r ≠ 0 then 1 else 0)) =
            ∑ r : Fin X, (if f r ≠ 0 then (-1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun r _ => by by_cases hr : f r = 0 <;> simp [hr]
        rw [hsimp, h1']; ring

lemma cyc_hc_min {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (f : Fin X → Fin A) :
    (cycC X A).eval f + ∑ y : CycY X A, min ((cycEll X A y).eval f) 0 = 0 := by
  rw [Finset.sum_eq_single (ownerY hX f)]
  · have hev := cycEll_owner_eq_neg_one hX f
    rw [hev]; simp [cycC, IntAffine.eval]
  · intro y _ hy
    have hnn : 0 ≤ (cycEll X A y).eval f := not_lt.mp fun hlt => hy ((cycEll_neg_iff hX y f).mp hlt)
    exact min_eq_right hnn
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cyc_uniq {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (y₀ : CycY X A) (uA : AffineFn X A) (u : CycY X A → AffineFn X A)
    (hu0 : ∀ f, (u y₀).eval f = 0)
    (hties : ∀ y f, (cycEll X A y).eval f = 0 → (u y).eval f = 0)
    (hbase : ∀ f, uA.eval f + ∑ y : CycY X A, (if (cycEll X A y).eval f < 0 then (u y).eval f else 0) = 0) :
    (∀ f, uA.eval f = 0) ∧ (∀ y f, (u y).eval f = 0) := by
  -- Step 1: For every y, u y is a scalar multiple lam y of cycEll y!
  have hprop : ∀ y : CycY X A, ∃ lam : ℝ, ∀ f, (u y).eval f = lam * ((cycEll X A y).eval f : ℝ) := by
    intro y
    cases y with
    | inl u0 =>
      cases u0
      refine ⟨-(u (Sum.inl ())).c₀, fun f => ?_⟩
      have hc1 : ∀ r (a : Fin A), a ≠ 0 → (u (Sum.inl ())).c₁ r a = -(u (Sum.inl ())).c₀ := by
        intro r a ha
        have ht : (cycEll X A (Sum.inl ())).eval (singleStr r a) = 0 := by
          simp only [cycEll, starAff, IntAffine.eval]
          have : ∑ r' : Fin X, (if singleStr r a r' ≠ 0 then (1 : ℤ) else 0) = 1 := by
            rw [Finset.sum_eq_single r]
            · simp [singleStr, ha]
            · intro r' _ hr'; simp [singleStr, hr']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [this]; norm_num
        have h := hties (Sum.inl ()) (singleStr r a) ht
        rw [AffineFn.eval_single] at h; linarith
      simp only [AffineFn.eval, cycEll, starAff, IntAffine.eval, Int.cast_add, Int.cast_neg,
        Int.cast_one, Int.cast_sum, Int.cast_ite, Int.cast_zero]
      have hs : ∑ r : Fin X, (u (Sum.inl ())).c₁ r (f r) =
          -(u (Sum.inl ())).c₀ * ∑ r : Fin X, (if f r ≠ 0 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        by_cases hf : f r = 0
        · simp [hf, (u (Sum.inl ())).hc₀]
        · simp [hf, hc1 r (f r) hf]
      rw [hs]; ring
    | inr hw =>
      rcases hw with ⟨h, hh⟩
      by_cases hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ h = cycPair k v
      · -- Case cyc(k, v): c₀ = 0, s = u(v e_j), lam = -s
        have hspec := hcyc.choose_spec.choose_spec
        set k := hcyc.choose; set v := hcyc.choose_spec.choose
        set j := cSucc k; set m := cSucc (cSucc k)
        have hjm : j ≠ m := (cSucc_ne_self hX j).symm
        have heq_ell : cycEll X A (Sum.inr ⟨h, hh⟩) = cycPairAff k v := by
          simp only [cycEll, dif_pos hcyc]; rfl
        let s : ℝ := (u (Sum.inr ⟨h, hh⟩)).c₁ j v
        refine ⟨-s, fun f => ?_⟩
        have hc0 : (u (Sum.inr ⟨h, hh⟩)).c₀ = 0 := by
          have ht : (cycPairAff k v).eval (fun _ => 0) = 0 := by
            unfold cycPairAff IntAffine.eval; dsimp only; rw [zero_add]
            apply Finset.sum_eq_zero; intro r _
            by_cases h1 : r = j
            · simp [j, h1, hspec.1.symm]
            · by_cases h2 : r = m <;> simp [j, m, h1, h2]
          have := hties (Sum.inr ⟨h, hh⟩) (fun _ => 0) (by rw [heq_ell]; exact ht)
          simpa [AffineFn.eval_zero] using this
        have hcj_other : ∀ w : Fin A, w ≠ v → (u (Sum.inr ⟨h, hh⟩)).c₁ j w = 0 := by
          intro w hw
          by_cases hw0 : w = 0
          · subst hw0; exact (u _).hc₀ j
          · have ht : (cycPairAff k v).eval (singleStr j w) = 0 := by
              unfold cycPairAff IntAffine.eval; dsimp only; rw [zero_add]
              apply Finset.sum_eq_zero; intro r _
              by_cases h1 : r = j
              · subst h1; simp [singleStr, j, hw]
              · by_cases h2 : r = m
                · subst h2; simp [singleStr, m, j, hjm.symm]
                · simp [singleStr, j, m, h1, h2]
            have := hties (Sum.inr ⟨h, hh⟩) (singleStr j w) (by rw [heq_ell]; exact ht)
            rw [AffineFn.eval_single, hc0, zero_add] at this; exact this
        have hcm_v : (u (Sum.inr ⟨h, hh⟩)).c₁ m v = 0 := by
          have ht : (cycPairAff k v).eval (singleStr m v) = 0 := by
            unfold cycPairAff IntAffine.eval; dsimp only; rw [zero_add]
            apply Finset.sum_eq_zero; intro r _
            by_cases h1 : r = j
            · subst h1; simp [singleStr, j, m, hjm, hspec.1.symm]
            · by_cases h2 : r = m
              · subst h2; simp [singleStr, m, j, hjm.symm]
              · simp [singleStr, j, m, h1, h2]
          have := hties (Sum.inr ⟨h, hh⟩) (singleStr m v) (by rw [heq_ell]; exact ht)
          rw [AffineFn.eval_single, hc0, zero_add] at this; exact this
        have hcm_other : ∀ w : Fin A, w ≠ 0 → w ≠ v → (u (Sum.inr ⟨h, hh⟩)).c₁ m w = -s := by
          intro w hw0 hwv
          have ht : (cycPairAff k v).eval (pairStr j m v w) = 0 := by
            unfold IntAffine.eval
            simp_rw [cycPairAff_c1 k hspec.1]
            change (0 : ℤ) + _ = 0
            rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩)]
            simp only [pairStr, j, m, ↓reduceIte, hjm.symm, hw0, hwv, ne_eq, not_false_eq_true, and_self]
            have hz : ∑ r ∈ (Finset.univ.erase j).erase m,
                (if r = cSucc k then if (if r = cSucc k then v else if r = cSucc (cSucc k) then w else 0) = v then (-1 : ℤ) else 0
                 else if r = cSucc (cSucc k) then if (if r = cSucc k then v else if r = cSucc (cSucc k) then w else 0) ≠ 0 ∧ (if r = cSucc k then v else if r = cSucc (cSucc k) then w else 0) ≠ v then 1 else 0
                 else if (if r = cSucc k then v else if r = cSucc (cSucc k) then w else 0) ≠ 0 then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hrm' : r ≠ m := (Finset.mem_erase.mp hr).1
                have hrj' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                simp [j, m, hrj', hrm']
            rw [hz]; norm_num
          have := hties (Sum.inr ⟨h, hh⟩) (pairStr j m v w) (by rw [heq_ell]; exact ht)
          rw [AffineFn.eval_pair _ hjm, hc0, zero_add] at this; linarith
        have hcr : ∀ r : Fin X, r ≠ j → r ≠ m → ∀ w : Fin A, w ≠ 0 →
            (u (Sum.inr ⟨h, hh⟩)).c₁ r w = -s := by
          intro r hrj hrm w hw0
          have ht : (cycPairAff k v).eval (pairStr j r v w) = 0 := by
            unfold IntAffine.eval
            simp_rw [cycPairAff_c1 k hspec.1]
            change (0 : ℤ) + _ = 0
            rw [zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)]
            have hterm_j : (if j = cSucc k then if pairStr j r v w j = v then (-1 : ℤ) else 0
                else if j = cSucc (cSucc k) then if pairStr j r v w j ≠ 0 ∧ pairStr j r v w j ≠ v then 1 else 0
                else if pairStr j r v w j ≠ 0 then 1 else 0) = -1 := by
              simp [pairStr, j]
            have hterm_r : (if r = cSucc k then if pairStr j r v w r = v then (-1 : ℤ) else 0
                else if r = cSucc (cSucc k) then if pairStr j r v w r ≠ 0 ∧ pairStr j r v w r ≠ v then 1 else 0
                else if pairStr j r v w r ≠ 0 then 1 else 0) = 1 := by
              simp [pairStr, j, m, hrj, hrj.symm, hrm, hw0]
            have hz : ∑ r' ∈ (Finset.univ.erase j).erase r,
                (if r' = cSucc k then if pairStr j r v w r' = v then (-1 : ℤ) else 0
                 else if r' = cSucc (cSucc k) then if pairStr j r v w r' ≠ 0 ∧ pairStr j r v w r' ≠ v then 1 else 0
                 else if pairStr j r v w r' ≠ 0 then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun r' hr' => by
                have hrr : r' ≠ r := (Finset.mem_erase.mp hr').1
                have hr'j : r' ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
                have hval : pairStr j r v w r' = 0 := by simp [pairStr, hr'j, hrr]
                by_cases h2 : r' = m
                · have hval' : pairStr (cSucc k) r v w (cSucc (cSucc k)) = 0 := by
                    have : pairStr j r v w m = 0 := h2 ▸ hval
                    exact this
                  simp [h2, j, m, hjm.symm, hval']
                · simp [hval, j, m, h2, hr'j]
            rw [hterm_j, hterm_r, hz]; norm_num
          have := hties (Sum.inr ⟨h, hh⟩) (pairStr j r v w) (by rw [heq_ell]; exact ht)
          rw [AffineFn.eval_pair _ hrj.symm, hc0, zero_add] at this; linarith
        rw [heq_ell]; simp only [AffineFn.eval, hc0, zero_add, cycPairAff, IntAffine.eval,
          Int.cast_zero, Int.cast_sum]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        by_cases h1 : r = j
        · subst h1; by_cases hf : f j = v
          · simp [j, hf, s, hspec.1]
          · simp [j, hf, hcj_other (f j) hf]
        · by_cases h2 : r = m
          · subst h2; by_cases hf0 : f m = 0
            · simp [j, m, hf0, (u _).hc₀, hjm.symm]
            · by_cases hfv : f m = v
              · simp [j, m, hfv, hcm_v, hjm.symm]
              · simp [j, m, hjm.symm, hf0, hfv, hcm_other (f m) hf0 hfv]
          · by_cases hf0 : f r = 0
            · simp [j, m, h1, h2, hf0, (u _).hc₀]
            · simp [j, m, h1, h2, hf0, hcr r h1 h2 (f r) hf0]
      · -- Case cell(h): s = u(h), lam = -s
        have heq_ell : cycEll X A (Sum.inr ⟨h, hh⟩) = cellAff h := by
          simp [cycEll, dif_neg hcyc]
        let s : ℝ := (u (Sum.inr ⟨h, hh⟩)).eval h
        refine ⟨-s, fun f => ?_⟩
        have h_in_self : ∀ r : Fin X, h r ≠ 0 → (u (Sum.inr ⟨h, hh⟩)).c₁ r (h r) = s := by
          intro r hr
          have ht : (cellAff h).eval (Function.update h r 0) = 0 := by
            have hcell_h : (cellAff h).eval h = -1 := by
              unfold cellAff IntAffine.eval; dsimp only
              have hsimp : ∑ r' : Fin X, (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0 else if h r' ≠ 0 then 1 else 0) =
                  ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) :=
                Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']
              rw [hsimp, show ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) = -(wt h : ℤ) from by
                rw [← sum_ne_zero_eq_wt h, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']]
              ring
            unfold cellAff IntAffine.eval at hcell_h ⊢; dsimp only at hcell_h ⊢
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hcell_h ⊢
            have hrest : ∑ r' ∈ Finset.univ.erase r,
                (if h r' ≠ 0 then if Function.update h r 0 r' = h r' then (-1 : ℤ) else 0
                 else if Function.update h r 0 r' ≠ 0 then 1 else 0) =
                ∑ r' ∈ Finset.univ.erase r,
                (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0
                 else if h r' ≠ 0 then 1 else 0) :=
              Finset.sum_congr rfl fun r' hr' => by simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
            rw [hrest]; simp only [Function.update_self, hr, ne_eq, not_false_eq_true, ↓reduceIte,
              show (0 : Fin A) ≠ h r from Ne.symm hr] at hcell_h ⊢
            omega
          have hev := hties (Sum.inr ⟨h, hh⟩) (Function.update h r 0) (by rw [heq_ell]; exact ht)
          rw [AffineFn.eval_update, (u _).hc₀] at hev
          change s - (u (Sum.inr ⟨h, hh⟩)).c₁ r (h r) + 0 = 0 at hev; linarith
        have h_in_other : ∀ r : Fin X, h r ≠ 0 → ∀ w : Fin A, w ≠ h r →
            (u (Sum.inr ⟨h, hh⟩)).c₁ r w = 0 := by
          intro r hr w hw
          by_cases hw0 : w = 0
          · subst hw0; exact (u _).hc₀ r
          · have ht : (cellAff h).eval (Function.update h r w) = 0 := by
              have hcell_h : (cellAff h).eval h = -1 := by
                unfold cellAff IntAffine.eval; dsimp only
                have hsimp : ∑ r' : Fin X, (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0 else if h r' ≠ 0 then 1 else 0) =
                    ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) :=
                  Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']
                rw [hsimp, show ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) = -(wt h : ℤ) from by
                  rw [← sum_ne_zero_eq_wt h, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']]
                ring
              unfold cellAff IntAffine.eval at hcell_h ⊢; dsimp only at hcell_h ⊢
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hcell_h ⊢
              have hrest : ∑ r' ∈ Finset.univ.erase r,
                  (if h r' ≠ 0 then if Function.update h r w r' = h r' then (-1 : ℤ) else 0
                   else if Function.update h r w r' ≠ 0 then 1 else 0) =
                  ∑ r' ∈ Finset.univ.erase r,
                  (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0
                   else if h r' ≠ 0 then 1 else 0) :=
                Finset.sum_congr rfl fun r' hr' => by simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
              rw [hrest]; simp only [Function.update_self, hr, hw, ne_eq, not_false_eq_true, ↓reduceIte] at hcell_h ⊢
              omega
            have hev := hties (Sum.inr ⟨h, hh⟩) (Function.update h r w) (by rw [heq_ell]; exact ht)
            rw [AffineFn.eval_update, h_in_self r hr] at hev
            change s - s + (u (Sum.inr ⟨h, hh⟩)).c₁ r w = 0 at hev; linarith
        have h_out : ∀ r : Fin X, h r = 0 → ∀ w : Fin A, w ≠ 0 →
            (u (Sum.inr ⟨h, hh⟩)).c₁ r w = -s := by
          intro r hr w hw
          have ht : (cellAff h).eval (Function.update h r w) = 0 := by
            have hcell_h : (cellAff h).eval h = -1 := by
              unfold cellAff IntAffine.eval; dsimp only
              have hsimp : ∑ r' : Fin X, (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0 else if h r' ≠ 0 then 1 else 0) =
                  ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) :=
                Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']
              rw [hsimp, show ∑ r' : Fin X, (if h r' ≠ 0 then (-1 : ℤ) else 0) = -(wt h : ℤ) from by
                rw [← sum_ne_zero_eq_wt h, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun r' _ => by by_cases h' : h r' = 0 <;> simp [h']]
              ring
            unfold cellAff IntAffine.eval at hcell_h ⊢; dsimp only at hcell_h ⊢
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hcell_h ⊢
            have hrest : ∑ r' ∈ Finset.univ.erase r,
                (if h r' ≠ 0 then if Function.update h r w r' = h r' then (-1 : ℤ) else 0
                 else if Function.update h r w r' ≠ 0 then 1 else 0) =
                ∑ r' ∈ Finset.univ.erase r,
                (if h r' ≠ 0 then if h r' = h r' then (-1 : ℤ) else 0
                 else if h r' ≠ 0 then 1 else 0) :=
              Finset.sum_congr rfl fun r' hr' => by simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
            rw [hrest]; simp only [Function.update_self, hr, hw, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hcell_h ⊢
            omega
          have hev := hties (Sum.inr ⟨h, hh⟩) (Function.update h r w) (by rw [heq_ell]; exact ht)
          rw [AffineFn.eval_update, hr, (u _).hc₀] at hev
          change s - 0 + (u (Sum.inr ⟨h, hh⟩)).c₁ r w = 0 at hev; linarith
        have hc0 : (u (Sum.inr ⟨h, hh⟩)).c₀ = -s * ((wt h : ℝ) - 1) := by
          have hs_eq : s = (u (Sum.inr ⟨h, hh⟩)).c₀ + ∑ r : Fin X, (u (Sum.inr ⟨h, hh⟩)).c₁ r (h r) := rfl
          have hsum_h : ∑ r : Fin X, (u (Sum.inr ⟨h, hh⟩)).c₁ r (h r) = (wt h : ℝ) * s := by
            have : ∑ r : Fin X, (u (Sum.inr ⟨h, hh⟩)).c₁ r (h r) =
                ∑ r : Fin X, if h r ≠ 0 then s else 0 :=
              Finset.sum_congr rfl fun r _ => by
                by_cases hr : h r = 0
                · simp [hr, (u _).hc₀]
                · simp [hr, h_in_self r hr]
            rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rfl
          rw [hsum_h] at hs_eq; linarith
        rw [heq_ell]; simp only [AffineFn.eval, hc0, cellAff, IntAffine.eval,
          Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_sum]
        rw [mul_add, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro r _
        by_cases hr : h r = 0
        · by_cases hfr : f r = 0
          · simp [hr, hfr, (u _).hc₀]
          · simp [hr, hfr, h_out r hr (f r) hfr]
        · by_cases hfr : f r = h r
          · simp [hr, hfr, h_in_self r hr]
          · simp [hr, hfr, h_in_other r hr (f r) hfr]
  choose lam hlam using hprop
  -- Step 2: hbase gives uA.eval f = lam (ownerY hX f) for ALL f!
  have hmatch : ∀ f : Fin X → Fin A, uA.eval f = lam (ownerY hX f) := by
    intro f
    have h := hbase f
    rw [Finset.sum_eq_single (ownerY hX f)] at h
    · have hneg : (cycEll X A (ownerY hX f)).eval f < 0 := by rw [cycEll_owner_eq_neg_one hX f]; norm_num
      rw [if_pos hneg, hlam, cycEll_owner_eq_neg_one hX f] at h
      push_cast at h; linarith
    · intro y _ hy
      have hnn : ¬((cycEll X A y).eval f < 0) := fun hlt => hy ((cycEll_neg_iff hX y f).mp hlt)
      simp [hnn]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Step 3: For every r : Fin X and v ≠ 0, uA.c₁ r v = 0 because ownerY (cycPair k v) = ownerY (singleStr j v)!
  have huA_c1 : ∀ r (v : Fin A), uA.c₁ r v = 0 := by
    intro r v
    by_cases hv : v = 0
    · subst hv; exact uA.hc₀ r
    · let k : Fin X := cPred (cPred r)
      let j : Fin X := cSucc k
      have hm : cSucc (cSucc k) = r := by simp [j, k, cSucc_cPred]
      have hjm : j ≠ r := by rw [← hm]; exact (cSucc_ne_self hX j).symm
      have hown1 : ownerY hX (singleStr j v) = Sum.inr ⟨cycPair k v, by rw [cycPair_wt hX k hv]⟩ := by
        symm; apply (cycEll_neg_iff hX (Sum.inr ⟨cycPair k v, by rw [cycPair_wt hX k hv]⟩) (singleStr j v)).mp
        rw [cycEll_cycPair hX k hv, cycPairAff_eval_lt_zero hX k hv]
        exact Or.inl rfl
      have hown2 : ownerY hX (cycPair k v) = Sum.inr ⟨cycPair k v, by rw [cycPair_wt hX k hv]⟩ := by
        symm; apply (cycEll_neg_iff hX (Sum.inr ⟨cycPair k v, by rw [cycPair_wt hX k hv]⟩) (cycPair k v)).mp
        rw [cycEll_cycPair hX k hv, cycPairAff_eval_lt_zero hX k hv]
        exact Or.inr rfl
      have heq : uA.eval (cycPair k v) = uA.eval (singleStr j v) := by
        rw [hmatch, hmatch, hown1, hown2]
      have hcp : cycPair k v = pairStr j r v v := by simp [cycPair, j, hm]
      rw [hcp, AffineFn.eval_pair _ hjm, AffineFn.eval_single] at heq
      linarith
  have huA_const : ∀ f, uA.eval f = uA.c₀ := fun f => by
    simp [AffineFn.eval, huA_c1]
  -- Step 4: lam y₀ = 0, and ownerY is surjective, so uA.c₀ = 0 and lam y = 0 for all y!
  have hsurj : ∀ y : CycY X A, ∃ f : Fin X → Fin A, ownerY hX f = y := by
    intro y; cases y with
    | inl u0 =>
      cases u0; refine ⟨fun _ => 0, ?_⟩
      symm; exact (cycEll_neg_iff hX (Sum.inl ()) (fun _ => 0)).mp (by
        simp [cycEll, starAff, IntAffine.eval])
    | inr hw =>
      rcases hw with ⟨h, hh⟩; refine ⟨h, ?_⟩
      symm; exact (cycEll_neg_iff hX (Sum.inr ⟨h, hh⟩) h).mp (by
        simp only [cycEll]
        by_cases hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ h = cycPair k v
        · simp only [dif_pos hcyc]
          have hspec := hcyc.choose_spec.choose_spec
          rw [cycPairAff_eval_lt_zero hX _ hspec.1]; exact Or.inr hspec.2
        · simp only [dif_neg hcyc]; exact (cellAff_eval_lt_zero h h).mpr rfl)
  have hlam0 : ∀ y : CycY X A, lam y = 0 := by
    intro y
    obtain ⟨f₀, hf₀⟩ := hsurj y₀
    have h0_eval := hu0 f₀
    have hev0 : (cycEll X A y₀).eval f₀ = -1 := by
      rw [← hf₀]; exact cycEll_owner_eq_neg_one hX f₀
    rw [hlam, hev0] at h0_eval
    have hlamy0 : lam y₀ = 0 := by push_cast at h0_eval; linarith
    have hc0 : uA.c₀ = 0 := by rw [← huA_const f₀, hmatch f₀, hf₀, hlamy0]
    obtain ⟨f, hf⟩ := hsurj y
    rw [← hf, ← hmatch f, huA_const f, hc0]
  have hc0 : uA.c₀ = 0 := by
    obtain ⟨f₀, hf₀⟩ := hsurj y₀
    rw [← huA_const f₀, hmatch f₀, hf₀, hlam0]
  exact ⟨fun f => by rw [huA_const f, hc0], fun y f => by rw [hlam, hlam0, zero_mul]⟩

lemma sharp_cyc (X A B : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ,
      IsQuantumBehavior X A B p ∧
      ¬ IsLocalOn X A B Finset.univ p ∧
      ∀ y₀ : Fin (bellK X A), IsLocalOn X A B (Finset.univ.erase y₀) p := by
  haveI : NeZero X := ⟨by omega⟩
  haveI : NeZero A := ⟨by omega⟩
  haveI : NeZero B := ⟨by omega⟩
  let a0 : Fin A := ⟨0, by omega⟩; let a1 : Fin A := ⟨1, by omega⟩
  let b1 : Fin B := ⟨1, by omega⟩
  let x0 : Fin X := ⟨0, by omega⟩; let x1 : Fin X := ⟨1, by omega⟩
  let xLast : Fin X := ⟨X - 1, by omega⟩
  have h01a : a0 ≠ a1 := fun h => by have := congr_arg Fin.val h; simp [a0, a1] at this
  have ha1_ne0 : a1 ≠ 0 := h01a.symm
  let yS : CycY X A := Sum.inl ()
  let yC : CycY X A := Sum.inr ⟨cycPair x0 a1, by rw [cycPair_wt hX x0 ha1_ne0]⟩
  let yD : CycY X A := Sum.inr ⟨cycPair xLast a1, by rw [cycPair_wt hX xLast ha1_ne0]⟩
  have hySC : yS ≠ yC := Sum.inl_ne_inr
  have hySD : yS ≠ yD := Sum.inl_ne_inr
  have hx0_ne_last : x0 ≠ xLast := fun h => by have := congr_arg Fin.val h; simp [x0, xLast] at this; omega
  have hyCD : yC ≠ yD := by
    intro h
    have heq := congr_arg Subtype.val (Sum.inr.inj h)
    exact hx0_ne_last (cycPair_injective hX ha1_ne0 ha1_ne0 heq).1
  let detB : CycY X A → Bool := fun y => decide (y = yD)
  let q := ratBellQ (X := X) (A := A) (B := B) 1 yS yC detB
  obtain ⟨hq_bin, hq_nsA, hq_nsB, hq_tot⟩ := ratBellQ_ns (X := X) (by omega) hA hB 1 yS yC hySC detB
  have hq_viol : bellScoreWith (by omega : 1 < B) yS (cycEll X A) (cycC X A) q < 0 := by
    have heval_yC : cycEll X A yC = cycPairAff x0 a1 := cycEll_cycPair hX x0 ha1_ne0
    have heval_yD : cycEll X A yD = cycPairAff xLast a1 := cycEll_cycPair hX xLast ha1_ne0
    have hq_zero_xge2 : ∀ x : Fin X, 2 ≤ x.val → ∀ y a, a ≠ 0 → q x y a b1 = 0 := by
      intro x hx y a ha
      have h0 : x.val ≠ 0 := by omega
      have h1 : x.val ≠ 1 := by omega
      have hlt : ¬(x.val < 2) := by omega
      have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp [q, ratBellQ, h0, h1, hlt, ha0]
    have hq_zero_age2 : ∀ x y (a : Fin A), 2 ≤ a.val → q x y a b1 = 0 := by
      intro x y a ha
      have h0 : a.val ≠ 0 := by omega
      have h1 : a.val ≠ 1 := by omega
      have hlt : ¬(a.val < 2) := by omega
      simp [q, ratBellQ, h0, h1, hlt]
    have hq_b1_S : ∑ a : Fin A, q 0 yS a b1 = 1 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01a.symm, Finset.mem_univ a1⟩)]
      have hz : ∑ a ∈ (Finset.univ.erase a0).erase a1, q 0 yS a b1 = 0 :=
        Finset.sum_eq_zero fun a ha => hq_zero_age2 0 yS a (by
          have h1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have h0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          omega)
      rw [hz, add_zero]; simp [q, ratBellQ, a0, a1, b1]; norm_num
    have hq_val : bellScoreWith (by omega : 1 < B) yS (cycEll X A) (cycC X A) q = -1 / 5 := by
      unfold bellScoreWith
      have ht1 : ((cycC X A).c₀ : ℝ) = 1 := by simp [cycC]
      have ht2 : ∑ x : Fin X, ∑ a : Fin A, ((cycC X A).c₁ x a : ℝ) * ∑ b : Fin B, q x yS a b = 0 := by
        simp [cycC]
      have ht3 : ∑ y : CycY X A, ((cycEll X A y).c₀ : ℝ) * ∑ a : Fin A, q 0 y a b1 = -1 / 2 := by
        rw [Finset.sum_eq_single yS]
        · simp [cycEll, starAff, yS, hq_b1_S]; norm_num
        · intro y _ hy
          have hc0 : (cycEll X A y).c₀ = 0 ∨ y ≠ yS := Or.inr hy
          cases y with
          | inl u0 => cases u0; exact absurd rfl hy
          | inr hw =>
            rcases hw with ⟨h, hh⟩
            by_cases hcyc : ∃ k : Fin X, ∃ v : Fin A, v ≠ 0 ∧ h = cycPair k v
            · simp [cycEll, dif_pos hcyc, cycPairAff]
            · -- For cell(h), q 0 y a b1 = 0 for all a since y ≠ yS, y ≠ yC, y ≠ yD!
              have hneC : (Sum.inr ⟨h, hh⟩ : CycY X A) ≠ yC := by
                intro heq; apply hcyc
                exact ⟨x0, a1, ha1_ne0, congr_arg Subtype.val (Sum.inr.inj heq)⟩
              have hneD : (Sum.inr ⟨h, hh⟩ : CycY X A) ≠ yD := by
                intro heq; apply hcyc
                exact ⟨xLast, a1, ha1_ne0, congr_arg Subtype.val (Sum.inr.inj heq)⟩
              have hz : ∑ a : Fin A, q 0 (Sum.inr ⟨h, hh⟩) a b1 = 0 :=
                Finset.sum_eq_zero fun a _ => by simp [q, ratBellQ, Sum.inr_ne_inl, hneC, detB, hneD, b1]
              rw [hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have ht4 : ∑ y : CycY X A, ∑ x : Fin X, ∑ a : Fin A, ((cycEll X A y).c₁ x a : ℝ) * q x y a b1 =
          -7 / 10 := by
        have hS4 : ∑ x : Fin X, ∑ a : Fin A, ((cycEll X A yS).c₁ x a : ℝ) * q x yS a b1 = 3 / 20 := by
          have h01x : x0 ≠ x1 := fun h => by have := congr_arg Fin.val h; simp [x0, x1] at this
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01x.symm, Finset.mem_univ x1⟩)]
          have hzr : ∑ x ∈ (Finset.univ.erase x0).erase x1,
              ∑ a : Fin A, ((cycEll X A yS).c₁ x a : ℝ) * q x yS a b1 = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a _ => by
              by_cases ha : a = 0
              · simp [ha, cycEll, starAff, yS]
              · have h1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                rw [hq_zero_xge2 x (by omega) yS a ha, mul_zero]
          rw [hzr, add_zero]
          have hxa : ∀ x : Fin X, x.val = 0 ∨ x.val = 1 →
              ∑ a : Fin A, ((cycEll X A yS).c₁ x a : ℝ) * q x yS a b1 = 3 / 40 := by
            intro x hx
            rw [Finset.sum_eq_single a1]
            · rcases hx with hx | hx <;> simp [cycEll, starAff, yS, a1, q, ratBellQ, b1, hx] <;> norm_num
            · intro a _ ha
              by_cases ha0 : a = 0
              · simp [ha0, cycEll, starAff, yS]
              · have : 2 ≤ a.val := by
                  have h1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
                  have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hq_zero_age2 x yS a this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hxa x0 (Or.inl rfl), hxa x1 (Or.inr rfl)]; norm_num
        have hC4 : ∑ x : Fin X, ∑ a : Fin A, ((cycEll X A yC).c₁ x a : ℝ) * q x yC a b1 = -14 / 40 := by
          have hs0 : cSucc x0 = x1 := by ext; simp [cSucc, x0, x1]; exact Nat.mod_eq_of_lt (by omega)
          have hs1 : cSucc (cSucc x0) = ⟨2, by omega⟩ := by rw [hs0]; ext; simp [cSucc, x1]; exact Nat.mod_eq_of_lt (by omega)
          have h01x : x0 ≠ x1 := fun h => by have := congr_arg Fin.val h; simp [x0, x1] at this
          rw [heval_yC, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01x.symm, Finset.mem_univ x1⟩)]
          have hzr : ∑ x ∈ (Finset.univ.erase x0).erase x1,
              ∑ a : Fin A, ((cycPairAff x0 a1).c₁ x a : ℝ) * q x yC a b1 = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a _ => by
              by_cases ha : a = 0
              · simp [ha, (cycPairAff x0 a1).hc₀]
              · have h1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                rw [hq_zero_xge2 x (by omega) yC a ha, mul_zero]
          rw [hzr, add_zero]
          have hterm0 : ∑ a : Fin A, ((cycPairAff x0 a1).c₁ x0 a : ℝ) * q x0 yC a b1 = 3 / 40 := by
            rw [Finset.sum_eq_single a1]
            · have h0ne1 : x0 ≠ x1 := h01x
              have h0ne2 : x0 ≠ ⟨2, by omega⟩ := fun h => by have := congr_arg Fin.val h; simp [x0] at this
              have hc1 : (cycPairAff x0 a1).c₁ x0 a1 = 1 := by
                have hs2 : cSucc x1 = ⟨2, by omega⟩ := by rw [← hs0]; exact hs1
                rw [cycPairAff_c1 x0 ha1_ne0, if_neg (by rw [hs0]; exact h0ne1),
                    if_neg (by rw [hs1]; exact h0ne2), if_pos ha1_ne0]
              rw [hc1]; simp [a1, q, ratBellQ, hySC.symm, b1, x0]
            · intro a _ ha
              by_cases ha0 : a = 0
              · simp [ha0, (cycPairAff x0 a1).hc₀]
              · have : 2 ≤ a.val := by
                  have h1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
                  have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hq_zero_age2 x0 yC a this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hterm1 : ∑ a : Fin A, ((cycPairAff x0 a1).c₁ x1 a : ℝ) * q x1 yC a b1 = -17 / 40 := by
            rw [Finset.sum_eq_single a1]
            · simp [cycPairAff, hs0, a1, q, ratBellQ, hySC.symm, b1, x1]; norm_num
            · intro a _ ha
              by_cases ha0 : a = 0
              · simp [ha0, (cycPairAff x0 a1).hc₀]
              · have : 2 ≤ a.val := by
                  have h1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
                  have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hq_zero_age2 x1 yC a this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hterm0, hterm1]; norm_num
        have hD4 : ∑ x : Fin X, ∑ a : Fin A, ((cycEll X A yD).c₁ x a : ℝ) * q x yD a b1 = -1 / 2 := by
          have hs0 : cSucc xLast = x0 := by ext; simp [cSucc, xLast, x0, show X - 1 + 1 = X by omega]
          have hs1 : cSucc (cSucc xLast) = x1 := by rw [hs0]; ext; simp [cSucc, x0, x1]; exact Nat.mod_eq_of_lt (by omega)
          have h01x : x0 ≠ x1 := fun h => by have := congr_arg Fin.val h; simp [x0, x1] at this
          rw [heval_yD, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01x.symm, Finset.mem_univ x1⟩)]
          have hzr : ∑ x ∈ (Finset.univ.erase x0).erase x1,
              ∑ a : Fin A, ((cycPairAff xLast a1).c₁ x a : ℝ) * q x yD a b1 = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a _ => by
              by_cases ha : a = 0
              · simp [ha, (cycPairAff xLast a1).hc₀]
              · have h1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have h0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
                rw [hq_zero_xge2 x (by omega) yD a ha, mul_zero]
          rw [hzr, add_zero]
          have hterm0 : ∑ a : Fin A, ((cycPairAff xLast a1).c₁ x0 a : ℝ) * q x0 yD a b1 = -1 / 2 := by
            rw [Finset.sum_eq_single a1]
            · simp [cycPairAff, hs0, a1, q, ratBellQ, hySD.symm, hyCD.symm, detB, b1, x0]; norm_num
            · intro a _ ha
              by_cases ha0 : a = 0
              · simp [ha0, (cycPairAff xLast a1).hc₀]
              · have : 2 ≤ a.val := by
                  have h1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
                  have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hq_zero_age2 x0 yD a this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hterm1 : ∑ a : Fin A, ((cycPairAff xLast a1).c₁ x1 a : ℝ) * q x1 yD a b1 = 0 := by
            rw [Finset.sum_eq_single a1]
            · have hc1 : (cycPairAff xLast a1).c₁ x1 a1 = 0 := by
                unfold cycPairAff; dsimp only
                rw [hs0, show cSucc x0 = x1 from by ext; simp [cSucc, x0, x1]; exact Nat.mod_eq_of_lt (by omega)]
                rw [if_neg h01x.symm, if_pos rfl]; simp
              rw [hc1]; simp
            · intro a _ ha
              by_cases ha0 : a = 0
              · simp [ha0, (cycPairAff xLast a1).hc₀]
              · have : 2 ≤ a.val := by
                  have h1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
                  have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hq_zero_age2 x1 yD a this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hterm0, hterm1, add_zero]
        have hrest : ∑ y ∈ ((Finset.univ.erase yS).erase yC).erase yD,
            ∑ x : Fin X, ∑ a : Fin A, ((cycEll X A y).c₁ x a : ℝ) * q x y a b1 = 0 :=
          Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => by
            have hneD : y ≠ yD := (Finset.mem_erase.mp hy).1
            have hneC : y ≠ yC := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            have hneS : y ≠ yS := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
            simp [q, ratBellQ, hneS, hneC, detB, hneD, b1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yS)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hySC.symm, Finset.mem_univ yC⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyCD.symm, Finset.mem_erase.mpr ⟨hySD.symm, Finset.mem_univ yD⟩⟩)]
        rw [hS4, hC4, hD4, hrest]; norm_num
      dsimp only; rw [ht1, ht2, ht3, ht4]; norm_num
    linarith
  obtain ⟨p, hp_q, hp_nl, hp_loc⟩ := sharp_from_facet (by omega : 1 < B) yS (cycEll X A) (cycC X A)
    (cyc_hc_min hX) (cyc_uniq hX hA) q (ratBellQ_quantum hA hB (Or.inl rfl) hySC detB)
    hq_bin hq_nsA hq_nsB hq_tot hq_viol
  let e : CycY X A ≃ Fin (bellK X A) := Fintype.equivFinOfCardEq (cycY_card X A hX hA)
  refine ⟨fun x y a b => p x (e.symm y) a b, ?_, ?_, ?_⟩
  · obtain ⟨dA, dB, hdA, hdB, ρ, M, N, hρ, htr, hM, hMs, hN, hNs, hP⟩ := hp_q
    exact ⟨dA, dB, hdA, hdB, ρ, M, fun y b => N (e.symm y) b, hρ, htr, hM, hMs,
      fun y b => hN (e.symm y) b, fun y => hNs (e.symm y), fun x y a b => hP x (e.symm y) a b⟩
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    apply hp_nl
    let eU : ↥(Finset.univ : Finset (Fin (bellK X A))) ≃ CycY X A :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans e.symm
    let eG : (CycY X A → Fin B) ≃ (↥(Finset.univ : Finset (Fin (bellK X A))) → Fin B) :=
      Equiv.arrowCongr eU.symm (Equiv.refl _)
    refine ⟨fun f g => w f (eG g), fun f g => hw_nn f (eG g), ?_, ?_⟩
    · rw [← hw_sum]; apply Finset.sum_congr rfl; intro f _; exact eG.sum_comp (w f)
    · intro x y a b
      have := hw_eq x ⟨e y, Finset.mem_univ _⟩ a b; simp only [Equiv.symm_apply_apply] at this
      rw [this]; apply Finset.sum_congr rfl; intro f _
      have hg_eq : ∀ g : CycY X A → Fin B, g y = eG g ⟨e y, Finset.mem_univ _⟩ := fun _ => by
        simp [eG, eU]
      dsimp only; simp_rw [hg_eq]
      symm; exact eG.sum_comp (fun g => if f x = a ∧ g ⟨e y, Finset.mem_univ _⟩ = b then w f g else 0)
  · intro y₀
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hp_loc (e.symm y₀)
    let S₁ : Finset (CycY X A) := Finset.univ.erase (e.symm y₀)
    let S₂ : Finset (Fin (bellK X A)) := Finset.univ.erase y₀
    let eS : S₁ ≃ S₂ :=
      { toFun := fun y => ⟨e y.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (e.injective (by simpa using h)), Finset.mem_univ _⟩⟩
        invFun := fun y => ⟨e.symm y.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (by simpa using congr_arg e h), Finset.mem_univ _⟩⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    let eG : (S₂ → Fin B) ≃ (S₁ → Fin B) := Equiv.arrowCongr eS.symm (Equiv.refl _)
    refine ⟨fun f g => w f (eG g), fun f g => hw_nn f (eG g), ?_, ?_⟩
    · rw [← hw_sum]; apply Finset.sum_congr rfl; intro f _; exact eG.sum_comp (w f)
    · intro x y a b
      have := hw_eq x (eS.symm y) a b
      have heq_y : p x (e.symm y.1) a b = p x (eS.symm y).1 a b := rfl
      dsimp only; rw [heq_y, this]; apply Finset.sum_congr rfl; intro f _
      have hg_eq : ∀ g : S₂ → Fin B, g y = eG g (eS.symm y) := fun _ => by simp [eG, eS]
      simp_rw [hg_eq]
      symm; exact eG.sum_comp (fun g => if f x = a ∧ g (eS.symm y) = b then w f g else 0)

end OMA.Physics.sharp_quantum_bell_setting_bound

open OMA.Physics.sharp_quantum_bell_setting_bound in
theorem OMA.solution : type_of% @OMA.S_sharp_quantum_bell_setting_bound.main := by
  intro X A B hX hA hB
  by_cases h2 : X = 2
  · subst h2; exact sharp_grid A B hA hB
  · exact sharp_cyc X A B (by omega) hA hB
