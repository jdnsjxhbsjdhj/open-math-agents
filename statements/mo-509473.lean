import Mathlib

/-!
# The Classifying Simplicial Set `BG` Is a Combinatorial `K(G, 1)` Kan Complex

Source: https://mathoverflow.net/questions/509473

In MathOverflow question 509473, the author recalls that for a discrete group `G`,
one defines the simplicial set `X_•` with `X_n = G^n` whose simplicial homotopy
groups are easily computed directly, giving a `K(G, 1)` space.

This statement formalizes that construction and complete combinatorial `K(G, 1)`
computation for every group `G : Type u`:
1. The bar/classifying simplicial set `barSSet G : SimplexCategoryᵒᵖ ⥤ Type u`
   (realized canonically as normalized functions `{ f : Fin (n + 1) → G // f 0 = 1 }`)
   is levelwise in explicit bijection `barEquiv n : BG_n ≃ (Fin n → G)` with `G^n`
   via `f ↦ (k ↦ (f k)⁻¹ * f (k + 1))`.
2. Under `barEquiv`, the simplicial face and degeneracy maps match the exact
   bar-construction formulas:
   - `d_0 (g_0, …, g_{n-1}) = (g_1, …, g_{n-1})`,
   - `d_i (g_0, …, g_{n-1}) = (g_0, …, g_{i-1} g_i, …, g_{n-1})` for `0 < i < n`,
   - `d_n (g_0, …, g_{n-1}) = (g_0, …, g_{n-2})`,
   - `s_i (g_0, …, g_{n-1}) = (g_0, …, g_{i-1}, 1, g_i, …, g_{n-1})` for `0 ≤ i ≤ n`.
3. `BG` is a Kan complex with **unique** fillers for every horn `Λ^n_k` of
   dimension `n ≥ 2` (and fillers exist for `n = 1` as well, since `BG_0` is a
   singleton).
4. Its combinatorial simplicial homotopy groups satisfy:
   - `BG_0` is a singleton (hence `π_0(BG)` is trivial),
   - `π_1(BG, *)` (with Kan's simplicial homotopy relation and multiplication via
     `Λ^2_1`-fillers) is canonically isomorphic as a group to `G`,
   - for every `n ≥ 2`, the simplicial sphere set `{ x ∈ BG_n | ∀ i, d_i x = * }`
     is a singleton (hence `π_n(BG, *)` is trivial for all `n ≥ 2`).

What is not stated: the geometric realization isomorphism `π_n(X_•, v) ≅ π_n(|X_•|, |v|)`
and the topological classifying space `BG` for non-discrete topological groups.

Credit: @yhay81
-/

namespace OMA.S_mo_509473

open CategoryTheory

universe u

/-- Normalized `n`-simplices `{ f : Fin (n + 1) → G // f 0 = 1 }` of `BG`. -/
def BarObj (G : Type u) [Group G] (n : ℕ) : Type u :=
  { f : Fin (n + 1) → G // f 0 = 1 }

/-- Pullback of a normalized `n`-simplex along a monotone map `α : Fin (m + 1) →o Fin (n + 1)`. -/
def barMap {G : Type u} [Group G] {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (f : BarObj G n) : BarObj G m :=
  ⟨fun k => (f.1 (α 0))⁻¹ * f.1 (α k), by simp⟩

/-- The classifying simplicial set `BG` as a functor `SimplexCategoryᵒᵖ ⥤ Type u`. -/
def barSSet (G : Type u) [Group G] : SimplexCategoryᵒᵖ ⥤ Type u where
  obj n := BarObj G n.unop.len
  map φ := TypeCat.ofHom (fun f => barMap φ.unop.toOrderHom f)
  map_id n := by
    ext f
    apply Subtype.ext
    funext k
    change (f.1 0)⁻¹ * f.1 k = f.1 k
    rw [f.2, inv_one, one_mul]
  map_comp φ ψ := by
    ext f
    apply Subtype.ext
    funext k
    change (f.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom 0)))⁻¹ *
        f.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom k)) =
      ((f.1 (φ.unop.toOrderHom 0))⁻¹ * f.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom 0)))⁻¹ *
        ((f.1 (φ.unop.toOrderHom 0))⁻¹ * f.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom k)))
    simp [mul_assoc]

/-- The `i`-th face map `d_i : BG_{n+1} → BG_n`. -/
def barFace {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 2)) (f : BarObj G (n + 1)) :
    BarObj G n :=
  barMap ⟨i.succAbove, fun _ _ h => i.strictMono_succAbove.monotone h⟩ f

/-- The `i`-th degeneracy map `s_i : BG_n → BG_{n+1}`. -/
def barDegen {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 1)) (f : BarObj G n) :
    BarObj G (n + 1) :=
  barMap ⟨i.predAbove, fun a b h => by
    by_cases h1 : a ≤ i.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ h1]
      by_cases h2 : b ≤ i.castSucc
      · rw [Fin.predAbove_of_le_castSucc _ _ h2]; exact h
      · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h2)]
        have h2' := lt_of_not_ge h2
        simp only [Fin.le_def] at h1 h ⊢
        simp only [Fin.lt_def] at h2'
        have h1n : a.1 ≤ i.1 := h1
        have h2n : i.1 < b.1 := h2'
        have hlv : (a.castPred (by intro he; have := congrArg Fin.val he; simp only [Fin.val_last] at this; have := i.2; omega)).1 = a.1 := rfl
        have hrv : (b.pred (by intro he; have := congrArg Fin.val he; simp only [Fin.val_zero] at this; omega)).1 = b.1 - 1 := rfl
        rw [hlv, hrv]
        omega
    · have h1' := lt_of_not_ge h1
      have h2' : i.castSucc < b := lt_of_lt_of_le h1' h
      rw [Fin.predAbove_of_castSucc_lt _ _ h1', Fin.predAbove_of_castSucc_lt _ _ h2']
      simp only [Fin.le_def] at h ⊢; simp only [Fin.val_pred]; omega⟩ f

/-- Prefix product `g_0 * g_1 * ... * g_{k-1}` on `k : ℕ`. -/
def prefixProdAux {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) : ℕ → G
  | 0 => 1
  | k + 1 => if h : k < n then prefixProdAux g k * g ⟨k, h⟩ else prefixProdAux g k

/-- Convert a tuple `(g_0, …, g_{n-1}) : Fin n → G` to its prefix-product function. -/
def prefixProd {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) (k : Fin (n + 1)) : G :=
  prefixProdAux g k.1

/-- Equivalence `BG_n ≃ (Fin n → G)` sending `f` to `(k ↦ (f k)⁻¹ * f (k + 1))`. -/
def barEquiv (G : Type u) [Group G] (n : ℕ) : BarObj G n ≃ (Fin n → G) where
  toFun f k := (f.1 k.castSucc)⁻¹ * f.1 k.succ
  invFun g := ⟨prefixProd g, rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨k, hk⟩
    induction k with
    | zero => exact f.2.symm
    | succ k ih =>
      have hkn : k < n := by omega
      have hk' : k < n + 1 := by omega
      show prefixProdAux (fun j : Fin n => (f.1 j.castSucc)⁻¹ * f.1 j.succ) (k + 1) = f.1 ⟨k + 1, hk⟩
      dsimp only [prefixProdAux]
      rw [dif_pos hkn]
      change prefixProd (fun j : Fin n => (f.1 j.castSucc)⁻¹ * f.1 j.succ) ⟨k, hk'⟩ *
        ((f.1 ⟨k, hk'⟩)⁻¹ * f.1 ⟨k + 1, hk⟩) = f.1 ⟨k + 1, hk⟩
      have hih : prefixProd (fun j : Fin n => (f.1 j.castSucc)⁻¹ * f.1 j.succ) ⟨k, hk'⟩ = f.1 ⟨k, hk'⟩ := ih hk'
      rw [hih]
      simp
  right_inv g := by
    funext ⟨k, hk⟩
    show (prefixProdAux g k)⁻¹ * prefixProdAux g (k + 1) = g ⟨k, hk⟩
    dsimp only [prefixProdAux]
    rw [dif_pos hk]
    simp

/-- The basepoint (unique degenerate `n`-simplex) in `BG_n`. -/
def barBase (G : Type u) [Group G] (n : ℕ) : BarObj G n :=
  ⟨fun _ => 1, rfl⟩

/-- Predicate asserting that `x` is a horn `Λ^{n+1}_k` in `BG`. -/
def IsBarHorn {G : Type u} [Group G] {n : ℕ} (k : Fin (n + 2))
    (faces : ∀ i : Fin (n + 2), i ≠ k → BarObj G n) : Prop :=
  ∀ (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (hij : i < j),
    match n with
    | 0 => True
    | m + 1 =>
      barFace ⟨i.1, by have := j.2; omega⟩ (faces j hj) =
      barFace ⟨j.1 - 1, by have := j.2; omega⟩ (faces i hi)

/-- Simplicial `n`-sphere `{ x ∈ BG_n | ∀ i, d_i x = * }`. -/
def BarSphere (G : Type u) [Group G] (n : ℕ) : Type u :=
  { x : BarObj G (n + 1) // ∀ i : Fin (n + 2), barFace i x = barBase G n }

/-- Combinatorial simplicial homotopy relation on `BG_1` (loops based at `*`). -/
def LoopHomotopic {G : Type u} [Group G] (x y : BarObj G 1) : Prop :=
  ∃ σ : BarObj G 2, barFace 2 σ = x ∧ barFace 1 σ = y ∧ barFace 0 σ = barBase G 1

/-- Simplicial multiplication on `BG_1` induced by `Λ^2_1`-fillers. -/
def LoopMulSpec {G : Type u} [Group G] (x y z : BarObj G 1) : Prop :=
  ∃ σ : BarObj G 2, barFace 2 σ = x ∧ barFace 0 σ = y ∧ barFace 1 σ = z

theorem main : ∀ (G : Type u) [Group G], (∀ (n : ℕ) (g : Fin (n + 1) → G) (j : Fin n), barEquiv G n (barFace 0 ((barEquiv G (n + 1)).symm g)) j = g j.succ) ∧ (∀ (n : ℕ) (g : Fin (n + 1) → G) (j : Fin n), barEquiv G n (barFace (Fin.last (n + 1)) ((barEquiv G (n + 1)).symm g)) j = g j.castSucc) ∧ (∀ (n : ℕ) (i : Fin (n + 2)) (g : Fin (n + 1) → G) (j : Fin n), 0 < i.1 → i.1 < n + 1 → barEquiv G n (barFace i ((barEquiv G (n + 1)).symm g)) j = if j.1 + 1 < i.1 then g ⟨j.1, by have := j.2; omega⟩ else if j.1 + 1 = i.1 then g ⟨j.1, by have := j.2; omega⟩ * g ⟨j.1 + 1, by have := j.2; omega⟩ else g ⟨j.1 + 1, by have := j.2; omega⟩) ∧ (∀ (n : ℕ) (i : Fin (n + 1)) (g : Fin n → G) (j : Fin (n + 1)), barEquiv G (n + 1) (barDegen i ((barEquiv G n).symm g)) j = if h1 : j.1 < i.1 then g ⟨j.1, by have := i.2; omega⟩ else if h2 : j.1 = i.1 then 1 else g ⟨j.1 - 1, by have := j.2; omega⟩) ∧ (∀ x y : BarObj G 0, x = y) ∧ (∀ (n : ℕ) (k : Fin (n + 2)) (faces : ∀ i : Fin (n + 2), i ≠ k → BarObj G n), 1 ≤ n → IsBarHorn k faces → ∃! σ : BarObj G (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k), barFace i σ = faces i hi) ∧ (∃ e : BarObj G 1 ≃ G, (∀ x y : BarObj G 1, LoopHomotopic x y ↔ x = y) ∧ (∀ x y z : BarObj G 1, LoopMulSpec x y z ↔ e z = e x * e y) ∧ e (barBase G 1) = 1) ∧ (∀ n : ℕ, 1 ≤ n → ∀ x y : BarSphere G n, x = y) := by sorry

end OMA.S_mo_509473
