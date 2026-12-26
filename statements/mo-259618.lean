import Mathlib

/-!
# Products and the last non-degenerate page of a Hodge to de Rham spectral sequence

Source: https://mathoverflow.net/questions/259618

The post asks whether, over a field of characteristic p > 0, for every n there is a smooth proper
variety whose Hodge to de Rham spectral sequence has a nonzero differential on the n-th page.

The Hodge to de Rham spectral sequence of X is the spectral sequence of the complex RΓ(X, Ω) with the
Hodge filtration, and by the Kuenneth formula the filtered complex of X × Y is the tensor product of
those of X and Y. The theorem below is about the spectral sequences of filtered complexes over an
arbitrary field and their tensor products. A complex is given by its total space, with the total
differential and the projection to the even part; the filtration is decreasing and finite.
-/

namespace OMA.S_mo_259618

open scoped TensorProduct

/-- A complex of `k`-vector spaces with total space `V`, with a finite decreasing filtration `F` by
subcomplexes. `e` is the projection to the part of even degree. -/
structure FilteredComplex (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  d : V →ₗ[k] V
  e : V →ₗ[k] V
  F : ℤ → Submodule k V
  d_d : ∀ x, d (d x) = 0
  e_e : ∀ x, e (e x) = e x
  d_e : ∀ x, d (e x) = d x - e (d x)
  anti : Antitone F
  d_mem : ∀ p, ∀ x ∈ F p, d x ∈ F p
  e_mem : ∀ p, ∀ x ∈ F p, e x ∈ F p
  top : ∃ a, F a = ⊤
  bot : ∃ b, F b = ⊥

namespace FilteredComplex

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The sign: `1` on the even part and `-1` on the odd part. -/
def sgn (X : FilteredComplex k V) : V →ₗ[k] V := (2 : k) • X.e - LinearMap.id

/-- The cycles of page `r` in filtration degree `p`: elements of `F^p` with boundary in `F^(p+r)`. -/
def Z (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : Submodule k V :=
  X.F p ⊓ (X.F (p + r)).comap X.d

/-- The boundaries of page `r` in filtration degree `p`: the cycles of page `r - 1` in `F^(p+1)`,
and the elements of `F^p` that are boundaries of elements of `F^(p-r+1)`. -/
def B (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : Submodule k V :=
  (X.F (p + 1) ⊓ (X.F (p + r)).comap X.d) ⊔ (X.F p ⊓ (X.F (p - r + 1)).map X.d)

/-- The term `E_r^p` of the spectral sequence (the sum over all complementary degrees). -/
abbrev Page (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : Type _ :=
  X.Z r p ⧸ (X.B r p).submoduleOf (X.Z r p)

/-- The differential `d_r : E_r^p → E_r^(p+r)`, induced by `d`. -/
def dr (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : X.Page r p →ₗ[k] X.Page r (p + r) :=
  Submodule.mapQ _ _
    (X.d.restrict (p := X.Z r p) (q := X.Z r (p + r)) (fun x hx =>
      ⟨hx.2, by change X.d (X.d x) ∈ X.F _; rw [X.d_d]; exact zero_mem _⟩))
    (by
      rintro ⟨x, hx⟩ hxB
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (show x ∈ X.B r p from hxB)
      obtain ⟨w, _, rfl⟩ := hv.2
      refine Submodule.mem_sup_right ⟨hx.2, u, ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact hu.1
      · change X.d u = X.d x
        rw [← huv, map_add, X.d_d, add_zero])

/-- `X` degenerates at page `r`: all differentials on the pages `r, r+1, …` vanish. -/
def DegeneratesAt (X : FilteredComplex k V) (r : ℕ) : Prop := ∀ s, r ≤ s → ∀ p, X.dr s p = 0

/-- The limit term `E_∞^q` is not zero: some cycle in `F^q` is not in `F^(q+1)` modulo boundaries. -/
def LimitNonzero (X : FilteredComplex k V) (q : ℤ) : Prop :=
  ∃ w ∈ X.F q, X.d w = 0 ∧ ∀ z, w - X.d z ∉ X.F (q + 1)

/-- The total differential `d(v ⊗ w) = dv ⊗ w + (-1)^|v| v ⊗ dw` of the tensor product. -/
def tensorD (X : FilteredComplex k V) (Y : FilteredComplex k W) : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map X.d LinearMap.id + TensorProduct.map X.sgn Y.d

/-- The projection to the even part of the tensor product. -/
def tensorE (X : FilteredComplex k V) (Y : FilteredComplex k W) : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map X.e Y.e + TensorProduct.map (LinearMap.id - X.e) (LinearMap.id - Y.e)

/-- The filtration `F^n(V ⊗ W) = ∑_a F^a V ⊗ F^(n-a) W` of the tensor product. -/
def tensorF (X : FilteredComplex k V) (Y : FilteredComplex k W) (n : ℤ) : Submodule k (V ⊗[k] W) :=
  ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk k V W) (X.F a) (Y.F (n - a))

/-- `T` is the tensor product of the filtered complexes `X` and `Y`. -/
def IsTensor (X : FilteredComplex k V) (Y : FilteredComplex k W)
    (T : FilteredComplex k (V ⊗[k] W)) : Prop :=
  T.d = X.tensorD Y ∧ T.e = X.tensorE Y ∧ T.F = X.tensorF Y

end FilteredComplex

open FilteredComplex

theorem main :
    ∀ (k : Type*) [Field k] (V W : Type*) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (X : FilteredComplex k V) (Y : FilteredComplex k W),
      -- the tensor product exists as a filtered complex
      ∃ T : FilteredComplex k (V ⊗[k] W), X.IsTensor Y T ∧
        -- a nonzero d_r of a factor gives a nonzero d_r of the product
        (∀ r p q, X.dr r p ≠ 0 → Y.LimitNonzero q → T.dr r (p + q) ≠ 0) ∧
        (∀ r p q, X.LimitNonzero q → Y.dr r p ≠ 0 → T.dr r (q + p) ≠ 0) ∧
        -- the product degenerates at page r if and only if both factors do
        (∀ r p q, X.LimitNonzero p → Y.LimitNonzero q →
          (T.DegeneratesAt r ↔ X.DegeneratesAt r ∧ Y.DegeneratesAt r)) ∧
        (∀ r, X.DegeneratesAt r → Y.DegeneratesAt r → T.DegeneratesAt r) ∧
        -- a filtration of length n, as for a variety of dimension n, degenerates at page n + 1
        (∀ n : ℕ, X.F 0 = ⊤ → X.F (n + 1) = ⊥ → X.DegeneratesAt (n + 1)) := by
  sorry

end OMA.S_mo_259618
