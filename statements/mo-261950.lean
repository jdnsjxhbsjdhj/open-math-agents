import Mathlib

/-!
# Cohomology classes give (n-1)-truncated finite Kan fibrations

Source: https://mathoverflow.net/questions/261950

Homotopy-theoretic model of a proper n-etale morphism: a Kan fibration of simplicial sets with
finite fibres whose liftings against boundaries are unique above dimension n. For an n-cocycle z
on a simplicial set Y with values in an abelian group G, with n = q + 1, the twisted product
tw z over Y has such a structure, has a section exactly when z is a coboundary, and depends up
to isomorphism over Y only on the class of z.
-/

namespace OMA.S_mo_261950

open CategoryTheory Simplicial Opposite

variable {G : Type} [AddCommGroup G]

/-- Simplicial coboundary of a cochain on the standard m-simplex. -/
def dC {p m : ℕ} (c : (⦋p⦌ ⟶ ⦋m⦌) → G) : (⦋p + 1⦌ ⟶ ⦋m⦌) → G :=
  fun τ => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • c (SimplexCategory.δ i ≫ τ)

/-- Coboundary of a cochain on Y. -/
def dY (Y : SSet.{0}) {p : ℕ} (w : Y.obj (op ⦋p⦌) → G) : Y.obj (op ⦋p + 1⦌) → G :=
  fun y => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • w (Y.map (SimplexCategory.δ i).op y)

/-- Pull a cochain on Y back to the simplex classifying y. -/
def pull (Y : SSet.{0}) {p m : ℕ} (w : Y.obj (op ⦋p⦌) → G) (y : Y.obj (op ⦋m⦌)) :
    (⦋p⦌ ⟶ ⦋m⦌) → G :=
  fun σ => w (Y.map σ.op y)

/-- The m-simplices of the twisted product lying over all of Y. -/
def Tw (Y : SSet.{0}) {q : ℕ} (z : Y.obj (op ⦋q + 1⦌) → G) (m : ℕ) : Type :=
  {x : Y.obj (op ⦋m⦌) × ((⦋q⦌ ⟶ ⦋m⦌) → G) // dC x.2 = pull Y z x.1}

/-- The action of a simplicial operator. -/
def Act {Y : SSet.{0}} {q : ℕ} {z : Y.obj (op ⦋q + 1⦌) → G} {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (x : Tw Y z m) (x' : Tw Y z m') : Prop :=
  x'.1.1 = Y.map θ.op x.1.1 ∧ ∀ σ, x'.1.2 σ = x.1.2 (σ ≫ θ)

theorem main :
    ∀ (G : Type) [AddCommGroup G] (Y : SSet.{0}) (q : ℕ) (z : Y.obj (op ⦋q + 1⦌) → G),
      dY Y z = 0 →
      -- the simplicial operators preserve the twisted product
      (∀ (m m' : ℕ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : Tw Y z m), ∃ x', Act θ x x') ∧
      -- every simplex of Y lifts
      (∀ (m : ℕ) (y : Y.obj (op ⦋m⦌)), ∃ x : Tw Y z m, x.1.1 = y) ∧
      -- finite coefficients give finite fibres
      (Finite G → ∀ (m : ℕ) (y : Y.obj (op ⦋m⦌)), Finite {x : Tw Y z m // x.1.1 = y}) ∧
      -- Kan fibration: every horn over a simplex of Y has a filler
      (∀ (m : ℕ) (i : Fin (m + 2)) (y : Y.obj (op ⦋m + 1⦌))
        (h : ∀ j : Fin (m + 2), j ≠ i → Tw Y z m),
        (∀ j hj, (h j hj).1.1 = Y.map (SimplexCategory.δ j).op y) →
        (∀ j hj k hk (p : ℕ) (α β : ⦋p⦌ ⟶ ⦋m⦌),
          α ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ k →
          ∀ x x' : Tw Y z p, Act α (h j hj) x → Act β (h k hk) x' → x = x') →
        ∃ x : Tw Y z (m + 1), x.1.1 = y ∧ ∀ j hj, Act (SimplexCategory.δ j) x (h j hj)) ∧
      -- relative (n-1)-truncation: unique boundary filling in dimensions above n = q + 1
      (∀ (m : ℕ), q + 1 ≤ m → ∀ (y : Y.obj (op ⦋m + 1⦌)) (h : Fin (m + 2) → Tw Y z m),
        (∀ j, (h j).1.1 = Y.map (SimplexCategory.δ j).op y) →
        (∀ j k (p : ℕ) (α β : ⦋p⦌ ⟶ ⦋m⦌),
          α ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ k →
          ∀ x x' : Tw Y z p, Act α (h j) x → Act β (h k) x' → x = x') →
        ∃! x : Tw Y z (m + 1), x.1.1 = y ∧ ∀ j, Act (SimplexCategory.δ j) x (h j)) ∧
      -- a simplicial section exists exactly when the class of z vanishes
      ((∃ s : ∀ m, Y.obj (op ⦋m⦌) → Tw Y z m,
          (∀ m y, (s m y).1.1 = y) ∧
          ∀ (m m' : ℕ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) y, Act θ (s m y) (s m' (Y.map θ.op y))) ↔
        ∃ w : Y.obj (op ⦋q⦌) → G, dY Y w = z) ∧
      -- cohomologous cocycles give isomorphic fibrations over Y
      (∀ w : Y.obj (op ⦋q⦌) → G, ∃ e : ∀ m, Tw Y z m ≃ Tw Y (z + dY Y w) m,
        (∀ m x, (e m x).1.1 = x.1.1) ∧
        ∀ (m m' : ℕ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) x x', Act θ x x' → Act θ (e m x) (e m' x')) := by
  sorry

end OMA.S_mo_261950
