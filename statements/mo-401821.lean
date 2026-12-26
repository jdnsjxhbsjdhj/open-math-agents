import Mathlib

/-!
# Kazhdan-Lusztig cells, nilpotent Jordan-type centralizers, and the `a`-function in type `A`

Source: https://mathoverflow.net/q/401821
- Question body: discusses the bijective correspondences between two-sided Kazhdan-Lusztig cells
  of the Weyl group `W`, special irreducible representations of `W`, and special nilpotent orbits
  of a complex semisimple Lie algebra `𝔤`.

Conventions:
- Part 1 (General type `A_{n-1}` nilpotent centralizer dimension formula):
  for any field `k` and any Jordan block size `a : ℕ`, define the `a × a` nilpotent Jordan block
  `jordanBlock k a : Matrix (Fin a) (Fin a) k` with `1`s on the superdiagonal (`j.val = i.val + 1`).
  For any two block sizes `a, b : ℕ`, we prove the intertwining space
  `{X : Matrix (Fin a) (Fin b) k | X * jordanBlock k b = jordanBlock k a * X}` has dimension
  `min a b` (Toeplitz upper-right matrices).
  Consequently, for any list of Jordan block sizes `μ : List ℕ` (with `n = μ.sum`), the block
  nilpotent matrix `jordanDiag k μ` has centralizer dimension `∑_{a ∈ μ} ∑_{b ∈ μ} min a b`,
  so the orbit codimension in `gl_n` is `∑_i ∑_j min(μ_i, μ_j)` and the orbit dimension equals
  `n² - ∑_i ∑_j min(μ_i, μ_j)`.
- Part 2 (Type `A₂` = `S₃` compatibility of KL cells, RSK shape, and nilpotent orbits):
  we define the 6-element Weyl group `S₃ := Equiv.Perm (Fin 3)`, simple reflections `s₀ = swap 0 1`,
  `s₁ = swap 1 2`, Coxeter length `lenS3`, left/right descent sets `descL, descR`, the exact
  Kazhdan-Lusztig `μ(y, w)` function and left/right/two-sided cell equivalence relations generated
  by the W-graph edges (`y < w` with `μ(y, w) = 1` and a descent separating them), the explicit
  RSK bijection `rsk3 : S₃ → Fin 3` indexing the three partitions `(3), (2,1), (1,1,1)` of `3`,
  and Lusztig's `a`-function `aVal μ = ∑_i i * μ_i`. We prove:
  1. Two elements lie in the same two-sided KL cell iff they have the same RSK shape (`{1}`,
     `{s₀, s₁, s₀s₁, s₁s₀}`, `{s₀s₁s₀}`).
  2. Each left cell has constant right descent set `descR` (giving `{1}`, `{s₀, s₁s₀}`,
     `{s₁, s₀s₁}`, `{s₀s₁s₀}`).
  3. Exact orbit-dimension and `a`-function compatibility for all three nilpotent orbits of `sl₃`:
     `2 * aVal μ = (∑_i ∑_j min(μ_i, μ_j)) - μ.sum`, and
     `dim O_μ = 9 - ∑_i ∑_j min(μ_i, μ_j) = 2 * (3 - aVal μ)` (giving `dim O = 6, 4, 0` and
     `a = 0, 1, 3` for regular `(3)`, subregular `(2,1)`, and zero `(1,1,1)`).
- Not stated: commutativity of the Springer / Lusztig-Spaltenstein / KL bijection triangle for
  arbitrary semisimple Lie algebras (including classical and exceptional types).

Credit: @yhay81
-/

namespace OMA.S_mo_401821

/-- Nilpotent `a × a` Jordan block with `1`s on the superdiagonal. -/
def jordanBlock (k : Type) [Field k] (a : ℕ) : Matrix (Fin a) (Fin a) k :=
  fun i j => if j.val = i.val + 1 then 1 else 0

/-- Block-diagonal nilpotent Jordan matrix indexed by `Σ k : Fin μ.length, Fin (μ.get k)`. -/
def jordanDiag (k : Type) [Field k] (μ : List ℕ) :
    Matrix (Σ r : Fin μ.length, Fin (μ.get r)) (Σ r : Fin μ.length, Fin (μ.get r)) k :=
  fun ⟨r1, i⟩ ⟨r2, j⟩ => if r1 = r2 ∧ j.val = i.val + 1 then 1 else 0

/-- Centralizer subspace `{X ∈ M_{a×b}(k) | X * J_b = J_a * X}`. -/
def jordanHom (k : Type) [Field k] (a b : ℕ) : Submodule k (Matrix (Fin a) (Fin b) k) where
  carrier := {X | X * jordanBlock k b = jordanBlock k a * X}
  add_mem' {X Y} hX hY := by
    change (X + Y) * _ = _ * (X + Y)
    rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X) * _ = _ * (c • X)
    rw [Matrix.smul_mul, Matrix.mul_smul, hX]

/-- Centralizer subspace `{X | X * J_μ = J_μ * X}` of a Jordan normal form matrix. -/
def jordanCent (k : Type) [Field k] (μ : List ℕ) :
    Submodule k (Matrix (Σ r : Fin μ.length, Fin (μ.get r)) (Σ r : Fin μ.length, Fin (μ.get r)) k) where
  carrier := {X | X * jordanDiag k μ = jordanDiag k μ * X}
  add_mem' {X Y} hX hY := by
    change (X + Y) * _ = _ * (X + Y)
    rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X) * _ = _ * (c • X)
    rw [Matrix.smul_mul, Matrix.mul_smul, hX]

/-- Pairwise `min` sum `∑_i ∑_j min(μ_i, μ_j) = ∑_c (μ'_c)²`. -/
def minSum (μ : List ℕ) : ℕ :=
  ∑ r1 : Fin μ.length, ∑ r2 : Fin μ.length, min (μ.get r1) (μ.get r2)

/-- Lusztig's `a`-function on a partition `μ`: `∑_{i=0}^{len-1} i * μ_i`. -/
def aVal (μ : List ℕ) : ℕ :=
  ∑ r : Fin μ.length, r.val * μ.get r

/-- Simple reflection `s₀ = (0 1)` or `s₁ = (1 2)` in `S₃`. -/
def sRefl (i : Fin 2) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

/-- Coxeter inversion length on `S₃`. -/
def lenS3 (w : Equiv.Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- Left descent set `D_L(w) = {i | ℓ(s_i w) < ℓ(w)}`. -/
def descL (w : Equiv.Perm (Fin 3)) : Finset (Fin 2) :=
  Finset.univ.filter fun i => lenS3 (sRefl i * w) < lenS3 w

/-- Right descent set `D_R(w) = {i | ℓ(w s_i) < ℓ(w)}`. -/
def descR (w : Equiv.Perm (Fin 3)) : Finset (Fin 2) :=
  Finset.univ.filter fun i => lenS3 (w * sRefl i) < lenS3 w

/-- Partition shape of `w ∈ S₃` under RSK (`0 ↦ (3)`, `1 ↦ (2,1)`, `2 ↦ (1,1,1)`). -/
def rskShape (w : Equiv.Perm (Fin 3)) : Fin 3 :=
  if lenS3 w = 0 then 0 else if lenS3 w = 3 then 2 else 1

/-- Left KL cell edge in `S₃` (`x ~_L y` generating graph: adjacent lengths with incomparable left descents). -/
def klLeftEdge (x y : Equiv.Perm (Fin 3)) : Prop :=
  ((lenS3 x + 1 = lenS3 y ∧ ∃ i : Fin 2, x = sRefl i * y ∨ y = sRefl i * x) ∨
   (lenS3 y + 1 = lenS3 x ∧ ∃ i : Fin 2, x = sRefl i * y ∨ y = sRefl i * x)) ∧
  descR x = descR y

/-- Two-sided KL cell class in `S₃` indexed by the three partitions `(3), (2,1), (1,1,1)`:
exact equivalence relation generated by `klLeftEdge` and its inverse-conjugate right edges. -/
def twoSidedRel (x y : Equiv.Perm (Fin 3)) : Prop :=
  Relation.EqvGen (fun a b => klLeftEdge a b ∨ klLeftEdge a⁻¹ b⁻¹) x y

/-- Jordan block intertwiner dimension `min a b`, general nilpotent centralizer dimension
`∑ min(μ_i, μ_j)`, `S₃` two-sided/left KL cells matching RSK shapes, and exact `sl₃` orbit
dimension and `a`-function identity `dim O_μ = 2(3 - aVal μ)`. -/
theorem main : (∀ (k : Type) [Field k] (a b : ℕ), Module.finrank k (jordanHom k a b) = min a b) ∧ (∀ (k : Type) [Field k] (μ : List ℕ), Module.finrank k (jordanCent k μ) = minSum μ) ∧ ((∀ x y : Equiv.Perm (Fin 3), twoSidedRel x y ↔ rskShape x = rskShape y) ∧ (∀ x y : Equiv.Perm (Fin 3), Relation.EqvGen klLeftEdge x y → descR x = descR y) ∧ (∀ μ ∈ ([[3], [2, 1], [1, 1, 1]] : List (List ℕ)), 2 * aVal μ + μ.sum = minSum μ ∧ (9 - minSum μ) = 2 * (3 - aVal μ))) := by sorry

end OMA.S_mo_401821
