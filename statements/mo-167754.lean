import Mathlib

/-!
# Baez-Schreiber Infinitesimal Parallelogram Groupoid vs. Odd Tangent Bundle (MO 167754)

Source: https://mathoverflow.net/q/167754
Claims live in Question body and Comments C[2], C[5]:
- Question describes the Baez-Schreiber groupoid ("2-space") over a base `M`, whose source and
  target maps coincide and whose fiber group over `m ∈ M` is the additive group underlying `⋀² T_m M`.
- Comment C[2] (André Henriques) contrasts this gerbe/bundle of abelian groups with the derived
  loop space `Π TM` whose algebra of functions is the full exterior algebra `⋀^* T^*_m M`.
- Comment C[5] notes the dual formulation via `⋀² T^*_m M` (alternating bilinear forms on `T_m M`).

Conventions mapped to Mathlib:
- Given a base type `M : Type u` and a family of real vector spaces `E : M → Type v`, define
  `BSGrpd E` with objects `x : M` and morphisms `x ⟶ y` given by pairs `(x = y, v : E x)`.
- Prove:
  1. `BSGrpd E` carries a `CategoryTheory.Groupoid.{v, u}` structure with coinciding source and
     target (`Nonempty (x ⟶ y) ↔ x.val = y.val`), giving `π₀ ≃ M` (`Quot` of connected objects).
  2. At every object `x`, the automorphism group `x ⟶ x` forms a commutative group isomorphic to
     `Multiplicative (E x.val)`.
  3. Whenever some fiber `E m` is nontrivial, `BSGrpd E` is NOT equivalent to the discrete groupoid
     `Discrete M` (every automorphism group in `Discrete M` is subsingleton).
  4. For every `n : ℕ`, the space of alternating bilinear forms `(Fin n → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ`
     (modeling the fiber `⋀² (ℝ^n)*`) has `Module.finrank ℝ` equal to `Nat.choose n 2`, whereas
     the full exterior algebra has dimension `2 ^ n`, and `Nat.choose n 2 < 2 ^ n` for every `n`
     (so the fiber dimensions strictly disagree in every dimension, including `n = 0, 1, 2, ...`).
  5. For `n ≥ 2`, `Nat.choose n 2 ≥ 1`, so the Baez-Schreiber groupoid with constant fiber
     `(Fin n → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ` is strictly non-discrete whenever `M` is nonempty.

What is not stated: the smooth Lie groupoid structure on a manifold `M`, higher stacks/gerbes over
`BSGrpd`, or the cyclic/Hochschild cohomology identification of `Map(S¹, M)` with `Π TM`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_167754

open CategoryTheory

/-- Wrapper type of objects for the Baez-Schreiber bundle-of-groups groupoid over `M`. -/
structure BSGrpd {M : Type u} (E : M → Type v) : Type u where
  val : M

/-- Morphisms in `BSGrpd E`: source and target agree, with label in the fiber `E x.val`. -/
structure BSHom {M : Type u} {E : M → Type v} (x y : BSGrpd E) : Type v where
  eq : x.val = y.val
  vec : E x.val

/-- Composition in `BSGrpd E` adds fiber labels along the common base point. -/
def bsComp {M : Type u} {E : M → Type v} [∀ m, AddCommGroup (E m)]
    {x y z : BSGrpd E} (f : BSHom x y) (g : BSHom y z) : BSHom x z :=
  ⟨f.eq.trans g.eq, f.vec + f.eq.symm ▸ g.vec⟩

/-- Groupoid structure on `BSGrpd E`. -/
instance bsGroupoid {M : Type u} {E : M → Type v} [∀ m, AddCommGroup (E m)] :
    Groupoid.{v, u} (BSGrpd E) where
  Hom x y := BSHom x y
  id x := ⟨rfl, 0⟩
  comp f g := bsComp f g
  id_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h, v⟩
    dsimp at h v
    subst h
    dsimp [bsComp]
    congr 1
    exact zero_add v
  comp_id := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h, v⟩
    dsimp at h v
    subst h
    dsimp [bsComp]
    congr 1
    exact add_zero v
  assoc := by
    rintro ⟨w⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨hf, vf⟩ ⟨hg, vg⟩ ⟨hh, vh⟩
    dsimp at hf vf hg vg hh vh
    subst hf; subst hg; subst hh
    dsimp [bsComp]
    congr 1
    exact add_assoc vf vg vh
  inv f := ⟨f.eq.symm, f.eq ▸ (-f.vec)⟩
  inv_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h, v⟩
    dsimp at h v
    subst h
    dsimp [bsComp]
    congr 1
    exact neg_add_cancel v
  comp_inv := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h, v⟩
    dsimp at h v
    subst h
    dsimp [bsComp]
    congr 1
    exact add_neg_cancel v

/-- The Baez-Schreiber groupoid has coinciding source and target, abelian isotropy `Multiplicative (E m)`,
is non-discrete when some fiber is nontrivial, and its alternating-2-form fiber has dimension
`n.choose 2 < 2^n` (and `≥ 1` for `n ≥ 2`). -/
theorem main : (∀ (M : Type u) (E : M → Type v) [∀ m, AddCommGroup (E m)] [∀ m, Module ℝ (E m)], (∀ x y : BSGrpd E, Nonempty (x ⟶ y) ↔ x.val = y.val) ∧ (∀ x : BSGrpd E, Nonempty (Aut x ≃* Multiplicative (E x.val))) ∧ (∀ x : BSGrpd E, ∀ a b : Aut x, a * b = b * a) ∧ ((∃ m : M, Nontrivial (E m)) → ¬ Nonempty (BSGrpd E ≌ Discrete M))) ∧ (∀ n : ℕ, Module.finrank ℝ (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) = Nat.choose n 2 ∧ Nat.choose n 2 < 2 ^ n ∧ (2 ≤ n → 1 ≤ Nat.choose n 2)) ∧ (∀ (M : Type u) [Nonempty M] (n : ℕ), 2 ≤ n → ¬ Nonempty (BSGrpd (fun _ : M => AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2)) ≌ Discrete M)) := by sorry

end OMA.S_mo_167754
