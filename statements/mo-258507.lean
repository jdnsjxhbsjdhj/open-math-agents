import Mathlib

/-!
# Chern–Weil Invariant Polynomials and Uniqueness of Chern Classes under the Cycle Class Map

Source: https://mathoverflow.net/questions/258507

This file formalizes the core mathematical claims from MathOverflow 258507
(*Chern Classes: two approaches*):
1. **Chern–Weil elementary invariant polynomials (question body):**
   For any commutative ring `R` and finite index type `ι`, define the total Chern–Weil
   polynomial `chernWeilPoly A = det (1 + X • A)` in `Polynomial R` and its coefficients
   `chernWeilClass A k = (chernWeilPoly A).coeff k`. Prove:
   - conjugation invariance `chernWeilPoly (g * A * g⁻¹) = chernWeilPoly A` for all `g : GL ι R`,
   - normalization `chernWeilClass A 0 = 1`,
   - degree bound `chernWeilClass A k = 0` for `Fintype.card ι < k`,
   - block-diagonal Whitney sum `chernWeilPoly (fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B`
     and `chernWeilClass (fromBlocks A 0 0 B) k = ∑ i ∈ Finset.range (k + 1), chernWeilClass A i * chernWeilClass B (k - i)`,
   - eigenvalue/diagonal expansion `chernWeilClass (diagonal d) k = ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, d i`,
   - line-bundle formula on `1 × 1` matrices (`c₀ = 1`, `c₁ = a`, `c_k = 0` for `k ≥ 2`).
2. **Compatibility and uniqueness via the cycle class map (comment `[1]`):**
   For any bundle context `BundleCtx` equipped with two cohomology-ring assignments
   `Coh₁`, `Coh₂`, Grothendieck Chern class theories `T₁`, `T₂` (normalization, pullback
   naturality, multiplicativity on short exact sequences, rank bound), and any natural family
   of ring homomorphisms `cyc : ∀ X, Coh₁ X →+* Coh₂ X` (requiring neither injectivity nor
   surjectivity of `cyc`), if `Ctx` satisfies the splitting principle for `Coh₂` and `cyc`
   matches `c₁` on line bundles, then `cyc X ((T₁.c E).coeff k) = (T₂.c E).coeff k` for every
   object `X`, every bundle `E`, and every `k : ℕ`. Taking `cyc = id` yields uniqueness of
   axiomatic Chern classes determined by `c₁` on line bundles.
3. **Non-injectivity and non-surjectivity do not obstruct compatibility (comments `[4]`, `[6]`):**
   Explicitly construct a nontrivial bundle context and two Chern theories valued in
   `TrivSqZeroExt ℤ ℤ` (modeling algebraic degree plus `Pic⁰`/non-algebraic classes) connected
   by a cycle map `cyc` that is neither injective nor surjective yet satisfies
   `cyc ((T₁.c E).coeff k) = (T₂.c E).coeff k` for all `E` and `k`.

Conventions:
- Uses `Matrix`, `Matrix.fromBlocks`, `Matrix.diagonal`, `Polynomial`, `Finset.powersetCard`,
  and `TrivSqZeroExt` from Mathlib.

What is not stated:
- Smooth projective varieties over `ℂ`, connections/curvature 2-forms, de Rham cohomology,
  Chow rings, and the analytic proof that `cyc(c₁(L)) = c₁^{dR}(L)` for holomorphic line bundles
  are not formalized here; they are represented abstractly by `BundleCtx` and `ChernTheory`.

Credit: @yhay81
-/

namespace OMA.S_mo_258507

universe u

/-- Total Chern–Weil polynomial `det(I + X · A)` over `Polynomial R`. -/
noncomputable def chernWeilPoly {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : Polynomial R :=
  ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det

/-- The `k`-th elementary invariant polynomial `P_k(A)` extracted as the `k`-th coefficient
of `det(I + X · A)`. -/
noncomputable def chernWeilClass {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (k : ℕ) : R :=
  (chernWeilPoly A).coeff k

/-- Abstract context of spaces, morphisms, vector bundles, pullbacks, and short exact sequences. -/
structure BundleCtx where
  Obj : Type u
  Hom : Obj → Obj → Type u
  Bun : Obj → Type u
  rank : ∀ {X}, Bun X → ℕ
  zero : ∀ X, Bun X
  pull : ∀ {X Y}, Hom X Y → Bun Y → Bun X
  isLine : ∀ {X}, Bun X → Prop
  isExact : ∀ {X}, Bun X → Bun X → Bun X → Prop
  rank_line : ∀ {X} (L : Bun X), isLine L → rank L = 1
  rank_exact : ∀ {X} (E' E E'' : Bun X), isExact E' E E'' → rank E = rank E' + rank E''
  pull_line : ∀ {X Y} (f : Hom X Y) (L : Bun Y), isLine L → isLine (pull f L)

/-- Inductive predicate asserting that a bundle admits a finite filtration with line-bundle quotients. -/
inductive HasLineFiltration (Ctx : BundleCtx.{u}) {X : Ctx.Obj} : Ctx.Bun X → Prop
  | zero : HasLineFiltration Ctx (Ctx.zero X)
  | line (L : Ctx.Bun X) : Ctx.isLine L → HasLineFiltration Ctx L
  | ext (E' E E'' : Ctx.Bun X) :
      Ctx.isExact E' E E'' → HasLineFiltration Ctx E' → HasLineFiltration Ctx E'' →
      HasLineFiltration Ctx E

/-- Grothendieck-style axiomatic total Chern class theory valued in a functorial family of commutative rings. -/
structure ChernTheory (Ctx : BundleCtx.{u}) (Coh : Ctx.Obj → Type u) [∀ X, CommRing (Coh X)]
    (pullCoh : ∀ {X Y}, Ctx.Hom X Y → Coh Y →+* Coh X) where
  c : ∀ {X}, Ctx.Bun X → Polynomial (Coh X)
  c_zero_obj : ∀ X, c (Ctx.zero X) = 1
  c_coeff_zero : ∀ {X} (E : Ctx.Bun X), (c E).coeff 0 = 1
  c_coeff_gt_rank : ∀ {X} (E : Ctx.Bun X) (k : ℕ), Ctx.rank E < k → (c E).coeff k = 0
  c_pull : ∀ {X Y} (f : Ctx.Hom X Y) (E : Ctx.Bun Y), c (Ctx.pull f E) = (c E).map (pullCoh f)
  c_exact : ∀ {X} (E' E E'' : Ctx.Bun X), Ctx.isExact E' E E'' → c E = c E' * c E''

/-- Convenience wrapper matching the field name of `BundleCtx`. -/
abbrev IsSplitFor (Ctx : BundleCtx.{u}) (Coh : Ctx.Obj → Type u) [∀ X, CommRing (Coh X)]
    (pullCoh : ∀ {X Y}, Ctx.Hom X Y → Coh Y →+* Coh X) : Prop :=
  ∀ (X : Ctx.Obj) (E : Ctx.Bun X),
    ∃ (Y : Ctx.Obj) (f : Ctx.Hom Y X),
      Function.Injective (pullCoh f) ∧ HasLineFiltration Ctx (Ctx.pull f E)

/-- Non-injective, non-surjective cycle-class endomorphism `(r, a) ↦ (r, 0)` on `TrivSqZeroExt ℤ ℤ`. -/
def toyCycleMap : TrivSqZeroExt ℤ ℤ →+* TrivSqZeroExt ℤ ℤ where
  toFun x := TrivSqZeroExt.inl x.fst
  map_one' := rfl
  map_mul' x y := by
    ext <;> simp
  map_zero' := rfl
  map_add' x y := by
    ext <;> simp

/-- Toy bundle context whose bundles over `PUnit` are finite lists of `(c₁, pic0)` classes. -/
def toyCtx : BundleCtx.{0} where
  Obj := PUnit
  Hom _ _ := PUnit
  Bun _ := List (ℤ × ℤ)
  rank E := E.length
  zero _ := []
  pull _ E := E
  isLine L := L.length = 1
  isExact E' E E'' := E = E' ++ E''
  rank_line _ h := h
  rank_exact _ _ _ h := by rw [h, List.length_append]
  pull_line _ _ h := h

/-- Chern–Weil invariant polynomial properties, naturality and uniqueness of axiomatic Chern classes
under an arbitrary (possibly neither injective nor surjective) cycle class map, and an explicit
non-injective, non-surjective example. -/
theorem main : (∀ (R : Type u) [CommRing R] (ι ι₂ : Type u) [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι ι R) (B : Matrix ι₂ ι₂ R) (g : Matrix.GeneralLinearGroup ι R) (d : ι → R) (a : R), chernWeilPoly (g.val * A * (g⁻¹).val) = chernWeilPoly A ∧ chernWeilClass A 0 = 1 ∧ (∀ k : ℕ, Fintype.card ι < k → chernWeilClass A k = 0) ∧ chernWeilPoly (Matrix.fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B ∧ (∀ k : ℕ, chernWeilClass (Matrix.fromBlocks A 0 0 B) k = ∑ i ∈ Finset.range (k + 1), chernWeilClass A i * chernWeilClass B (k - i)) ∧ (∀ k : ℕ, chernWeilClass (Matrix.diagonal d) k = ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, d i) ∧ chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) 0 = 1 ∧ chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) 1 = a ∧ (∀ k : ℕ, 2 ≤ k → chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) k = 0)) ∧ (∀ (Ctx : BundleCtx.{u}) (Coh₁ Coh₂ : Ctx.Obj → Type u) [∀ X, CommRing (Coh₁ X)] [∀ X, CommRing (Coh₂ X)] (pull₁ : ∀ {X Y}, Ctx.Hom X Y → Coh₁ Y →+* Coh₁ X) (pull₂ : ∀ {X Y}, Ctx.Hom X Y → Coh₂ Y →+* Coh₂ X) (T₁ : ChernTheory Ctx Coh₁ pull₁) (T₂ : ChernTheory Ctx Coh₂ pull₂) (cyc : ∀ X, Coh₁ X →+* Coh₂ X), IsSplitFor Ctx Coh₂ pull₂ → (∀ {X Y} (f : Ctx.Hom X Y) (x : Coh₁ Y), cyc X (pull₁ f x) = pull₂ f (cyc Y x)) → (∀ {X} (L : Ctx.Bun X), Ctx.isLine L → cyc X ((T₁.c L).coeff 1) = (T₂.c L).coeff 1) → ∀ (X : Ctx.Obj) (E : Ctx.Bun X) (k : ℕ), cyc X ((T₁.c E).coeff k) = (T₂.c E).coeff k) ∧ (∀ (Ctx : BundleCtx.{u}) (Coh : Ctx.Obj → Type u) [∀ X, CommRing (Coh X)] (pull : ∀ {X Y}, Ctx.Hom X Y → Coh Y →+* Coh X) (T₁ T₂ : ChernTheory Ctx Coh pull), IsSplitFor Ctx Coh pull → (∀ {X} (L : Ctx.Bun X), Ctx.isLine L → (T₁.c L).coeff 1 = (T₂.c L).coeff 1) → ∀ (X : Ctx.Obj) (E : Ctx.Bun X) (k : ℕ), (T₁.c E).coeff k = (T₂.c E).coeff k) ∧ (¬ Function.Injective toyCycleMap ∧ ¬ Function.Surjective toyCycleMap ∧ ∃ (T₁ T₂ : ChernTheory toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _)), (∀ (L : toyCtx.Bun PUnit.unit), toyCtx.isLine L → toyCycleMap ((T₁.c L).coeff 1) = (T₂.c L).coeff 1) ∧ (∃ L : toyCtx.Bun PUnit.unit, toyCtx.isLine L ∧ (T₁.c L).coeff 1 ≠ (T₂.c L).coeff 1) ∧ (∀ (E : toyCtx.Bun PUnit.unit) (k : ℕ), toyCycleMap ((T₁.c E).coeff k) = (T₂.c E).coeff k)) := by sorry

end OMA.S_mo_258507
