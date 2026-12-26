import Mathlib

/-!
# Gushel-Mukai fourfold Kuznetsov projection `pr`, twisted cubic `h^0(I_C(H)) = 5`, and `Gr(2,5)` Plücker Pfaffians

Source: https://mathoverflow.net/questions/452203
- Question body: Studies a smooth Gushel-Mukai fourfold `X ⊂ ℙ^8` with semi-orthogonal
  decomposition `D^b(X) = ⟨O_X(-H), U_X, Ku(X), O_X, U_X^∨⟩`, projection functor
  `pr = R_{U_X} ∘ R_{O_X(-H)} ∘ L_{O_X} ∘ L_{U_X^∨}`, and a twisted cubic `C ⊂ X` with
  computation of `pr(I_C(H))`.
- Comment [0]: Observes that `h^0(I_C(H)) = 5` because hyperplanes in `ℙ^8` containing the
  twisted cubic `C` are precisely those containing its linear span `⟨C⟩ ≅ ℙ^3`, forming a
  `5`-dimensional vector space.

Formalized as exact self-contained theorems over any field `k` with `CharZero k`:
1. Exact numerical Kuznetsov projection theorem on any `k`-bilinear lattice `(L, χ)`:
   given four exceptional classes `e₁, e₂, e₃, e₄` (`O(-H), U, O, U^∨`) satisfying
   `χ(e_i, e_i) = 1` and `χ(e_j, e_i) = 0` for `j > i` (semi-orthogonality of
   `⟨e₁, e₂, _, e₃, e₄⟩`), the composed mutation operator
   `pr = R_{e₂} ∘ R_{e₁} ∘ L_{e₃} ∘ L_{e₄}` (where `L_e(x) = x - χ(e, x) e`,
   `R_e(x) = x - χ(x, e) e`) maps every `x ∈ L` into the Kuznetsov orthogonal complement
   `kuComp = {y | χ(e₃, y) = 0 ∧ χ(e₄, y) = 0 ∧ χ(y, e₁) = 0 ∧ χ(y, e₂) = 0}`, acts as the
   identity on `kuComp`, is an idempotent linear projection (`pr ∘ pr = pr`), annihilates
   all four exceptional classes `e₁, e₂, e₃, e₄`, and satisfies the braid identity
   `L_{L_e f} ∘ L_e = L_e ∘ L_f` for any exceptional pair `(e, f)` with `χ(f, e) = 0`.
2. Twisted cubic `ν₃(s, t) = (s³, s²t, st², t³)` in `k⁴ ⊂ k⁹` (`ℙ³ ⊂ ℙ⁸`):
   - the subspace of linear forms on `k⁹` vanishing on `C` has exact dimension
     `Module.finrank k (idealLinC k) = 5` (matching `h^0(I_C(H)) = 5`!),
   - the `3` quadratic equations `z₀z₂ - z₁² = z₀z₃ - z₁z₂ = z₁z₃ - z₂² = 0` cut out the
     exact projective image of `ν₃` in `k⁴ \ {0}`, and are linearly independent.
3. All `5` Plücker Pfaffian quadrics of `Gr(2, 5) ⊂ ℙ^9` vanish identically on every
   decomposable skew-symmetric `5 × 5` matrix `A_{ij} = v_i w_j - v_j w_i` (`v, w ∈ k⁵`).

Not formalized: triangulated-category mutation triangles, Serre functor geometry, or the
degree-3/4 curve classification in the GM threefold comment.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_452203

/-- Left mutation reflection `L_e(x) = x - χ(e, x) • e` for a bilinear pairing `χ`. -/
def leftMut {k : Type u} [Field k] {L : Type u} [AddCommGroup L] [Module k L]
    (χ : L →ₗ[k] L →ₗ[k] k) (e : L) : L →ₗ[k] L where
  toFun x := x - χ e x • e
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' a x := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]

/-- Right mutation reflection `R_e(x) = x - χ(x, e) • e` for a bilinear pairing `χ`. -/
def rightMut {k : Type u} [Field k] {L : Type u} [AddCommGroup L] [Module k L]
    (χ : L →ₗ[k] L →ₗ[k] k) (e : L) : L →ₗ[k] L where
  toFun x := x - χ x e • e
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul]; abel
  map_smul' a x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]

/-- Kuznetsov projection `R_{e₂} ∘ R_{e₁} ∘ L_{e₃} ∘ L_{e₄}`. -/
def kuProj {k : Type u} [Field k] {L : Type u} [AddCommGroup L] [Module k L]
    (χ : L →ₗ[k] L →ₗ[k] k) (e₁ e₂ e₃ e₄ : L) : L →ₗ[k] L :=
  (rightMut χ e₂).comp ((rightMut χ e₁).comp ((leftMut χ e₃).comp (leftMut χ e₄)))

/-- Twisted cubic curve parameterization `ν₃(s, t) = (s³, s²t, st², t³)` in `k⁴`. -/
def twistedCubic {k : Type u} [Field k] (s t : k) : Fin 4 → k :=
  ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3]

/-- Embedding of `k⁴` (span `⟨C⟩ ≅ ℙ³`) into `k⁹` (ambient space of `X ⊂ ℙ⁸`). -/
def embedP3P8 {k : Type u} [Field k] (v : Fin 4 → k) : Fin 9 → k :=
  fun i => if h : i.1 < 4 then v ⟨i.1, h⟩ else 0

/-- Subspace of linear forms on `k⁹` vanishing on the twisted cubic `C ⊂ ℙ³ ⊂ ℙ⁸`. -/
def idealLinC (k : Type u) [Field k] : Submodule k (Fin 9 → k) where
  carrier := {L | ∀ s t : k, (∑ i : Fin 9, L i * embedP3P8 (twistedCubic s t) i) = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' ha hb s t := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha s t, hb s t, add_zero]
  smul_mem' c a ha s t := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha s t, mul_zero]

/-- Skew-symmetric wedge product matrix `(v ∧ w)_{ij} = v_i w_j - v_j w_i` in `k^{5×5}`. -/
def wedgeMat {k : Type u} [Field k] (v w : Fin 5 → k) : Matrix (Fin 5) (Fin 5) k :=
  Matrix.of fun i j => v i * w j - v j * w i

/-- The `4×4` Pfaffian obtained by deleting index `m ∈ Fin 5` (indices `a < b < c < d`). -/
def pfaff4 {k : Type u} [Field k] (A : Matrix (Fin 5) (Fin 5) k) (a b c d : Fin 5) : k :=
  A a b * A c d - A a c * A b d + A a d * A b c

theorem main : ∀ (k : Type u) [Field k] [CharZero k], (∀ (L : Type u) [AddCommGroup L] [Module k L] (χ : L →ₗ[k] L →ₗ[k] k) (e₁ e₂ e₃ e₄ : L), χ e₁ e₁ = 1 → χ e₂ e₂ = 1 → χ e₃ e₃ = 1 → χ e₄ e₄ = 1 → χ e₂ e₁ = 0 → χ e₃ e₁ = 0 → χ e₃ e₂ = 0 → χ e₄ e₁ = 0 → χ e₄ e₂ = 0 → χ e₄ e₃ = 0 → (∀ x : L, let y := kuProj χ e₁ e₂ e₃ e₄ x; χ e₃ y = 0 ∧ χ e₄ y = 0 ∧ χ y e₁ = 0 ∧ χ y e₂ = 0) ∧ (∀ y : L, χ e₃ y = 0 → χ e₄ y = 0 → χ y e₁ = 0 → χ y e₂ = 0 → kuProj χ e₁ e₂ e₃ e₄ y = y) ∧ (∀ x : L, kuProj χ e₁ e₂ e₃ e₄ (kuProj χ e₁ e₂ e₃ e₄ x) = kuProj χ e₁ e₂ e₃ e₄ x) ∧ kuProj χ e₁ e₂ e₃ e₄ e₁ = 0 ∧ kuProj χ e₁ e₂ e₃ e₄ e₂ = 0 ∧ kuProj χ e₁ e₂ e₃ e₄ e₃ = 0 ∧ kuProj χ e₁ e₂ e₃ e₄ e₄ = 0) ∧ (∀ (L : Type u) [AddCommGroup L] [Module k L] (χ : L →ₗ[k] L →ₗ[k] k) (e f x : L), χ e e = 1 → χ f f = 1 → χ f e = 0 → leftMut χ (leftMut χ e f) (leftMut χ e x) = leftMut χ e (leftMut χ f x)) ∧ (Module.finrank k (idealLinC k) = 5 ∧ (∀ z : Fin 4 → k, z ≠ 0 → ((z 0 * z 2 - z 1 ^ 2 = 0 ∧ z 0 * z 3 - z 1 * z 2 = 0 ∧ z 1 * z 3 - z 2 ^ 2 = 0) ↔ ∃ s t c : k, (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧ z = c • twistedCubic s t)) ∧ (∀ a b c : k, (∀ z : Fin 4 → k, a * (z 0 * z 2 - z 1 ^ 2) + b * (z 0 * z 3 - z 1 * z 2) + c * (z 1 * z 3 - z 2 ^ 2) = 0) → a = 0 ∧ b = 0 ∧ c = 0)) ∧ (∀ v w : Fin 5 → k, pfaff4 (wedgeMat v w) 1 2 3 4 = 0 ∧ pfaff4 (wedgeMat v w) 0 2 3 4 = 0 ∧ pfaff4 (wedgeMat v w) 0 1 3 4 = 0 ∧ pfaff4 (wedgeMat v w) 0 1 2 4 = 0 ∧ pfaff4 (wedgeMat v w) 0 1 2 3 = 0) := by sorry

end OMA.S_mo_452203
