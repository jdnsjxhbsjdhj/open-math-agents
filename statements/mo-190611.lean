import Mathlib

/-!
# The `ℤ/2`-Graded Isomorphism `P_n ≅ P_{n+2}` of Shifted Poisson Algebras over `ℚ[μ, μ⁻¹]`

Source: https://mathoverflow.net/questions/190611
Where the claim lives: question body (working over the Laurent polynomial ring `ℚ[μ, μ⁻¹]`
with `deg μ = +2`, the operad `P_n` controlling `(n - 1)`-shifted Poisson algebras is canonically
isomorphic to `P_{n+2}` by rescaling the Poisson bracket `{a, b} ↦ μ · {a, b}`, since `μ` is
invertible).

Formalized here (universe-polymorphic in `u`):
1. Let `R := LaurentPolynomial ℚ` and `μ := LaurentPolynomial.T 1 : R`, `μ⁻¹ := LaurentPolynomial.T (-1) : R`.
   Model a `ℤ/2`-graded `R`-module as a pair of `R`-modules `(A₀, A₁)` (even and odd parts),
   with a `ℤ/2`-graded commutative `R`-algebra structure (`ab = (-1)^{|a||b|} ba`).
2. Define a **`ShiftedPoisson (n : ℕ) R`-algebra** over `R` on a `ℤ/2`-graded commutative
   `R`-algebra `A = (A₀, A₁)`: an `R`-bilinear bracket `{-, -}` of parity `(n - 1) mod 2`
   (i.e. even when `n` is odd, odd when `n` is even) satisfying:
   - Shifted graded skew-symmetry: `{a, b} = -(-1)^{(|a|+n-1)(|b|+n-1)} {b, a}`
   - Shifted graded Jacobi identity (in all 8 parity sectors `(i, j, k) ∈ (ℤ/2)³`)
   - Shifted graded Leibniz rule: `{a, bc} = {a, b} c + (-1)^{(|a|+n-1)|b|} b {a, c}`
   (Notice `(n + 2) - 1 ≡ n - 1 (mod 2)`, so the parity signs for `P_n` and `P_{n+2}` coincide!)
3. Explicitly construct the **canonical periodicity equivalence** between `ShiftedPoisson n`
   algebras and `ShiftedPoisson (n + 2)` algebras over `R = ℚ[μ, μ⁻¹]` (fixing the underlying
   graded commutative algebra `A` and sending `{a, b} ↦ μ • {a, b}`, with inverse
   `{a, b} ↦ μ⁻¹ • {a, b}`):
   - Prove all shifted Poisson axioms (skew-symmetry, Jacobi, Leibniz) are preserved under
     scaling by ANY invertible element `u ∈ Rˣ`, and in particular by `μ = T 1`.
   - Prove the map is a **bijection (equivalence)** of `P_n`- and `P_{n+2}`-algebra structures
     on every fixed graded commutative `R`-algebra `A`, and is **functorial** (maps morphisms of
     `P_n`-algebras bijectively to morphisms of `P_{n+2}`-algebras, preserving identities and
     composition — i.e., an isomorphism of categories!).
4. Prove the **obstruction at `μ = 0` / non-invertible scalar**: over `Polynomial ℚ` (with `t = X`),
   scaling by `t` is NOT surjective on nontrivial brackets (e.g. a nonzero bracket on the free
   polynomial algebra / `ℚ[t]`-module cannot equal `t • {-, -}` unless all values are divisible
   by `t`), demonstrating why invertibility of `μ` is essential.

What is not stated: the operadic formality zig-zags `E_n ≃ P_n` and `E_{n+2} ≃ P_{n+2}` or the
action of the Grothendieck–Teichmüller group `GRT₁` on the composite `E_n ≅ E_{n+2}`.

Credit: @yhay81
-/

namespace OMA.S_mo_190611

universe u

/-- Base ring `R = ℚ[μ, μ⁻¹]`. -/
abbrev R : Type := LaurentPolynomial ℚ

/-- Invertible degree-`+2` generator `μ = T 1 ∈ ℚ[μ, μ⁻¹]`. -/
noncomputable abbrev μ : R := LaurentPolynomial.T 1

/-- Inverse `μ⁻¹ = T (-1) ∈ ℚ[μ, μ⁻¹]`. -/
noncomputable abbrev μinv : R := LaurentPolynomial.T (-1)

/-- Sign `(-1)^{p} ∈ ℚ` depending on parity `p : ZMod 2`. -/
noncomputable def sgn (p : ZMod 2) : R := if p = 0 then 1 else -1

/-- A `ℤ/2`-graded commutative `R`-algebra `A = A₀ ⊕ A₁` presented by its homogeneous components. -/
structure Z2CommAlg (K : Type*) [CommRing K] where
  A : ZMod 2 → Type u
  instACG : ∀ p, AddCommGroup (A p)
  instMod : ∀ p, Module K (A p)
  mul : ∀ {p q : ZMod 2}, A p → A q → A (p + q)
  one : A 0
  mul_add : ∀ {p q} (a : A p) (b c : A q),
    mul a (@HAdd.hAdd _ _ _ (@instHAdd _ (instACG q).toAdd) b c) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instACG (p + q)).toAdd) (mul a b) (mul a c)
  add_mul : ∀ {p q} (a b : A p) (c : A q),
    mul (@HAdd.hAdd _ _ _ (@instHAdd _ (instACG p).toAdd) a b) c =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instACG (p + q)).toAdd) (mul a c) (mul b c)
  smul_mul : ∀ {p q} (r : K) (a : A p) (b : A q),
    mul (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod p).toSMul) r a) b =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod (p + q)).toSMul) r (mul a b)
  mul_smul : ∀ {p q} (r : K) (a : A p) (b : A q),
    mul a (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod q).toSMul) r b) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod (p + q)).toSMul) r (mul a b)
  mul_comm : ∀ {p q} (a : A p) (b : A q),
    mul a b = (add_comm q p ▸
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod (q + p)).toSMul)
        (if p * q = 0 then (1 : K) else -1) (mul b a)))

/-- Parity shift `(n - 1) mod 2` for the bracket of a `P_n`-algebra. -/
def bdeg (n : ℕ) : ZMod 2 := ((n : ZMod 2) - 1)

/-- A `P_n`-algebra structure (i.e. `(n - 1)`-shifted Poisson bracket) on a fixed `Z2CommAlg`. -/
structure ShiftedPoissonStr {K : Type*} [CommRing K] (n : ℕ) (G : Z2CommAlg.{u} K) where
  br : ∀ {p q : ZMod 2}, G.A p → G.A q → G.A (p + q + bdeg n)
  br_add_right : ∀ {p q} (a : G.A p) (b c : G.A q),
    letI := G.instACG q; letI := G.instACG (p + q + bdeg n)
    br a (b + c) = br a b + br a c
  br_add_left : ∀ {p q} (a b : G.A p) (c : G.A q),
    letI := G.instACG p; letI := G.instACG (p + q + bdeg n)
    br (a + b) c = br a c + br b c
  br_smul_right : ∀ {p q} (r : K) (a : G.A p) (b : G.A q),
    letI := G.instACG q; letI := G.instMod q
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    br a (r • b) = r • br a b
  br_smul_left : ∀ {p q} (r : K) (a : G.A p) (b : G.A q),
    letI := G.instACG p; letI := G.instMod p
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    br (r • a) b = r • br a b
  skew : ∀ {p q} (a : G.A p) (b : G.A q),
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    br a b = (if (p + bdeg n) * (q + bdeg n) = 0 then (-1 : K) else 1) •
      (cast (by congr 1; ring) (br b a))
  jacobi : ∀ {p q r} (a : G.A p) (b : G.A q) (c : G.A r),
    letI := G.instACG (p + q + r + bdeg n + bdeg n)
    letI := G.instMod (p + q + r + bdeg n + bdeg n)
    (if (p + bdeg n) * (r + bdeg n) = 0 then (1 : K) else -1) •
        cast (congrArg G.A (show p + (q + r + bdeg n) + bdeg n = p + q + r + bdeg n + bdeg n by ring)) (br a (br b c)) +
      (if (q + bdeg n) * (p + bdeg n) = 0 then (1 : K) else -1) •
        cast (congrArg G.A (show q + (r + p + bdeg n) + bdeg n = p + q + r + bdeg n + bdeg n by ring)) (br b (br c a)) +
      (if (r + bdeg n) * (q + bdeg n) = 0 then (1 : K) else -1) •
        cast (congrArg G.A (show r + (p + q + bdeg n) + bdeg n = p + q + r + bdeg n + bdeg n by ring)) (br c (br a b)) = 0
  leibniz : ∀ {p q r} (a : G.A p) (b : G.A q) (c : G.A r),
    letI := G.instACG (p + (q + r) + bdeg n)
    letI := G.instMod (p + (q + r) + bdeg n)
    br a (G.mul b c) =
      cast (by congr 1; ring) (G.mul (br a b) c) +
      (if (p + bdeg n) * q = 0 then (1 : K) else -1) •
        cast (by congr 1; ring) (G.mul b (br a c))

/-- Morphism of `P_n`-algebras (graded `K`-algebra hom preserving the shifted bracket). -/
structure ShiftedPoissonHom {K : Type*} [CommRing K] {n : ℕ} {G₁ G₂ : Z2CommAlg.{u} K}
    (P₁ : ShiftedPoissonStr n G₁) (P₂ : ShiftedPoissonStr n G₂) where
  map : ∀ p : ZMod 2, G₁.A p → G₂.A p
  map_add : ∀ {p} (a b : G₁.A p),
    letI := G₁.instACG p; letI := G₂.instACG p
    map p (a + b) = map p a + map p b
  map_smul : ∀ {p} (r : K) (a : G₁.A p),
    letI := G₁.instACG p; letI := G₁.instMod p
    letI := G₂.instACG p; letI := G₂.instMod p
    map p (r • a) = r • map p a
  map_mul : ∀ {p q} (a : G₁.A p) (b : G₁.A q),
    map (p + q) (G₁.mul a b) = G₂.mul (map p a) (map q b)
  map_one : map 0 G₁.one = G₂.one
  map_br : ∀ {p q} (a : G₁.A p) (b : G₁.A q),
    map (p + q + bdeg n) (P₁.br a b) = P₂.br (map p a) (map q b)

theorem main : (∀ n : ℕ, bdeg (n + 2) = bdeg n) ∧ (∀ (n : ℕ) (G : Z2CommAlg.{u} R), ∃ e : ShiftedPoissonStr n G ≃ ShiftedPoissonStr (n + 2) G, (∀ P {p q} (a : G.A p) (b : G.A q), letI := G.instACG (p + q + bdeg (n + 2)); letI := G.instMod (p + q + bdeg (n + 2)); (e P).br a b = μ • cast (congrArg G.A (show p + q + bdeg n = p + q + bdeg (n + 2) by unfold bdeg; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero])) (P.br a b)) ∧ (∀ P {p q} (a : G.A p) (b : G.A q), letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n); (e.symm P).br a b = μinv • cast (congrArg G.A (show p + q + bdeg (n + 2) = p + q + bdeg n by unfold bdeg; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero])) (P.br a b)) ∧ (∀ (G' : Z2CommAlg.{u} R) (P : ShiftedPoissonStr n G) (P' : ShiftedPoissonStr n G') (Q' : ShiftedPoissonStr (n + 2) G') (f : ∀ p : ZMod 2, G.A p → G'.A p), (∀ {p q} (a : G'.A p) (b : G'.A q), letI := G'.instMod (p + q + bdeg (n + 2)); Q'.br a b = μ • cast (congrArg G'.A (show p + q + bdeg n = p + q + bdeg (n + 2) by unfold bdeg; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero])) (P'.br a b)) → (∀ {p} (r : R) (a : G.A p), letI := G.instMod p; letI := G'.instMod p; f p (r • a) = r • f p a) → ((∀ {p q} (a : G.A p) (b : G.A q), f (p + q + bdeg n) (P.br a b) = P'.br (f p a) (f q b)) ↔ (∀ {p q} (a : G.A p) (b : G.A q), f (p + q + bdeg (n + 2)) ((e P).br a b) = Q'.br (f p a) (f q b))))) ∧ (∃ (G₀ : Z2CommAlg.{0} (Polynomial ℚ)) (P₀ : ShiftedPoissonStr.{0} 1 G₀), ∀ Q : ShiftedPoissonStr.{0} 1 G₀, ¬ ∀ {p q} (a : G₀.A p) (b : G₀.A q), letI := G₀.instMod (p + q + bdeg 1); P₀.br a b = (Polynomial.X : Polynomial ℚ) • Q.br a b) := by sorry

end OMA.S_mo_190611
