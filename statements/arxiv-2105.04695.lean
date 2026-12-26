import Mathlib

/-!
# Known cases of the Hodge conjecture: self-products of the Gaussian elliptic curve

Source: https://arxiv.org/abs/2105.04695

We formalize the rational cohomology algebra `H•(E^n, ℚ) ≅ ⋀•(ℚ^{2n})`, its complexification
`H•(E^n, ℂ) ≅ ⋀•(ℂ^{2n})`, and the Hodge decomposition subspaces `H^{p,q}(E^n)` for the
`n`-fold self-product `E^n` of the Gaussian elliptic curve `E = ℂ / ℤ[i]`.

We state the Tate–Murasaki theorem (a foundational known case of the Hodge conjecture for
abelian varieties): for every dimension `n : ℕ` and every codimension `k : ℕ`, the space of
rational Hodge classes `Hdg^k(E^n) = H•(E^n, ℚ) ∩ H^{k,k}(E^n)` coincides with the `ℚ`-span of
`k`-fold cup products of the explicit `(1,1)` algebraic divisor classes `α_{ab}, β_{ab}`, and
equivalently with the `ℚ`-span of `k`-fold cup products of `Hdg^1(E^n)`.
-/

namespace OMA.S_arxiv_2105_04695

/-- Rational `H^1(E^n, ℚ)` with basis `dx_j` (`Sum.inl j`) and `dy_j` (`Sum.inr j`). -/
abbrev H1Q (n : ℕ) := Fin n ⊕ Fin n → ℚ

/-- Complex `H^1(E^n, ℂ)` with basis `dx_j` (`Sum.inl j`) and `dy_j` (`Sum.inr j`). -/
abbrev H1C (n : ℕ) := Fin n ⊕ Fin n → ℂ

/-- The rational cohomology exterior algebra `H•(E^n, ℚ) = ⋀•_ℚ H^1(E^n, ℚ)`. -/
abbrev CohomQ (n : ℕ) := ExteriorAlgebra ℚ (H1Q n)

/-- The complex cohomology exterior algebra `H•(E^n, ℂ) = ⋀•_ℂ H^1(E^n, ℂ)`. -/
abbrev CohomC (n : ℕ) := ExteriorAlgebra ℂ (H1C n)

/-- The basis 1-form `dx_j ∈ H^1(E^n, ℚ)`. -/
noncomputable def dxQ (n : ℕ) (j : Fin n) : CohomQ n :=
  ExteriorAlgebra.ι ℚ (Pi.single (Sum.inl j) 1)

/-- The basis 1-form `dy_j ∈ H^1(E^n, ℚ)`. -/
noncomputable def dyQ (n : ℕ) (j : Fin n) : CohomQ n :=
  ExteriorAlgebra.ι ℚ (Pi.single (Sum.inr j) 1)

/-- Complexification of 1-forms `H^1(E^n, ℚ) →ₗ[ℚ] H^1(E^n, ℂ)`. -/
def castH1 (n : ℕ) : H1Q n →ₗ[ℚ] H1C n where
  toFun v i := (v i : ℂ)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp [Rat.smul_def]

/-- The canonical `ℚ`-algebra homomorphism `H•(E^n, ℚ) →ₐ[ℚ] H•(E^n, ℂ)`. -/
noncomputable def complexify (n : ℕ) : CohomQ n →ₐ[ℚ] CohomC n :=
  ExteriorAlgebra.lift ℚ
    ⟨(ExteriorAlgebra.ι ℂ).restrictScalars ℚ |>.comp (castH1 n),
      fun m => ExteriorAlgebra.ι_sq_zero (castH1 n m)⟩

/-- The `(1,0)`-form `dz_j = dx_j + i dy_j ∈ H^{1,0}(E^n)`. -/
noncomputable def dzC (n : ℕ) (j : Fin n) : CohomC n :=
  complexify n (dxQ n j) + Complex.I • complexify n (dyQ n j)

/-- The `(0,1)`-form `d\bar{z}_j = dx_j - i dy_j ∈ H^{0,1}(E^n)`. -/
noncomputable def dbarzC (n : ℕ) (j : Fin n) : CohomC n :=
  complexify n (dxQ n j) - Complex.I • complexify n (dyQ n j)

/-- The Hodge `(p,q)`-subspace `H^{p,q}(E^n) ⊆ H•(E^n, ℂ)`. -/
noncomputable def hodgeSubspace (n p q : ℕ) : Submodule ℂ (CohomC n) :=
  Submodule.span ℂ
    { x | ∃ (a : Fin p → Fin n) (b : Fin q → Fin n),
        x = (List.ofFn (fun r => dzC n (a r))).prod *
            (List.ofFn (fun r => dbarzC n (b r))).prod }

/-- The `ℚ`-subspace of rational Hodge classes `Hdg^k(E^n) = H•(E^n, ℚ) ∩ H^{k,k}(E^n)`. -/
noncomputable def hodgeClasses (n k : ℕ) : Submodule ℚ (CohomQ n) :=
  ((hodgeSubspace n k k).restrictScalars ℚ).comap (complexify n).toLinearMap

/-- The explicit `(1,1)` divisor class `α_{a,b} = dx_a ∧ dx_b + dy_a ∧ dy_b`. -/
noncomputable def alphaClass (n : ℕ) (a b : Fin n) : CohomQ n :=
  dxQ n a * dxQ n b + dyQ n a * dyQ n b

/-- The explicit `(1,1)` divisor class `β_{a,b} = dy_a ∧ dx_b - dx_a ∧ dy_b`. -/
noncomputable def betaClass (n : ℕ) (a b : Fin n) : CohomQ n :=
  dyQ n a * dxQ n b - dxQ n a * dyQ n b

/-- The generating set of explicit `(1,1)` algebraic divisor classes on `E^n`. -/
def divisorCycleClasses (n : ℕ) : Set (CohomQ n) :=
  { x | ∃ a b : Fin n, x = alphaClass n a b ∨ x = betaClass n a b }

/-- The `ℚ`-span of `k`-fold cup products of classes from `S ⊆ H•(E^n, ℚ)`. -/
def kFoldProductSpan (n k : ℕ) (S : Set (CohomQ n)) : Submodule ℚ (CohomQ n) :=
  Submodule.span ℚ
    { x | ∃ f : Fin k → CohomQ n, (∀ r, f r ∈ S) ∧ x = (List.ofFn f).prod }

/-- Hodge conjecture for self-products `E^n` of the Gaussian elliptic curve `E = ℂ / ℤ[i]`:
for all `n, k : ℕ`, the rational Hodge classes `Hdg^k(E^n)` equal both the `ℚ`-span of `k`-fold
cup products of the explicit `(1,1)` algebraic divisor classes `α_{a,b}, β_{a,b}` and the
`ℚ`-span of `k`-fold cup products of `Hdg^1(E^n)`. -/
theorem main :
    ∀ n k : ℕ,
      hodgeClasses n k = kFoldProductSpan n k (divisorCycleClasses n) ∧
      hodgeClasses n k = kFoldProductSpan n k (hodgeClasses n 1 : Set (CohomQ n)) := by
  sorry

end OMA.S_arxiv_2105_04695
