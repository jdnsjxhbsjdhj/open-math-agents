import Mathlib

/-!
# A calculation with synthetic spectra (Strickland's `H^*(A)` decomposition & `ν(X)(A)` truncation)

Source: https://mathoverflow.net/questions/506974

For Pstrągowski's `MU`-synthetic spectra and `X = fib(Sq² : H → Σ² H)`, `Y = fib((Sq²)² : H → Σ⁴ H)`
(with `H = H𝔽₂`), Neil Strickland's calculation of `ν(X)(A)` for `A ∈ Sp^{fe}` rests on three
structural facts, formalized here:

1. **Adem vanishing on `Sp^{fe}`**: Since `H^*(A)` is concentrated in even degrees, any
   degree-`+1` operation `Sq¹` vanishes on `H^*(A)`, and hence any degree-`+2` operation `Sq²`
   satisfying the Adem relation `(Sq²)² = Sq¹ Sq² Sq¹` satisfies `(Sq²)² = 0` on `H^*(A)`.
2. **Homogeneous basis decomposition of `(H^*(A), Sq²)`**: For any bounded finitely-graded
   finite-dimensional vector space `W = ⨁_{k < N} W_k` over a field `K` (modeling `H^{2k}(A)`)
   equipped with a degree-`+1` square-zero linear operator `D` (modeling `Sq² : H^{2k} → H^{2k+2}`),
   there exist finite index types `ιA, ιC` and homogeneous elements `a : ιA → W`, `c : ιC → W`
   with `D (D (a i)) = 0` and `D (c j) = 0` such that the family
   `a_1, …, a_n, D(a_1), …, D(a_n), c_1, …, c_m` forms a `K`-basis of `W`.
3. **Connective cover truncation and `(-2)`-connectivity of `ν(X)(A)`**:
   For the homotopy-group supports of `X = fib(Sq²)` (degrees `{0, 1}`) and `Y = fib((Sq²)²)`
   (degrees `{0, 3}`), the connective cover `(Σ^{-d} X)_{≥ 0}` vanishes for every even `d ≥ 2`
   (in particular `d = 2`), `(Σ^{-d-2} Y)_{≥ 0}` is supported in `{1}` when `d = 0` and vanishes
   for even `d ≥ 2`, and adding `Σ^{-1} H` (supported at `-1`) for `|c_j| = 2` yields a spectrum
   supported in `[-1, ∞)` (i.e., `(-2)`-connected).
-/

namespace OMA.S_mo_506974

/-- A bounded internal `ℕ`-grading of a `K`-vector space `W` supported in degrees `< N`. -/
structure IsBoundedGrading {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (N : ℕ) (grad : ℕ → Submodule K W) : Prop where
  vanish : ∀ k ≥ N, grad k = ⊥
  span_top : (⨆ k, grad k) = ⊤
  disjoint_rest : ∀ k, Disjoint (grad k) (⨆ (j : ℕ) (_ : j ≠ k), grad j)

/-- A degree-`+1` square-zero operator on a graded space (modeling `Sq² : H^{2k} → H^{2k+2}`). -/
structure IsDegOneSquareZero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (grad : ℕ → Submodule K W) (D : W →ₗ[K] W) : Prop where
  maps_deg : ∀ k x, x ∈ grad k → D x ∈ grad (k + 1)
  sq_zero : ∀ x, D (D x) = 0

/-- Support of `π_*(H)` for `H = H𝔽₂`. -/
def suppH (k : ℤ) : Prop := k = 0

/-- Support of `π_*(X)` for `X = fib(Sq² : H → Σ² H)`. -/
def suppX (k : ℤ) : Prop := k = 0 ∨ k = 1

/-- Support of `π_*(Y)` for `Y = fib((Sq²)² : H → Σ⁴ H)`. -/
def suppY (k : ℤ) : Prop := k = 0 ∨ k = 3

/-- Homotopy-group support of `Σ^d E`: `π_k(Σ^d E) = π_{k - d}(E)`. -/
def shiftSupp (d : ℤ) (S : ℤ → Prop) (k : ℤ) : Prop := S (k - d)

/-- Homotopy-group support of the connective cover `E_{≥ 0}`. -/
def connCover (S : ℤ → Prop) (k : ℤ) : Prop := 0 ≤ k ∧ S k

/-- Homotopy-group support of Strickland's conjectural `ν(X)(A)` given even degrees `degA, degC`. -/
def nuXASupp {ιA ιC : Type*} (degA : ιA → ℤ) (degC : ιC → ℤ) (k : ℤ) : Prop :=
  (∃ i, connCover (shiftSupp (-(degA i) - 2) suppY) k) ∨
  (∃ j, connCover (shiftSupp (-(degC j)) suppX) k) ∨
  (∃ j, degC j = 2 ∧ shiftSupp (-1) suppH k)

theorem main :
    (∀ (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
      (Sq1 : ∀ k, V k →ₗ[ZMod 2] V (k + 1))
      (Sq2 : ∀ k, V k →ₗ[ZMod 2] V (k + 2)),
      (∀ k : ℤ, ¬ Even k → Subsingleton (V k)) →
      (∀ k (x : V k), Sq2 (k + 2) (Sq2 k x) =
        cast (by congr 1; ring) (Sq1 (k + 1 + 2) (Sq2 (k + 1) (Sq1 k x)))) →
      ∀ k (x : V k), Sq2 (k + 2) (Sq2 k x) = 0) ∧
    (∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (N : ℕ) (grad : ℕ → Submodule K W) (D : W →ₗ[K] W),
      IsBoundedGrading N grad →
      IsDegOneSquareZero grad D →
      ∃ (ιA ιC : Type) (_ : Fintype ιA) (_ : Fintype ιC)
        (degA : ιA → ℕ) (degC : ιC → ℕ)
        (a : ιA → W) (c : ιC → W),
        (∀ i, a i ∈ grad (degA i)) ∧
        (∀ j, c j ∈ grad (degC j)) ∧
        (∀ i, D (D (a i)) = 0) ∧
        (∀ j, D (c j) = 0) ∧
        Nonempty (Module.Basis ((ιA ⊕ ιA) ⊕ ιC) K W) ∧
        LinearIndependent K (Sum.elim (Sum.elim a (fun i => D (a i))) c) ∧
        Submodule.span K (Set.range (Sum.elim (Sum.elim a (fun i => D (a i))) c)) = ⊤) ∧
    ((∀ d : ℤ, 2 ≤ d → ∀ k : ℤ, ¬ connCover (shiftSupp (-d) suppX) k) ∧
     (∀ d : ℤ, 0 ≤ d → Even d →
        (∀ k : ℤ, connCover (shiftSupp (-d - 2) suppY) k ↔ (d = 0 ∧ k = 1))) ∧
     (∀ (ιA ιC : Type) (degA : ιA → ℤ) (degC : ιC → ℤ) (k : ℤ),
        nuXASupp degA degC k → -1 ≤ k)) := by
  sorry

end OMA.S_mo_506974
