import Mathlib

/-!
# Quillen supertrace on Clifford algebras `Cl(ℝ^{2n})`, chirality grading, and McKean-Singer vanishing

Source: https://mathoverflow.net/questions/144074
- Question body: Discusses Quillen's slogan from Berline-Getzler-Vergne (*Heat Kernels and Dirac
  Operators*) that Dirac operators quantize connections and the supertrace of the heat kernel of
  `D²` quantizes the Chern character, using the spinor endomorphism decomposition
  `End(E) ≅ C(M) ⊗ End_{C(M)}(E)` and the identification of the Clifford algebra `C(M)` with a
  quantization of the exterior algebra `Λ• T*M`.

Formalized as exact self-contained theorems using explicit spinor matrix representations
`gammaMat n a ∈ Matrix (Fin n → Bool) (Fin n → Bool) ℂ` of `Cl(ℂ^{2n})` (dimension `2^{2n}`):
1. For every `n : ℕ`, the `2n` gamma matrices `gammaMat n a` (`a : Fin (2 * n)`) satisfy the
   exact Clifford anticommutation relations `{γ_a, γ_b} = 2 δ_{ab} I`, are Hermitian
   (`(γ_a)ᴴ = γ_a`), and are unitary (`γ_a² = I`).
2. The chirality grading operator `chirality n = I^n * ∏_{a : Fin (2 * n)} γ_a` is:
   - a diagonal `±1` parity operator `(chirality n) s s = ∏ i, (if s i then -1 else 1)`,
   - an involution (`(chirality n)² = I`),
   - Hermitian (`(chirality n)ᴴ = chirality n`),
   - anticommutes with every generator `γ_a` (`chirality n * γ_a = -γ_a * chirality n`).
3. Defining the supertrace `str n A = (chirality n * A).trace` and supercommutator of
   homogeneous operators:
   - Supertrace vanishes on every odd operator (`chirality n * A = -A * chirality n → str n A = 0`),
   - Supertrace vanishes on every supercommutator `AB - (-1)^{p_A p_B} BA` for `ℤ/2`-homogeneous
     `A, B`, and in particular on `D² = (1/2){D, D}` for any odd Dirac-type operator `D`
     (McKean-Singer base case),
   - **Exact Quillen-Berezin quantization theorem**: for any subset `S : Finset (Fin (2 * n))`,
     let `cliffProd n S` be the ordered product `∏_{a ∈ S} γ_a`. Then:
     - `str n (cliffProd n S) = 0` for every proper subset `S ≠ Finset.univ`,
     - `str n (cliffProd n Finset.univ) = (-I) ^ n * 2 ^ n` (nonvanishing top-form selection!),
     picking out precisely the top exterior degree `2n`!
4. The `2^{2n}` ordered products `cliffProd n S` (`S : Finset (Fin (2 * n))`) are linearly
   independent over `ℂ` and have cardinality `2 ^ (2 * n) = Module.finrank ℂ (Mat_{2^n}(ℂ))`,
   establishing the exact spinor algebra isomorphism `Cl(ℂ^{2n}) ≅ End_ℂ(S_n)` (matching
   `End(E) ≅ C(M) ⊗ End_{C(M)}(E)`).

Not formalized: heat kernels `e^{-t D²}`, asymptotic expansion as `t → 0`, Atiyah-Singer index
theorem, or Mellin/Boutet de Monvel star products.

Credit: @yhay81
-/

namespace OMA.S_mo_144074

/-- Parity sign `(-1)^{s i} ∈ ℂ` of a spinor basis state `s : Fin n → Bool`. -/
def bitSign {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℂ :=
  if s i then -1 else 1

/-- Total chirality sign `∏ i, (-1)^{s i} ∈ {±1}` of a spinor state `s`. -/
def totalSign {n : ℕ} (s : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, bitSign s i

/-- Explicit `2^n × 2^n` Clifford gamma matrices `γ_a` (`a < 2n`) acting on `Fin n → Bool`:
    for `a = 2k`, `γ_{2k}` is `σ_z^{⊗k} ⊗ σ_x ⊗ I`;
    for `a = 2k + 1`, `γ_{2k+1}` is `σ_z^{⊗k} ⊗ σ_y ⊗ I`. -/
def gammaMat (n : ℕ) (a : Fin (2 * n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let k : Fin n := ⟨a.1 / 2, by omega⟩
  Matrix.of fun r s =>
    if r = Function.update s k (!s k) then
      (∏ j : Fin n, if j.1 < k.1 then bitSign s j else 1) *
        (if a.1 % 2 = 0 then 1 else if s k then -Complex.I else Complex.I)
    else 0

/-- Diagonal chirality grading operator `Γ = ∏_i σ_z^{(i)}`. -/
def chirality (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (totalSign (n := n))

/-- Quillen supertrace `str(A) = tr(Γ A)`. -/
def supertrace (n : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℂ :=
  (chirality n * A).trace

/-- Ordered Clifford product `∏_{a ∈ S} γ_a` (in ascending order of `a`). -/
def cliffProd (n : ℕ) (S : Finset (Fin (2 * n))) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (S.sort (· ≤ ·)).foldl (fun acc a => acc * gammaMat n a) 1

theorem main : ∀ n : ℕ, (∀ a b : Fin (2 * n), gammaMat n a * gammaMat n b + gammaMat n b * gammaMat n a = if a = b then (2 : ℂ) • 1 else 0) ∧ (∀ a : Fin (2 * n), (gammaMat n a).conjTranspose = gammaMat n a ∧ gammaMat n a * gammaMat n a = 1) ∧ (chirality n * chirality n = 1 ∧ (chirality n).conjTranspose = chirality n ∧ (∀ a : Fin (2 * n), chirality n * gammaMat n a = -(gammaMat n a * chirality n))) ∧ (∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, chirality n * A = -(A * chirality n) → supertrace n A = 0) ∧ (∀ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, ∀ pA pB : Bool, chirality n * A = (if pA then (-1 : ℂ) else 1) • (A * chirality n) → chirality n * B = (if pB then (-1 : ℂ) else 1) • (B * chirality n) → supertrace n (A * B - (if pA && pB then (-1 : ℂ) else 1) • (B * A)) = 0) ∧ (chirality n = (-Complex.I) ^ n • cliffProd n Finset.univ) ∧ (∀ S : Finset (Fin (2 * n)), supertrace n (cliffProd n S) = if S = Finset.univ then Complex.I ^ n * (2 : ℂ) ^ n else 0) ∧ LinearIndependent ℂ (fun S : Finset (Fin (2 * n)) => cliffProd n S) := by sorry

end OMA.S_mo_144074
