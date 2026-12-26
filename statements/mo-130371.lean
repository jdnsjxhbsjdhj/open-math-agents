/-
Type-A Peterson varieties: regular nilpotent N(F_i) ⊂ F_{i+1}, fibers, and semismallness

Source: https://mathoverflow.net/questions/130371
The question describes type-A Peterson varieties as the subvarieties of the
full flag variety Fl(n) consisting of complete flags (F_i) with N(F_i) ⊂ F_{i+1}
for a regular nilpotent endomorphism N of C^n, and asks whether (semi-)small
resolutions exist.

We formalize the exact linear-algebraic and dimension-theoretic structure of
type-A Peterson varieties:
1. Regular nilpotent Jordan block N_n = regNilp k n over any field k:
   - N_n^n = 0 (nilpotent of order n),
   - for n >= 1, N_n^{n-1} ≠ 0 (maximal nilpotency index: regular!),
   - for n >= 1, dim_k ker(N_n) = 1, spanned by the standard basis vector e_0.
2. Exact Peterson variety condition N(F_i) ⊂ F_{i+1} for n = 2 and n = 3:
   - For n = 2, EVERY 1-dimensional subspace F_1 ⊂ k^2 satisfies N_2(F_1) ⊂ k^2 = F_2
     (so Pet_2 = P^1!).
   - For n = 3, define IsPet3 N v F_2 := v ∈ F_2 ∧ N v ∈ F_2 ∧ finrank F_2 = 2.
     Prove the exact fiber dichotomy of the projection Pet_3 -> P(k^3):
     * Over every [v] with v = (a, b, c) and (b, c) ≠ (0, 0) (i.e. v ∉ ker N_3),
       v and N_3 v are linearly independent, so F_2 = span{v, N_3 v} is the UNIQUE
       2-plane making (span{v}, F_2) a Peterson flag!
     * Over [e_0] = [(1, 0, 0)] ∈ P(ker N_3), N_3 e_0 = 0, so EVERY 2-plane F_2 ⊂ k^3
       containing e_0 gives a Peterson flag (a full P^1 fiber!).
3. Exact Goresky-MacPherson semismallness and smallness criteria:
   For a morphism f : Y -> X with stratum codimension c and fiber dimension d,
   define IsSemismall c d := 2 * d ≤ c and IsSmall c d := 0 < c → 2 * d < c.
   - A 1-dimensional fiber over a point is semismall iff dim X >= 2 and small
     iff dim X >= 3.
   - For a surface (dim = 2, such as Pet_3 = Bl_pt? dim Pet_3 = 2), a 1-dimensional
     fiber over a 0-dimensional stratum (codim = 2) is strictly semismall (2*1 = 2)
     and NOT small!
   - For any n >= 1, dim Fl(n) = n*(n-1)/2 and dim Pet_n = n - 1, so
     codim_{Fl(n)}(Pet_n) = (n-1)*(n-2)/2 (0 for n=2, 1 for n=3, 3 for n=4).

Not formalized: existence or non-existence of (semi-)small resolutions of Pet_n
for general n >= 4 (noted as likely open in the MO comment).

Conventions: Explicit universe u; matrices via Matrix (Fin n) (Fin n) k;
subspaces via Submodule k (Fin n -> k).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_130371

universe u

/-- Standard regular nilpotent Jordan block N_n with (N_n)_{i,j} = 1 iff i + 1 = j. -/
def regNilp (k : Type u) [CommRing k] (n : ℕ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i.1 + 1 = j.1 then 1 else 0

/-- Peterson flag condition in Fl(3) for a line spanned by v and a 2-plane F₂. -/
def IsPet3 {k : Type u} [Field k] (N : Matrix (Fin 3) (Fin 3) k)
    (v : Fin 3 → k) (F₂ : Submodule k (Fin 3 → k)) : Prop :=
  v ∈ F₂ ∧ N.mulVec v ∈ F₂ ∧ Module.finrank k F₂ = 2

/-- Goresky-MacPherson semismallness inequality 2 * fiberDim ≤ codim. -/
def IsSemismall (codim fiberDim : ℕ) : Prop := 2 * fiberDim ≤ codim

/-- Goresky-MacPherson smallness inequality 2 * fiberDim < codim for positive codim. -/
def IsSmall (codim fiberDim : ℕ) : Prop := 0 < codim → 2 * fiberDim < codim

theorem main : (∀ (k : Type u) [Field k] (n : ℕ), regNilp k n ^ n = 0 ∧ (1 ≤ n → regNilp k n ^ (n - 1) ≠ 0) ∧ (1 ≤ n → Module.finrank k (LinearMap.ker (regNilp k n).mulVecLin) = 1)) ∧ (∀ (k : Type u) [Field k] (F₁ : Submodule k (Fin 2 → k)), F₁.map (regNilp k 2).mulVecLin ≤ ⊤) ∧ (∀ (k : Type u) [Field k] (v : Fin 3 → k), (v 1 ≠ 0 ∨ v 2 ≠ 0) → ∃! F₂ : Submodule k (Fin 3 → k), IsPet3 (regNilp k 3) v F₂) ∧ (∀ (k : Type u) [Field k] (F₂ : Submodule k (Fin 3 → k)), Module.finrank k F₂ = 2 → ((![1, 0, 0] : Fin 3 → k) ∈ F₂ ↔ IsPet3 (regNilp k 3) ![1, 0, 0] F₂)) ∧ (∀ (dimX : ℕ), (IsSemismall dimX 1 ↔ 2 ≤ dimX) ∧ (0 < dimX → (IsSmall dimX 1 ↔ 3 ≤ dimX)) ∧ (IsSemismall 2 1 ∧ ¬ IsSmall 2 1)) ∧ (∀ n : ℕ, 1 ≤ n → (n : ℤ) * (n - 1) / 2 - (n - 1) = ((n : ℤ) - 1) * (n - 2) / 2) := by sorry

end OMA.S_mo_130371
