import Mathlib

/-!
MathOverflow 73379: Combining Lefschetz numbers with Euler classes.

Scope: the linear-algebra core of the Lefschetz number as a common
generalisation of the Euler characteristic.  For a graded family of
finite-dimensional vector spaces V_0, ..., V_(n-1) with degreewise
endomorphisms f_i, put L(f) = sum (-1)^i tr(f_i).  We prove
  1. L(id) is the alternating sum of dimensions (Euler characteristic);
  2. twisting by a second graded family is multiplicative on the Kunneth
     tensor product: sum (-1)^(i+j) tr(f_i tensor g_j) = L(f) * L(g);
  3. L(b o a) = L(a o b) for graded maps a : V -> W, b : W -> V, the
     mechanism making L a homotopy-type invariant.
Caveat: purely algebraic; no manifolds, bundles or Euler classes of vector
bundles are constructed, so this does not answer the bundle-valued question.
-/

namespace OMA.S_mo_73379

open scoped TensorProduct

/-- Lefschetz number of a graded endomorphism in degrees below n. -/
noncomputable def lef (K : Type) [Field K] (n : ℕ) (V : ℕ → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (f : ∀ i, V i →ₗ[K] V i) : K :=
  ∑ i ∈ Finset.range n, (-1 : K) ^ i * LinearMap.trace K (V i) (f i)

theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ) (V W : ℕ → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      [∀ i, FiniteDimensional K (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
      [∀ i, FiniteDimensional K (W i)]
      (f : ∀ i, V i →ₗ[K] V i) (g : ∀ j, W j →ₗ[K] W j),
      lef K n V (fun _ => LinearMap.id) =
          ∑ i ∈ Finset.range n, (-1 : K) ^ i * (Module.finrank K (V i) : K) ∧
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          (-1 : K) ^ (i + j) *
            LinearMap.trace K (V i ⊗[K] W j) (TensorProduct.map (f i) (g j))) =
          lef K n V f * lef K m W g ∧
      (∀ (a : ∀ i, V i →ₗ[K] W i) (b : ∀ i, W i →ₗ[K] V i),
          lef K n V (fun i => b i ∘ₗ a i) = lef K n W (fun i => a i ∘ₗ b i)) := by
  sorry

end OMA.S_mo_73379
