import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3

-- Reduction wp-quantum-unique-ergodicity-conjecture.R3.H1.R2 of step wp-quantum-unique-ergodicity-conjecture.R3.H1
-- Credit: @erubboli

/-!
A compact resolvent on a sufficiently regular Hilbert space suffices.
The intended model is a high Sobolev space, with J its continuous map to
continuous functions and T the inverse of 1 minus the Laplacian. No
spectral basis, kernel or smoothing estimates for eigenfunction sums are
part of the inputs.

Approximate a preimage of a smooth function in the Hilbert space, then
apply J after T. This order avoids differentiating a rescaled function,
and zero eigenvalues of T contribute zero automatically. No curvature
assumption or claim about quantum limits is involved here.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2

open Manifold Module.End OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

/-- Existence of a compact symmetric solution operator for the shifted
Poisson equation. Its outputs include all smooth test functions. -/
def H1 : Prop :=
  ∀ (d e : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (J : H →L[ℝ] C(M, ℝ)) (T : H →L[ℝ] H),
      IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
        ∃ u, ∀ x, J (T u) x = a x) ∧
      ∀ v : H, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 (J (T v)) ∧
        ∀ x : M, let chart := chartAt (Coordinates d) x
          laplaceBeltrami (embed ∘ chart.symm) (J (T v) ∘ chart.symm) (chart x) =
            J (T v) x - J v x

/-- Elliptic regularity for a classical solution of the eigenvalue equation. -/
def H2 : Prop :=
  ∀ (d e : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ (f : M → ℝ) (energy : ℝ), ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 f →
      (∀ x : M, let chart := chartAt (Coordinates d) x
        laplaceBeltrami (embed ∘ chart.symm) (f ∘ chart.symm) (chart x) = -(energy * f x)) →
      ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f

/-- Rigidity at nonpositive energies on a closed connected manifold. -/
def H3 : Prop :=
  ∀ (d e : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ (f : M → ℝ) (energy : ℝ), energy ≤ 0 → IsLaplaceEigenfunction (d := d) embed f energy →
      ∃ b : ℝ, ∀ x, f x = b

lemma dense_eigen {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    Dense (↑(⨆ μ : ℝ, eigenspace (T : Module.End ℝ H) μ) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs

lemma combine {M : Type} (P : (M → ℝ) → ℝ → Prop)
    {m n : ℕ} (ψ : Fin m → M → ℝ) (φ : Fin n → M → ℝ)
    (l : Fin m → ℝ) (r : Fin n → ℝ)
    (hψ : ∀ j, P (ψ j) (l j)) (hφ : ∀ j, P (φ j) (r j)) :
    ∀ j, P (Fin.append ψ φ j) (Fin.append l r j) := by
  intro j
  cases j using Fin.addCases with
  | left i => simpa using hψ i
  | right i => simpa using hφ i

lemma synthesize {M H : Type} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (J : H →L[ℝ] C(M, ℝ)) (P : (M → ℝ) → ℝ → Prop)
    (h : ∀ (μ : ℝ) (v : H), T v = μ • v →
      (∃ b : ℝ, ∀ x, J (T v) x = b) ∨ ∃ t, P (J (T v)) t)
    (w : H) (hw : w ∈ ⨆ μ : ℝ, eigenspace (T : Module.End ℝ H) μ) :
    ∃ (n : ℕ) (b : ℝ) (ψ : Fin n → M → ℝ) (l : Fin n → ℝ),
      (∀ j, P (ψ j) (l j)) ∧ ∀ x, J (T w) x = b + ∑ j, ψ j x := by
  refine Submodule.iSup_induction _ (motive := fun w =>
    ∃ (n : ℕ) (b : ℝ) (ψ : Fin n → M → ℝ) (l : Fin n → ℝ),
      (∀ j, P (ψ j) (l j)) ∧ ∀ x, J (T w) x = b + ∑ j, ψ j x) hw ?_ ?_ ?_
  · intro μ v hv
    rcases h μ v (mem_eigenspace_iff.mp hv) with ⟨b, hb⟩ | ⟨t, ht⟩
    · exact ⟨0, b, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp [hb x]⟩
    · exact ⟨1, 0, fun _ => J (T v), fun _ => t, fun _ => ht, fun x => by simp⟩
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp⟩
  · intro v u hv hu
    obtain ⟨m, a, ψ, l, hψ, hv⟩ := hv
    obtain ⟨n, b, φ, r, hφ, hu⟩ := hu
    refine ⟨m+n, a+b, Fin.append ψ φ, Fin.append l r, combine P ψ φ l r hψ hφ, ?_⟩
    intro x
    rw [map_add, map_add, ContinuousMap.add_apply, hv x, hu x, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

theorem main : H1 → H2 → H3 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3.H1 := by
  intro resolvent regular rigid d e M _ _ _ _ _ _ _ embed hemb a ha ε hε
  obtain ⟨H, hnorm, hinner, hcomplete, J, T, hc, hs, hrange, hsolve⟩ := resolvent d e M embed hemb
  obtain ⟨u, hu⟩ := hrange a ha
  let P (f : M → ℝ) (t : ℝ) := 0 < t ∧ IsLaplaceEigenfunction (d := d) embed f t
  have single (μ : ℝ) (v : H) (hv : T v = μ • v) :
      (∃ b : ℝ, ∀ x, J (T v) x = b) ∨ ∃ t, P (J (T v)) t := by
    by_cases hm : μ = 0
    · exact Or.inl ⟨0, fun x => by simp [hv, hm]⟩
    let t := μ⁻¹ - 1
    obtain ⟨hd, hpoisson⟩ := hsolve v
    have heq : ∀ x : M, let chart := chartAt (Coordinates d) x
        laplaceBeltrami (embed ∘ chart.symm) (J (T v) ∘ chart.symm) (chart x) = -(t * J (T v) x) := by
      intro x
      refine (hpoisson x).trans ?_
      rw [hv, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      unfold t
      field_simp
      ring
    have heig : IsLaplaceEigenfunction (d := d) embed (J (T v)) t :=
      ⟨regular d e M embed hemb _ t hd heq, heq⟩
    rcases lt_or_ge 0 t with ht | ht
    · exact Or.inr ⟨t, ht, heig⟩
    exact Or.inl (rigid d e M embed hemb _ _ ht heig)
  have hop : IsOpen {w : H | dist (J (T u)) (J (T w)) < ε} :=
    isOpen_lt (continuous_const.dist (J.continuous.comp T.continuous)) continuous_const
  obtain ⟨w, hw, hclose⟩ := (dense_eigen T hc hs).exists_mem_open hop ⟨u, by simpa using hε⟩
  obtain ⟨n, b, ψ, l, hψ, hw'⟩ := synthesize T J P single w hw
  refine ⟨n, b, fun _ => 1, ψ, l, fun j => (hψ j).1, fun j => (hψ j).2, ?_⟩
  intro x
  simp only [one_mul, ← hw' x, ← hu x, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hclose

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2
