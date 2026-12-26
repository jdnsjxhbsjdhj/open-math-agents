import Mathlib

/- The connecting map of the Euler sequence is cup product with the hyperplane class, in Cech form. K is the function field of the projective manifold, tangent vectors are C derivations of K, and h i is the local generator of O(1) on the i th open set. The weight zero vector fields on the punctured cone form K times Der, with local splitting on chart i given by the horizontal lift v maps to (v(h i) divided by h i, v). Lifting a Cech cocycle theta of tangent fields by these splittings and applying the differential gives exactly the cup product of the dlog cocycle of the transition functions h j divided by h i, the first Chern class of O(1), with theta. Any other lift changes the result by a coboundary. Sections on intersections are compared inside the generic fibre; Serre duality identifications are not part of the statement. -/
namespace OMA.S_mo_220634

variable {K : Type} [Field K] [Algebra ℂ K]

def Cochain (ι : Type) (M : Type) (n : ℕ) := (Fin (n + 1) → ι) → M

def d {ι M : Type} [AddCommGroup M] {n : ℕ} (c : (Fin (n + 1) → ι) → M) : (Fin (n + 2) → ι) → M :=
  fun σ => ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • c (σ ∘ k.succAbove)

def dlog (f : Kˣ) (v : Derivation ℂ K K) : K := v f / f

def c1 {ι : Type} (h : ι → Kˣ) (i j : ι) (v : Derivation ℂ K K) : K := dlog (h j / h i) v

def split {ι : Type} (h : ι → Kˣ) (i : ι) (v : Derivation ℂ K K) : K × Derivation ℂ K K :=
  (dlog (h i) v, v)

def cup {ι : Type} (h : ι → Kˣ) {n : ℕ} (θ : (Fin (n + 1) → ι) → Derivation ℂ K K) : (Fin (n + 2) → ι) → K :=
  fun σ => c1 h (σ 0) (σ 1) (θ (σ ∘ Fin.succ))

theorem main : ∀ (K : Type) [Field K] [Algebra ℂ K] (ι : Type) (h : ι → Kˣ),
    (∀ i j (v : Derivation ℂ K K), split h j v - split h i v = (c1 h i j v, 0)) ∧
    (∀ i j k (v : Derivation ℂ K K), c1 h j k v - c1 h i k v + c1 h i j v = 0) ∧
    (∀ (n : ℕ) (θ : (Fin (n + 1) → ι) → Derivation ℂ K K), d θ = 0 →
      d (fun σ => split h (σ 0) (θ σ)) = (fun σ => (cup h θ σ, (0 : Derivation ℂ K K))) ∧
      d (cup h θ) = 0 ∧
      (∀ L : (Fin (n + 1) → ι) → K × Derivation ℂ K K, (∀ σ, (L σ).2 = θ σ) →
        ∃ a : (Fin (n + 1) → ι) → K, d L = fun σ => (cup h θ σ + d a σ, (0 : Derivation ℂ K K)))) := by
  sorry

end OMA.S_mo_220634
