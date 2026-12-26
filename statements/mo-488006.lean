import Mathlib

namespace OMA.S_mo_488006

/-!
Algebraic reason for using ℚ coefficients in positive S^1-equivariant symplectic
homology capacities c_k (Gutt & Hutchings, Proposition 3.1):

In equivariant Morse-Bott / S^1-equivariant symplectic homology, a k-fold cover of a
simple Reeb orbit γ has isotropy group ℤ/kℤ. Over a commutative coefficient ring R,
the homology of the classifying space B(ℤ/kℤ) in positive degrees is annihilated by k,
and the transfer/averaging map (or Gysin/U-map weight on a k-fold covered orbit) acts
as multiplication by k on R:
1. Over ℚ (characteristic 0, field): multiplication by every positive integer k ≥ 1
   is an isomorphism (invertible), so the orbit multiplicity never kills a generator
   and the filtration-jump detection of Reeb-orbit actions holds unconditionally.
2. Over ℤ: multiplication by k ≥ 2 is injective (no zero-divisors) but NOT surjective
   (its cokernel is ℤ/kℤ, nontrivial k-torsion), explaining why torsion appears in
   integral S^1-equivariant symplectic homology.
3. Over a finite field 𝔽_p = ZMod p: multiplication by k is an isomorphism if and only
   if ¬ (p ∣ k), and vanishes identically when p ∣ k — directly exhibiting the
   characteristic-p obstruction for p-fold covered Reeb orbits.
4. Abstract persistence-module capacity c_k(V) = inf { L ∈ ℝ | s_k ∈ im(V^L → V^∞) }:
   monotonicity and exact action-spectrum jump criterion (if V^{L₁} → V^{L₂} is
   surjective / an isomorphism, the capacity cannot lie strictly between L₁ and L₂).
-/

/-- Abstract filtered persistence module indexed by ℝ (modeling filtered positive
S^1-equivariant symplectic homology CH^{S^1, +, L}(X; R)). -/
structure FilteredMod (R : Type*) [CommRing R] where
  /-- Filtered group at action level L. -/
  V : ℝ → Type
  [addComm : ∀ L, AddCommGroup (V L)]
  [mod : ∀ L, Module R (V L)]
  /-- Inclusion-induced map V^{L₁} → V^{L₂} for L₁ ≤ L₂. -/
  trans : ∀ {L₁ L₂ : ℝ}, L₁ ≤ L₂ → V L₁ →ₗ[R] V L₂
  /-- Transitivity of transition maps. -/
  trans_comp : ∀ {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≤ L₂) (h₂ : L₂ ≤ L₃),
    (trans h₂).comp (trans h₁) = trans (le_trans h₁ h₂)

instance (priority := 100) instFilteredVAddComm {R : Type*} [CommRing R]
    (F : FilteredMod R) (L : ℝ) : AddCommGroup (F.V L) :=
  F.addComm L

instance (priority := 100) instFilteredVMod {R : Type*} [CommRing R]
    (F : FilteredMod R) (L : ℝ) : Module R (F.V L) :=
  F.mod L

/-- Action-window support predicate: a capacity threshold holds at level L if the
distinguished class is hit from V^L via a chosen target map. -/
def ReachedAt {R : Type*} [CommRing R] (F : FilteredMod R)
    (target : Type*) [AddCommGroup target] [Module R target]
    (toInf : ∀ L, F.V L →ₗ[R] target)
    (hcompat : ∀ {L₁ L₂ : ℝ} (h : L₁ ≤ L₂), (toInf L₂).comp (F.trans h) = toInf L₁)
    (x : target) (L : ℝ) : Prop :=
  x ∈ LinearMap.range (toInf L)

/-- Multiplication-by-k linear endomorphism on a ring R, modeling the orbit-multiplicity
transfer / averaging operator of a k-fold covered Reeb orbit. -/
def multBy (R : Type*) [CommRing R] (k : ℕ) : R →ₗ[R] R :=
  (k : R) • LinearMap.id

/-- Core algebraic comparison of coefficient rings (ℚ vs. ℤ vs. ZMod p) and filtered
action-jump detection for Gutt-Hutchings S^1-equivariant capacities. -/
theorem main :
    -- (1) Over ℚ: for every positive orbit multiplicity k ≥ 1, multiplication by k
    -- is bijective (no torsion, no vanishing).
    (∀ k : ℕ, 0 < k → Function.Bijective (multBy ℚ k)) ∧
    -- (2) Over ℤ: for every k ≥ 2, multiplication by k is injective but NOT surjective
    -- (1 is not in its range, giving nontrivial ℤ/kℤ torsion).
    (∀ k : ℕ, 2 ≤ k →
      Function.Injective (multBy ℤ k) ∧ ¬ Function.Surjective (multBy ℤ k)) ∧
    -- (3) Over ZMod p (p prime): multiplication by k is bijective iff ¬ (p ∣ k).
    (∀ (p k : ℕ) [Fact p.Prime],
      Function.Bijective (multBy (ZMod p) k) ↔ ¬ p ∣ k) ∧
    -- (4) Over ZMod p (p prime): when p ∣ k, the multiplicity operator vanishes identically.
    (∀ (p k : ℕ) [Fact p.Prime], p ∣ k → multBy (ZMod p) k = 0) ∧
    -- (5) Filtered persistence monotonicity and isomorphism-window stability:
    -- if F.trans h : V^{L₁} → V^{L₂} is surjective (e.g. no Reeb orbit has action in (L₁, L₂]),
    -- then a class x is reached at L₁ if and only if it is reached at L₂.
    (∀ {R : Type*} [CommRing R] (F : FilteredMod R)
      (target : Type*) [AddCommGroup target] [Module R target]
      (toInf : ∀ L, F.V L →ₗ[R] target)
      (hcompat : ∀ {L₁ L₂ : ℝ} (h : L₁ ≤ L₂), (toInf L₂).comp (F.trans h) = toInf L₁)
      (x : target) {L₁ L₂ : ℝ} (h : L₁ ≤ L₂),
      (ReachedAt F target toInf hcompat x L₁ → ReachedAt F target toInf hcompat x L₂) ∧
      (Function.Surjective (F.trans h) →
        (ReachedAt F target toInf hcompat x L₁ ↔ ReachedAt F target toInf hcompat x L₂))) := by
  sorry

end OMA.S_mo_488006
