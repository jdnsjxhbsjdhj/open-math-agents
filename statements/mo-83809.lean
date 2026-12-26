import Mathlib

/-!
# First cohomology of arithmetically Cohen-Macaulay surfaces

Source: https://mathoverflow.net/questions/83809

Let I be a homogeneous ideal of S = C[x_0, ..., x_n] with depth (S/I) at least 3, and X the projective set it
defines, with its analytic topology. The question asks whether the first singular cohomology of X vanishes
when X may be singular. The theorem has two halves.

Algebraic half: if f0, f1, f2 are forms of the same degree which are a regular sequence on S/I, then
the Cech complex of the structure sheaf for the three opens where some f is not zero has H^0 = C and H^1 = 0.
All fractions of degree zero are written with a common power of the denominators.

Topological half: if the sheaf of holomorphic functions of X has zero first cohomology and only constant global
sections, then every cocycle of locally constant integer functions, for any open cover, is a coboundary, and
every continuous map from X to the circle lifts to the real line. No smoothness is assumed.
-/

namespace OMA.S_mo_83809

open MvPolynomial Topology

/-- The polynomial ring in n + 1 variables. -/
noncomputable abbrev Poly (n : ℕ) : Type := MvPolynomial (Fin (n + 1)) ℂ

/-- The punctured affine cone of the projective set defined by I. -/
def Cone {n : ℕ} (I : Ideal (Poly n)) : Type :=
  {v : Fin (n + 1) → ℂ // v ≠ 0 ∧ ∀ F ∈ I, eval v F = 0}

noncomputable instance {n : ℕ} (I : Ideal (Poly n)) : TopologicalSpace (Cone I) := instTopologicalSpaceSubtype

/-- Two points of the cone are equivalent if they are proportional. -/
noncomputable def scaling {n : ℕ} (I : Ideal (Poly n)) : Setoid (Cone I) where
  r v w := ∃ c : ℂ, c ≠ 0 ∧ w.1 = c • v.1
  iseqv :=
    { refl := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      symm := fun {v w} ⟨c, hc, h⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [h, inv_smul_smul₀ hc]⟩
      trans := fun {u v w} ⟨c, hc, h⟩ ⟨d, hd, h'⟩ =>
        ⟨d * c, mul_ne_zero hd hc, by rw [h', h, mul_smul]⟩ }

/-- The projective set defined by I, with the quotient topology, which is the analytic topology. -/
noncomputable def X {n : ℕ} (I : Ideal (Poly n)) : Type := Quotient (scaling I)

noncomputable instance {n : ℕ} (I : Ideal (Poly n)) : TopologicalSpace (X I) :=
  inferInstanceAs (TopologicalSpace (Quotient (scaling I)))

/-- The point of X defined by a point of the cone. -/
noncomputable def pt {n : ℕ} {I : Ideal (Poly n)} (v : Cone I) : X I := Quotient.mk (scaling I) v

/-- f is holomorphic on the open set U: near each point of the cone over U,
f is the restriction of an analytic function of the n + 1 coordinates. -/
def Holo {n : ℕ} {I : Ideal (Poly n)} (U : Set (X I)) (f : X I → ℂ) : Prop :=
  ∀ v : Cone I, pt v ∈ U → ∃ g : (Fin (n + 1) → ℂ) → ℂ, AnalyticAt ℂ g v.1 ∧
    ∀ᶠ w : Cone I in 𝓝 v, f (pt w) = g w.1

/-- Vanishing of the first Cech cohomology, for all open covers, of the sheaf of functions with values in G
whose sections over U are the functions f with Sec U f. -/
def CechH1Zero {Y : Type} [TopologicalSpace Y] {G : Type} [AddCommGroup G]
    (Sec : Set Y → (Y → G) → Prop) : Prop :=
  ∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) → (∀ y, ∃ i, y ∈ U i) →
    ∀ c : ι → ι → Y → G, (∀ i j, Sec (U i ∩ U j) (c i j)) →
      (∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, c i j y + c j k y = c i k y) →
      ∃ b : ι → Y → G, (∀ i, Sec (U i) (b i)) ∧
        ∀ i j, ∀ y ∈ U i ∩ U j, c i j y = b j y - b i y

theorem main : ∀ (n : ℕ) (I : Ideal (Poly n)),
    -- I is a homogeneous ideal
    (∀ F ∈ I, ∀ m : ℕ, homogeneousComponent m F ∈ I) →
    -- depth at least three, seen on a regular sequence of forms of degree d
    (∀ (d : ℕ) (f0 f1 f2 : Poly n), f0.IsHomogeneous d → f1.IsHomogeneous d → f2.IsHomogeneous d →
      (∀ a, f0 * a ∈ I → a ∈ I) →
      (∀ a, f1 * a ∈ I ⊔ Ideal.span {f0} → a ∈ I ⊔ Ideal.span {f0}) →
      (∀ a, f2 * a ∈ I ⊔ Ideal.span {f0, f1} → a ∈ I ⊔ Ideal.span {f0, f1}) →
      ∀ k : ℕ,
      -- H^0 is C: if a0 / f0^k = a1 / f1^k then both are the same constant
      (∀ a0 a1 : Poly n, a0.IsHomogeneous (k * d) → a1.IsHomogeneous (k * d) →
        a0 * f1 ^ k - a1 * f0 ^ k ∈ I → ∃ c : ℂ, a0 - C c * f0 ^ k ∈ I ∧ a1 - C c * f1 ^ k ∈ I) ∧
      -- H^1 = 0: a cocycle a01 / (f0 f1)^k, a02 / (f0 f2)^k, a12 / (f1 f2)^k is a coboundary
      (∀ a01 a02 a12 : Poly n, a01.IsHomogeneous (k * d + k * d) →
        a02.IsHomogeneous (k * d + k * d) → a12.IsHomogeneous (k * d + k * d) →
        a01 * f2 ^ k + a12 * f0 ^ k - a02 * f1 ^ k ∈ I →
        ∃ b0 b1 b2 : Poly n, b0.IsHomogeneous (k * d) ∧ b1.IsHomogeneous (k * d) ∧
          b2.IsHomogeneous (k * d) ∧ a01 - (b1 * f0 ^ k - b0 * f1 ^ k) ∈ I ∧
          a02 - (b2 * f0 ^ k - b0 * f2 ^ k) ∈ I ∧ a12 - (b2 * f1 ^ k - b1 * f2 ^ k) ∈ I)) ∧
    -- from the structure sheaf to integer cohomology, for X smooth or singular
    (CechH1Zero (Holo (I := I)) → (∀ f : X I → ℂ, Holo Set.univ f → ∃ c, ∀ y, f y = c) →
      CechH1Zero (fun (U : Set (X I)) (c : X I → ℤ) => ContinuousOn c U) ∧
      ∀ h : C(X I, Circle), ∃ θ : C(X I, ℝ), ∀ y, h y = Circle.exp (θ y)) := by
  sorry

end OMA.S_mo_83809
