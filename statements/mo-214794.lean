import Mathlib

/-!
# Families over the moduli space of curves see more than Sp(2g)

Source: https://mathoverflow.net/questions/214794

The question asks whether the monodromy of smooth projective families over the moduli space of curves is
controlled by the group Sp(2g) acting on the cohomology of the universal curve, or whether some family gives more.
A natural family is given by the double covers of the curve. On the level of fundamental groups a
curve of genus g is the surface group, a connected double cover is a subgroup K of index 2, and H^1 of the cover is Hom(K, ℚ).

The theorem gives an automorphism T of the surface group, the Dehn twist along the curve that cuts off the first
handle, which acts trivially on the homology of the curve, while all its nonzero powers act nontrivially on H^1 of
a double cover. The same happens inside every subgroup of finite index of the automorphism group,
so the action on H^1 of the cover does not factor through the action on the homology of the curve, even after passing
to a finite cover of the moduli space.
-/

namespace OMA.S_mo_214794

/-- The commutator. -/
def cm {G : Type} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- The relator of the fundamental group of a closed surface of genus g; the generators are
a_i = (i, false) and b_i = (i, true). -/
def relator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g => cm (FreeGroup.of (i, false)) (FreeGroup.of (i, true))).prod

/-- The fundamental group of a closed surface (a smooth projective complex curve) of genus g. -/
abbrev Surf (g : ℕ) : Type := PresentedGroup {relator g}

/-- The generator a_i. -/
def a {g : ℕ} (i : Fin g) : Surf g := PresentedGroup.of (i, false)

/-- The generator b_i. -/
def b {g : ℕ} (i : Fin g) : Surf g := PresentedGroup.of (i, true)

/-- The automorphism maps the subgroup K to itself. -/
def Preserves {G : Type} [Group G] (φ : MulAut G) (K : Subgroup G) : Prop := ∀ x : G, φ x ∈ K ↔ x ∈ K

/-- The automorphism acts trivially on H^1(K, ℚ) = Hom(K, ℚ). -/
def TrivialOnH1 {G : Type} [Group G] (φ : MulAut G) (K : Subgroup G) : Prop :=
  ∀ (l : K →* Multiplicative ℚ) (x y : K), (y : G) = φ x → l y = l x

theorem main : ∀ g : ℕ, ∀ hg : 2 ≤ g, ∃ K : Subgroup (Surf g), K.index = 2 ∧
    ∃ T : MulAut (Surf g),
      (∀ i : Fin g, i.1 = 0 → T (a i) = cm (a i) (b i) * a i * (cm (a i) (b i))⁻¹ ∧
        T (b i) = cm (a i) (b i) * b i * (cm (a i) (b i))⁻¹) ∧
      (∀ i : Fin g, i.1 ≠ 0 → T (a i) = a i ∧ T (b i) = b i) ∧
      Preserves T K ∧ (∀ x, Abelianization.of (T x) = Abelianization.of x) ∧
      (∀ n : ℕ, n ≠ 0 → ¬ TrivialOnH1 (T ^ n) K) ∧
      (∀ Γ : Subgroup (MulAut (Surf g)), Γ.FiniteIndex → ∃ φ ∈ Γ, Preserves φ K ∧
        (∀ x, Abelianization.of (φ x) = Abelianization.of x) ∧ ¬ TrivialOnH1 φ K) := by
  sorry

end OMA.S_mo_214794
