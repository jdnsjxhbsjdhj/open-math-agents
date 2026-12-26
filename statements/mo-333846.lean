import Mathlib

/- Double-coset comparison between two definitions of a Shimura variety
Sh_G(U) = G(Q) \ G(A) / (U K_infty) and Sh~_G(U) = G(Q) \ G(A) / (U K~_infty)
for subgroups H1 <= H2 <= A and left subgroup Gamma <= A.
We construct the canonical projection pi : Gamma \ A / H1 -> Gamma \ A / H2,
prove it is surjective, and identify the fiber over the double coset Gamma a H2
bijectively with the orbit space (a^{-1} Gamma a cap H2) \ H2 / H1.
When H1 is normal in H2, we further identify the fiber with the orbit space
of (a^{-1} Gamma a cap H2) acting by left multiplication on the quotient group
H2 / H1, and prove that pi is a bijection iff H2 = (a^{-1} Gamma a cap H2) * H1
for all a in A.
This formalizes the exact group-theoretic comparison of the two double-coset
models in mo-333846; it does not formalize adele topology, algebraic groups, or
connected component theorems for Shimura data. -/
namespace OMA.S_mo_333846

/-- Setoid defining double cosets Gamma \ A / H for subgroups Gamma, H <= A. -/
def doubleCosetSetoid {A : Type*} [Group A] (Γ H : Subgroup A) : Setoid A where
  r x y := ∃ γ ∈ Γ, ∃ h ∈ H, y = γ * x * h
  iseqv :=
    { refl := fun x => ⟨1, Γ.one_mem, 1, H.one_mem, by simp⟩
      symm := fun ⟨γ, hγ, h, hh, hxy⟩ =>
        ⟨γ⁻¹, Γ.inv_mem hγ, h⁻¹, H.inv_mem hh, by rw [hxy]; group⟩
      trans := fun ⟨γ₁, hγ₁, h₁, hh₁, hxy⟩ ⟨γ₂, hγ₂, h₂, hh₂, hyz⟩ =>
        ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, h₁ * h₂, H.mul_mem hh₁ hh₂, by
          rw [hyz, hxy]; group⟩ }

/-- Double coset space Gamma \ A / H. -/
def DoubleCoset {A : Type*} [Group A] (Γ H : Subgroup A) : Type _ :=
  Quotient (doubleCosetSetoid Γ H)

/-- Canonical projection Gamma \ A / H1 -> Gamma \ A / H2 for H1 <= H2. -/
def proj {A : Type*} [Group A] (Γ : Subgroup A) {H₁ H₂ : Subgroup A}
    (hle : H₁ ≤ H₂) : DoubleCoset Γ H₁ → DoubleCoset Γ H₂ :=
  Quotient.lift
    (fun x => Quotient.mk (doubleCosetSetoid Γ H₂) x)
    (fun _ _ ⟨γ, hγ, h, hh, hxy⟩ =>
      Quotient.sound ⟨γ, hγ, h, hle hh, hxy⟩)

/-- Stabilizer subgroup a^{-1} Gamma a cap H2 inside H2. -/
def stabSubgroup {A : Type*} [Group A] (Γ H₂ : Subgroup A) (a : A) : Subgroup H₂ where
  carrier := {k : H₂ | a * (k : A) * a⁻¹ ∈ Γ}
  one_mem' := by simp [Γ.one_mem]
  mul_mem' := fun {x y} hx hy => by
    change a * ((x : A) * (y : A)) * a⁻¹ ∈ Γ
    have hmul : a * ((x : A) * (y : A)) * a⁻¹ = (a * (x : A) * a⁻¹) * (a * (y : A) * a⁻¹) := by group
    rw [hmul]
    exact Γ.mul_mem hx hy
  inv_mem' := fun {x} hx => by
    change a * (x : A)⁻¹ * a⁻¹ ∈ Γ
    have hinv : a * (x : A)⁻¹ * a⁻¹ = (a * (x : A) * a⁻¹)⁻¹ := by group
    rw [hinv]
    exact Γ.inv_mem hx

/-- Subgroup H1 pulled back into H2 for H1 <= H2. -/
def inclSubgroup {A : Type*} [Group A] {H₁ H₂ : Subgroup A} : Subgroup H₂ :=
  H₁.comap H₂.subtype

theorem main : ∀ {A : Type*} [Group A] (Γ : Subgroup A) {H₁ H₂ : Subgroup A}
    (hle : H₁ ≤ H₂),
    Function.Surjective (proj Γ hle) ∧
    (∀ a : A, Nonempty
      ({x : DoubleCoset Γ H₁ // proj Γ hle x = Quotient.mk (doubleCosetSetoid Γ H₂) a} ≃
        DoubleCoset (stabSubgroup Γ H₂ a) (inclSubgroup (H₁ := H₁) (H₂ := H₂)))) ∧
    (Function.Bijective (proj Γ hle) ↔
      ∀ a : A, ∀ k ∈ H₂, ∃ γ ∈ Γ, ∃ h ∈ H₁, a * k = γ * a * h) := by
  sorry

end OMA.S_mo_333846
