import Mathlib

/-!
# Chromatic height n and finite gauge theory in n + 1 spacetime dimensions

Source: https://mathoverflow.net/questions/348443

The question asks whether chromatic homotopy theory has found applications in physics, in which fields, and what the
relations are. `main` proves one precise relation, for gauge theory with a finite gauge group G, the simplest topological
field theory, which includes the toric code.

Homotopy side: by the theorem of Hopkins, Kuhn and Ravenel the Euler characteristic of the Morava K-theory K(n) of the
classifying space BG at the prime p is the number of conjugacy classes of n-tuples of commuting elements of G of p-power
order. This number is `chi p n G`.

Physics side: a gauge field on the torus T^d with a frame at the base point is a homomorphism from the fundamental group
ℤ^d to G. The partition function `Z d G` on T^d is the number of these divided by the order of G. The space of states on
the torus T^d is the space `States d G` of gauge invariant functions of the gauge field.

`main` states, for a finite group G, a prime p and a height n: (1) if G is a p-group then `chi p n G` is the partition
function on T^(n + 1) and the dimension of the space of states on T^n; (2) for all G raising the height by one is the
reduction on a circle, a weighted sum over holonomies g of p-power order of the theories with gauge group the centralizer of
g; (3) if G is an abelian p-group then `chi p n G` is the n-th power of the order of G; (4) at height 0 it is 1.
-/

namespace OMA.S_mo_348443

/-- `n`-tuples of commuting elements of `p`-power order. -/
def PTuple (p n : ℕ) (G : Type) [Group G] : Set (Fin n → G) :=
  {t | (∀ i j, Commute (t i) (t j)) ∧ ∀ i, ∃ k : ℕ, t i ^ p ^ k = 1}

/-- Simultaneous conjugation of tuples. -/
def conjSetoid (p n : ℕ) (G : Type) [Group G] : Setoid (PTuple p n G) where
  r s t := ∃ g : G, ∀ i, t.1 i = g * s.1 i * g⁻¹
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, h⟩ => ⟨g⁻¹, fun i => by rw [h i]; group⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun i => by rw [h' i, h i]; group⟩⟩

/-- The Euler characteristic of the Morava K-theory `K(n)` of `BG`, by the theorem of Hopkins, Kuhn and Ravenel. -/
noncomputable def chi (p n : ℕ) (G : Type) [Group G] : ℕ := Nat.card (Quotient (conjSetoid p n G))

/-- Framed `G` gauge fields on the torus `T^d`: homomorphisms `ℤ^d → G`. -/
abbrev Flat (d : ℕ) (G : Type) [Group G] : Type := (Fin d → Multiplicative ℤ) →* G

/-- The partition function on `T^d` of the gauge theory with finite gauge group `G`. -/
noncomputable def Z (d : ℕ) (G : Type) [Group G] : ℚ := (Nat.card (Flat d G) : ℚ) / Nat.card G

/-- The space of states on `T^d`: gauge invariant functions of the gauge field. -/
def States (d : ℕ) (G : Type) [Group G] : Submodule ℂ (Flat d G → ℂ) where
  carrier := {ψ | ∀ (g : G) (f : Flat d G), ψ ((MulAut.conj g).toMonoidHom.comp f) = ψ f}
  add_mem' h h' g f := by simp only [Pi.add_apply, h g f, h' g f]
  zero_mem' _ _ := rfl
  smul_mem' c _ h g f := by simp only [Pi.smul_apply, h g f]

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (n : ℕ),
    (IsPGroup p G → (chi p n G : ℚ) = Z (n + 1) G ∧ Module.finrank ℂ (States n G) = chi p n G) ∧
    ((chi p (n + 1) G : ℚ) = ∑ᶠ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1},
      ((Nat.card (Subgroup.centralizer ({g.1} : Set G)) : ℚ) / Nat.card G) *
        chi p n (Subgroup.centralizer ({g.1} : Set G))) ∧
    (IsPGroup p G → (∀ a b : G, a * b = b * a) → chi p n G = Nat.card G ^ n) ∧
    chi p 0 G = 1 := by
  sorry

end OMA.S_mo_348443
