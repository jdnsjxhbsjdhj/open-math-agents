import Mathlib

/-!
# Split Decomposition of Rˣ and H^2(Rˣ, A) for R = k[x, y]/(x, y)^n and R = k[[x, y]]

Source: https://mathoverflow.net/q/59702
The question considers `R = C[x, y] / m^n` (where `m = (x, y)`) and the formal power series ring
`R = C[[x, y]]`, sets `G = Rˣ` and `K = ker(Rˣ → Cˣ)`, and studies the group cohomology
`H^2(G, g)` with trivial action.

This formalization establishes over any field `k` and any additive abelian group `A` (with trivial
`G`-action):
1. For any two commutative groups `G_1, G_2`, the second group cohomology with trivial coefficients
   `H2Triv (G_1 × G_2) A` decomposes additively as
   `H2Triv G_1 A × H2Triv G_2 A × (Additive G_1 →+ Additive G_2 →+ A)`,
   via restriction to the two factors and the antisymmetrized commutator bicharacter
   `(g_1, g_2) ↦ c((g_1, 1), (1, g_2)) - c((1, g_2), (g_1, 1))`.
2. For `R_n = k[x, y] / (x, y)^n` (`n ≥ 1`), the augmentation projection `R_nˣ →* kˣ` splits, its
   kernel `K_n` equals `{ u : R_nˣ | u.val - 1 ∈ m_n }`, every `f ∈ m_n` yields a unit `1 + f ∈ K_n`,
   `R_nˣ ≃* kˣ × K_n`, and `H2Triv R_nˣ A` decomposes accordingly into the three summands above.
   For `n = 2`, `K_2 ≃* Multiplicative (k × k)`.
3. For `R_∞ = k[[x, y]]` (`MvPowerSeries (Fin 2) k`), the constant-coefficient projection
   `R_∞ˣ →* kˣ` splits, its kernel `K_∞` consists exactly of `1 + f` with `constantCoeff f = 0`,
   `R_∞ˣ ≃* kˣ × K_∞`, and `H2Triv R_∞ˣ A` decomposes identically.

Not formalized: algebraic-group cohomology, Witt ring structure on `K`, or the full stack
deformation theory equivalence.

Credit: @yhay81
-/

namespace OMA.S_mo_59702

/-- The maximal ideal `m = (x, y)` in `k[x, y]`. -/
noncomputable def maxIdealXY (k : Type) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span { MvPolynomial.X 0, MvPolynomial.X 1 }

/-- The truncated polynomial ring `R_n = k[x, y] / m^n`. -/
abbrev TruncXY (k : Type) [Field k] (n : ℕ) : Type :=
  MvPolynomial (Fin 2) k ⧸ (maxIdealXY k ^ n)

/-- The `2`-cocycle condition for trivial action of `G` on `A`. -/
def IsTwoCocycle {G A : Type} [Group G] [AddCommGroup A] (c : G × G → A) : Prop :=
  ∀ g h k : G, c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0

/-- The `2`-coboundary map `(δb)(g, h) = b(h) - b(g*h) + b(g)` for trivial action. -/
def twoCobound {G A : Type} [Group G] [AddCommGroup A] (b : G → A) : G × G → A :=
  fun p => b p.2 - b (p.1 * p.2) + b p.1

/-- Subgroup of `2`-cocycles `Z^2(G, A)` with trivial action. -/
def z2Group (G A : Type) [Group G] [AddCommGroup A] : AddSubgroup (G × G → A) where
  carrier := { c | IsTwoCocycle c }
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun {a b} ha hb g h k => by
    change (a (h, k) + b (h, k)) - (a (g * h, k) + b (g * h, k)) +
      (a (g, h * k) + b (g, h * k)) - (a (g, h) + b (g, h)) = 0
    have h1 := ha g h k; have h2 := hb g h k
    calc (a (h, k) + b (h, k)) - (a (g * h, k) + b (g * h, k)) +
          (a (g, h * k) + b (g, h * k)) - (a (g, h) + b (g, h))
        = (a (h, k) - a (g * h, k) + a (g, h * k) - a (g, h)) +
          (b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  neg_mem' := fun {a} ha g h k => by
    change -a (h, k) - -a (g * h, k) + -a (g, h * k) - -a (g, h) = 0
    have h1 := ha g h k
    calc -a (h, k) - -a (g * h, k) + -a (g, h * k) - -a (g, h)
        = -(a (h, k) - a (g * h, k) + a (g, h * k) - a (g, h)) := by abel
      _ = 0 := by rw [h1, neg_zero]

/-- Subgroup of `2`-coboundaries `B^2(G, A)` inside `Z^2(G, A)`. -/
def b2Group (G A : Type) [Group G] [AddCommGroup A] : AddSubgroup (z2Group G A) where
  carrier := { c | ∃ b : G → A, c.val = twoCobound b }
  zero_mem' := ⟨0, by funext p; simp [twoCobound]⟩
  add_mem' := fun ⟨b1, h1⟩ ⟨b2, h2⟩ =>
    ⟨b1 + b2, by funext p; simp only [AddSubgroup.coe_add, Pi.add_apply, h1, h2, twoCobound]; abel⟩
  neg_mem' := fun ⟨b, h⟩ =>
    ⟨-b, by funext p; simp only [AddSubgroup.coe_neg, Pi.neg_apply, h, twoCobound]; abel⟩

/-- Second group cohomology `H^2(G, A) = Z^2(G, A) / B^2(G, A)` with trivial action. -/
abbrev H2Triv (G A : Type) [Group G] [AddCommGroup A] : Type :=
  z2Group G A ⧸ b2Group G A

theorem main : (∀ (G1 G2 A : Type) [CommGroup G1] [CommGroup G2] [AddCommGroup A], Nonempty (H2Triv (G1 × G2) A ≃+ H2Triv G1 A × H2Triv G2 A × (Additive G1 →+ Additive G2 →+ A))) ∧ (∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n → (∃ (ε : TruncXY k n →ₐ[k] k) (s : kˣ →* (TruncXY k n)ˣ), (∀ r : kˣ, Units.map ε.toRingHom.toMonoidHom (s r) = r) ∧ (∀ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ↔ ∃ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k ∧ u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f) ∧ (∀ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k → ∃ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ∧ u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f) ∧ Nonempty ((TruncXY k n)ˣ ≃* kˣ × (Units.map ε.toRingHom.toMonoidHom).ker) ∧ (∀ (A : Type) [AddCommGroup A], Nonempty (H2Triv (TruncXY k n)ˣ A ≃+ H2Triv kˣ A × H2Triv (Units.map ε.toRingHom.toMonoidHom).ker A × (Additive kˣ →+ Additive (Units.map ε.toRingHom.toMonoidHom).ker →+ A))))) ∧ (∀ (k : Type) [Field k], ∃ (ε : TruncXY k 2 →ₐ[k] k), Nonempty ((Units.map ε.toRingHom.toMonoidHom).ker ≃* Multiplicative (k × k))) ∧ (∀ (k : Type) [Field k], let ε : MvPowerSeries (Fin 2) k →+* k := MvPowerSeries.constantCoeff; (∀ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ↔ ∃ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 ∧ u.val = 1 + f) ∧ (∀ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 → ∃ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ∧ u.val = 1 + f) ∧ Nonempty ((MvPowerSeries (Fin 2) k)ˣ ≃* kˣ × (Units.map ε.toMonoidHom).ker) ∧ (∀ (A : Type) [AddCommGroup A], Nonempty (H2Triv (MvPowerSeries (Fin 2) k)ˣ A ≃+ H2Triv kˣ A × H2Triv (Units.map ε.toMonoidHom).ker A × (Additive kˣ →+ Additive (Units.map ε.toMonoidHom).ker →+ A)))) := by sorry

end OMA.S_mo_59702
