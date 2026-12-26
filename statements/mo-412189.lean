import Mathlib

/-!
# Is the composition of infinite APF extensions again APF?

Source: https://mathoverflow.net/questions/412189

Formalizes both questions of MO 412189 (Ehsan Shahoseini) on arithmetically profinite (APF)
extensions of `ℚ_[p]` (Fontaine–Wintenberger, Wintenberger 1983 §1.2.1):
1. Is the compositum of finitely many (in particular, two) infinite APF extensions of `ℚ_[p]`
   again APF?
2. Is the compositum of an infinite family of (pairwise distinct) infinite APF extensions of
   `ℚ_[p]` again APF?

Conventions:
- Algebraic extensions of `ℚ_[p]` are represented as `IntermediateField ℚ_[p] (PadicAlgCl p)`,
  where `PadicAlgCl p = AlgebraicClosure ℚ_[p]` carries the unique non-archimedean extension
  of the `p`-adic norm.
- For a finite Galois extension `F / ℚ_[p]`, `ramIdx p F` is its ramification index
  `e(F / ℚ_[p]) = |{‖x‖ : x ∈ F} ∩ (p⁻¹, 1]|`, `lowerRamSet p F u` is the lower ramification
  subgroup `G_u(F / ℚ_[p]) = {σ | ∀ x ∈ O_F, v_F(σ x - x) ≥ u + 1}` (for `u ≥ -1`),
  `herbrandPhi p F` is the Herbrand function `φ_{F/ℚ_[p]}`, and `upperRamSet p F v` is the
  upper ramification subgroup `G^v(F / ℚ_[p]) = G_{ψ(v)}(F / ℚ_[p])`.
- `absUpperRamSet p v` is the absolute upper ramification group `G_{ℚ_[p]}^v`, and `IsAPF p L`
  asserts `[G_{ℚ_[p]} : G_{ℚ_[p]}^v · G_L] < ∞` for every real `v ≥ -1`.
- `main` states that there exists a prime `p` for which either Question 1 (for two distinct
  infinite APF extensions) or Question 2 holds.
-/

namespace OMA.S_mo_412189

/-- Ramification index `e(F / ℚ_[p])` of a finite extension `F / ℚ_[p]` inside `PadicAlgCl p`,
computed as the number of distinct norms of elements of `F` in `(p⁻¹, 1]`. -/
noncomputable def ramIdx (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) : ℕ :=
  Set.ncard {r : ℝ | (p : ℝ)⁻¹ < r ∧ r ≤ 1 ∧ ∃ x : F, ‖(x : PadicAlgCl p)‖ = r}

/-- Lower ramification subgroup `G_u(F / ℚ_[p])` (as a set of automorphisms) for `u ≥ -1`. -/
def lowerRamSet (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (u : ℝ) : Set (F ≃ₐ[ℚ_[p]] F) :=
  {σ | ∀ x : F, ‖(x : PadicAlgCl p)‖ ≤ 1 →
    ‖((σ x : F) : PadicAlgCl p) - (x : PadicAlgCl p)‖ ≤
      (p : ℝ) ^ (-(u + 1) / (ramIdx p F : ℝ))}

/-- The Herbrand function `φ_{F/ℚ_[p]}(u)` for `u ≥ -1`. -/
noncomputable def herbrandPhi (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (u : ℝ) : ℝ :=
  if u ≤ 0 then u
  else
    ((∑ k ∈ Finset.Icc 1 ⌊u⌋₊, ((lowerRamSet p F (k : ℝ)).ncard : ℝ)) +
      (u - (⌊u⌋₊ : ℝ)) * ((lowerRamSet p F ((⌊u⌋₊ + 1 : ℕ) : ℝ)).ncard : ℝ)) /
    ((lowerRamSet p F 0).ncard : ℝ)

/-- Upper ramification subgroup `G^v(F / ℚ_[p]) = G_{ψ(v)}(F / ℚ_[p])` for `v ≥ -1`. -/
def upperRamSet (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (v : ℝ) : Set (F ≃ₐ[ℚ_[p]] F) :=
  {σ | ∃ u : ℝ, -1 ≤ u ∧ herbrandPhi p F u = v ∧ σ ∈ lowerRamSet p F u}

/-- Absolute upper ramification group `G_{ℚ_[p]}^v` in `Gal(PadicAlgCl p / ℚ_[p])`. -/
def absUpperRamSet (p : ℕ) [Fact p.Prime] (v : ℝ) :
    Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  {σ | ∀ (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F],
    σ.restrictNormal ↥F ∈ upperRamSet p F v}

/-- Wintenberger's definition: `L / ℚ_[p]` is arithmetically profinite (APF) if
`[G_{ℚ_[p]} : G_{ℚ_[p]}^v · G_L] < ∞` for every real `v ≥ -1`. -/
def IsAPF (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : Prop :=
  ∀ v : ℝ, -1 ≤ v →
    (Subgroup.closure (absUpperRamSet p v) ⊔ L.fixingSubgroup).FiniteIndex

/-- Either Question 1 (finite composita of infinite APF extensions) or Question 2 (infinite
composita of pairwise distinct infinite APF extensions) holds over `ℚ_[p]` for some prime `p`. -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      (∀ L₁ L₂ : IntermediateField ℚ_[p] (PadicAlgCl p),
        L₁ ≠ L₂ →
        ¬ FiniteDimensional ℚ_[p] ↥L₁ → ¬ FiniteDimensional ℚ_[p] ↥L₂ →
        IsAPF p L₁ → IsAPF p L₂ → IsAPF p (L₁ ⊔ L₂)) ∨
      (∀ L : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p),
        Function.Injective L →
        (∀ i, ¬ FiniteDimensional ℚ_[p] ↥(L i) ∧ IsAPF p (L i)) →
        IsAPF p (⨆ i, L i)) := by
  sorry

end OMA.S_mo_412189
