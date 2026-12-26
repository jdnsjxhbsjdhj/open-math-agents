import Mathlib

/-!
# Classical and quantum part of the higher genus gravitational Gromov-Witten potential

Source: https://mathoverflow.net/questions/198462

The post asks whether the higher genus gravitational Gromov-Witten potential splits into a classical
and a quantum part, as the genus 0 potential does. The classical part consists of the correlators of
curve class β = 0, the quantum part of those with β ≠ 0. In genus 0 the classical part is polynomial
and the quantum part is built from exponentials of the divisor coordinates. `main` derives the same
shape in every genus, with descendants, from the divisor equation.

`H` is the cohomology ring, `Γ` the monoid of curve classes. An insertion is a pair `(a, γ)` that stands
for `τ_a(γ)`, and `corr g β l` is the genus `g`, class `β` correlator of the multiset `l` of insertions.
-/

namespace OMA.S_mo_198462

open scoped PowerSeries

variable {H Γ : Type*} [CommRing H] [AddCommMonoid Γ]

/-- The moduli space of stable maps of genus `g` and class `β` with `n` markings is defined. -/
def Stable (g : ℕ) (β : Γ) (n : ℕ) : Prop := β ≠ 0 ∨ 2 < 2 * g + n

open Classical in
/-- The sum over all insertions `τ_a(γ)` in `l` with `a > 0` of the correlator with this insertion
replaced by `τ_(a-1)(D γ)`. -/
noncomputable def lowered (D : H) (c : Multiset (ℕ × H) → ℚ) (l : Multiset (ℕ × H)) : ℚ :=
  (l.map fun x => if x.1 = 0 then 0 else c ((x.1 - 1, D * x.2) ::ₘ l.erase x)).sum

/-- The divisor equation for the divisor class `D`, where `deg β` is the degree of `D` on `β`:
`⟨τ_0(D) l⟩ = deg β ⟨l⟩ + ∑ ⟨… τ_(a-1)(D γ) …⟩`. -/
def DivisorEquation (corr : ℕ → Γ → Multiset (ℕ × H) → ℚ) (D : H) (deg : Γ → ℚ) : Prop :=
  ∀ g β l, Stable g β l.card →
    corr g β ((0, D) ::ₘ l) = deg β * corr g β l + lowered D (corr g β) l

/-- The class `β` part of the genus `g` potential along the divisor `D`, with further insertions `l`:
the series `∑ ⟨τ_0(D)^n l⟩ s^n / n!`. -/
noncomputable def potential (corr : ℕ → Γ → Multiset (ℕ × H) → ℚ) (D : H) (g : ℕ) (β : Γ)
    (l : Multiset (ℕ × H)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => corr g β (Multiset.replicate n (0, D) + l) / n.factorial

/-- The total number of `ψ` classes in the insertions `l`. -/
def psiDegree (l : Multiset (ℕ × H)) : ℕ := (l.map Prod.fst).sum

theorem main :
    ∀ (H Γ : Type*) [CommRing H] [AddCommMonoid Γ] (corr : ℕ → Γ → Multiset (ℕ × H) → ℚ) (D : H)
      (deg : Γ → ℚ), deg 0 = 0 → DivisorEquation corr D deg →
      -- each class contributes a polynomial times the exponential of its degree
      (∀ g β l, Stable g β l.card → ∃ P : Polynomial ℚ, P.natDegree ≤ psiDegree l ∧
        P.eval 0 = corr g β l ∧
        potential corr D g β l = (P : ℚ⟦X⟧) * PowerSeries.rescale (deg β) (PowerSeries.exp ℚ)) ∧
      -- without descendants the polynomial is constant
      (∀ g β l, Stable g β l.card → psiDegree l = 0 → potential corr D g β l =
        PowerSeries.C (corr g β l) * PowerSeries.rescale (deg β) (PowerSeries.exp ℚ)) ∧
      -- the classical part is a polynomial, also when there are too few insertions for stability
      (∀ g l, ∃ P : Polynomial ℚ, P.natDegree ≤ psiDegree l + 3 ∧
        potential corr D g 0 l = (P : ℚ⟦X⟧)) ∧
      -- on divisors the classical part has degree at most 3, 1, 0 in genus 0, 1, ≥ 2
      (∀ g n, 2 < 2 * g + n → corr g 0 (Multiset.replicate (n + 1) (0, D)) = 0) := by
  sorry

end OMA.S_mo_198462
