import Mathlib

/-!
# Wolf versus Teichmuller parametrization: the genus one case in closed form

Source: https://mathoverflow.net/questions/418143

The post asks for the relation between Teichmuller's parametrization beta (Beltrami data of the
extremal quasiconformal map, landing in the unit ball of Q(S)) and Wolf's parametrization eta
(Hopf differential of the harmonic map, landing in all of Q(S)), i.e. for the map beta o eta^-1.

Genus one model. The base surface S is the square torus C / (Z + i Z) of area one; a point of the
Teichmuller space of tori is tau in the upper half plane, the marked torus C / c (Z + tau Z)
rescaled by c = 1 / sqrt (Im tau) to area one. Q(S) = C dz^2 and the L1 norm of q dz^2 is |q|.
affMap tau z = A z + B conj z is the unique real linear map with 1 to c and i to c tau, so it
descends to the marked map S to S_tau (part 1). For flat tori this affine map is both the
Teichmuller extremal map and the harmonic diffeomorphism (classical facts, not formalized);
its Hopf differential is A conj(B) dz^2 (part 3: the (2,0) part of the pulled back metric) and
its Beltrami coefficient is B / A, so the Teichmuller parameter is conj (B / A).

main proves: the marking and area normalization, the pulled back metric formula, the exact
relations hopf = teichToWolf (teich) and teich = wolfToTeich (hopf) with
wolfToTeich w = 2 w / (1 + sqrt (1 + 4 |w|^2)) and teichToWolf t = t / (1 - |t|^2),
that teich is a bijection from the upper half plane onto the unit disc, that hopf is a bijection
from the upper half plane onto C (Wolf's theorem in genus one), and that wolfToTeich and
teichToWolf are mutually inverse bijections between C and the unit disc.
So in genus one beta o eta^-1 is the radial homeomorphism w to 2 w / (1 + sqrt (1 + 4 |w|^2)).
-/

namespace OMA.S_mo_418143

open Complex

/-- Area normalization factor c = 1 / sqrt (Im tau). -/
noncomputable def scale (τ : ℂ) : ℝ := 1 / Real.sqrt τ.im

/-- The dz coefficient A of the marked affine map. -/
noncomputable def coefA (τ : ℂ) : ℂ := (scale τ : ℂ) * (1 - I * τ) / 2

/-- The conj dz coefficient B of the marked affine map. -/
noncomputable def coefB (τ : ℂ) : ℂ := (scale τ : ℂ) * (1 + I * τ) / 2

/-- The marked affine map z to A z + B conj z. -/
noncomputable def affMap (τ z : ℂ) : ℂ := coefA τ * z + coefB τ * (starRingEnd ℂ) z

/-- Wolf parameter: Hopf differential A conj(B) of the affine (harmonic) map, as multiple of dz^2. -/
noncomputable def hopf (τ : ℂ) : ℂ := coefA τ * (starRingEnd ℂ) (coefB τ)

/-- Beltrami coefficient of the affine map. -/
noncomputable def beltrami (τ : ℂ) : ℂ := coefB τ / coefA τ

/-- Teichmuller parameter: the quadratic differential k q / |q| with mu = k conj(q) / |q|. -/
noncomputable def teich (τ : ℂ) : ℂ := (starRingEnd ℂ) (beltrami τ)

/-- Candidate for beta o eta^-1. -/
noncomputable def wolfToTeich (w : ℂ) : ℂ :=
  ((2 / (1 + Real.sqrt (1 + 4 * normSq w)) : ℝ) : ℂ) * w

/-- Candidate for eta o beta^-1. -/
noncomputable def teichToWolf (t : ℂ) : ℂ := ((1 / (1 - normSq t) : ℝ) : ℂ) * t

theorem main :
    (∀ τ : ℂ, 0 < τ.im →
      (∀ m n : ℤ, affMap τ ((m : ℂ) + (n : ℂ) * I) = (scale τ : ℂ) * ((m : ℂ) + (n : ℂ) * τ)) ∧
      normSq (coefA τ) - normSq (coefB τ) = 1 ∧
      (∀ v : ℂ, normSq (affMap τ v) =
        (normSq (coefA τ) + normSq (coefB τ)) * normSq v + 2 * (hopf τ * v ^ 2).re) ∧
      normSq (teich τ) < 1 ∧
      hopf τ = teichToWolf (teich τ) ∧
      teich τ = wolfToTeich (hopf τ)) ∧
    Set.BijOn teich {τ : ℂ | 0 < τ.im} {t : ℂ | normSq t < 1} ∧
    Set.BijOn hopf {τ : ℂ | 0 < τ.im} Set.univ ∧
    (∀ w : ℂ, normSq (wolfToTeich w) < 1 ∧ teichToWolf (wolfToTeich w) = w) ∧
    (∀ t : ℂ, normSq t < 1 → wolfToTeich (teichToWolf t) = t) := by
  sorry

end OMA.S_mo_418143
