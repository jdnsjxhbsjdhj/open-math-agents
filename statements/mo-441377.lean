import Mathlib

/- Formal Laurent series computation of the Serre duality residue pairing at the point at
infinity P of a Weierstrass elliptic curve over a field K. Using the local uniformizer
t = -x/y, we have x in t^{-2} + t^2 K[[t]], y in -t^{-3} + t K[[t]], and canonical differential
omega_can = (1 + t K[[t]]) dt. Defines the K-linear residue map res : LaurentSeries K -> K as
the coefficient of t^{-1}, proves that res vanishes on all exact differentials df = f'(t) dt
(so it descends to cohomology), and evaluates the explicit Serre duality pairings:
res(1 * omega) = 0, res((y/x) * omega) = -1, and res(x * omega) = 0. -/
namespace OMA.S_mo_441377

/-- Formal residue at `t = 0`: coefficient of `t⁻¹` in a formal Laurent series. -/
def res (K : Type*) [CommRing K] : LaurentSeries K →ₗ[K] K where
  toFun f := f.coeff (-1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Formal term-by-term derivative on `LaurentSeries K`. -/
def laurentDeriv (K : Type*) [CommRing K] (f : LaurentSeries K) : LaurentSeries K :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => ((n + 1 : ℤ) : K) * f.coeff (n + 1)) (by
    cases h : f.orderTop with
    | top =>
      refine ⟨0, fun n hn => ?_⟩
      exfalso; apply hn
      have hz : f = 0 := HahnSeries.orderTop_eq_top.mp h
      simp [hz]
    | coe m =>
      refine ⟨m - 1, fun n hn => ?_⟩
      by_contra hlt
      push_neg at hlt
      apply hn
      have hc : f.coeff (n + 1) = 0 := by
        by_contra hne
        have hle : f.orderTop ≤ ((n + 1 : ℤ) : WithTop ℤ) :=
          HahnSeries.orderTop_le_of_coeff_ne_zero hne
        rw [h] at hle
        have : m ≤ n + 1 := WithTop.coe_le_coe.mp hle
        omega
      simp [hc])

theorem main :
    ∀ (K : Type*) [Field K],
      (∀ f : LaurentSeries K, res K (laurentDeriv K f) = 0) ∧
      (∀ (x y ω : LaurentSeries K),
        x.orderTop ≥ (-2 : ℤ) → x.coeff (-2) = 1 → x.coeff (-1) = 0 →
        y.orderTop ≥ (-3 : ℤ) → y.coeff (-3) = -1 → y.coeff (-2) = 0 →
        ω.orderTop ≥ (0 : ℤ) → ω.coeff 0 = 1 → ω.coeff 1 = 0 →
        res K ω = 0 ∧
        res K (y * x⁻¹ * ω) = -1 ∧
        res K (x * ω) = 0) := by
  sorry

end OMA.S_mo_441377
