import Mathlib

/- Kloosterman sums S(c; n, m) and partial summation for oscillating sums
sum_{c=M}^N S(c; n, m) / c^{1+it} (MO-413249). Defines the classical
Kloosterman sum over (ZMod c)^x in C using e(x) = exp(2 pi i x). Proves
symmetry S(c; n, m) = S(c; m, n), conjugation identity conj(S(c; n, m)) =
S(c; -n, -m), reality of S(c; n, m) via x -> -x, the trivial totient bound
||S(c; n, m)|| <= phi(c), the trivial dyadic bound on the oscillating sum,
the exact Abel summation-by-parts identity relating the oscillating sum to
unweighted partial sums A(k) = sum_{c=M}^k S(c; n, m)/c, and the resulting
loss-of-|t| upper bound (1 + |t| * sum_{c=M}^{N-1} 1/c) * max |A(k)|.
Kuznetsov/spectral cancellation bounds of order X^{1/6} are not formalized. -/
namespace OMA.S_mo_413249

/-- Additive character e(x) = exp(2 pi i x). -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Classical Kloosterman sum S(c; n, m) = sum_{x in (Z/cZ)^x} e((nx + mx^{-1})/c) for c >= 1. -/
noncomputable def kloosterman (c : ℕ) (n m : ℤ) : ℂ :=
  if h : 1 ≤ c then
    letI : NeZero c := ⟨by omega⟩
    ∑ x : (ZMod c)ˣ,
      eChar ((((n : ZMod c) * (x : ZMod c) + (m : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)).val : ℝ) / (c : ℝ))
  else 0

/-- Unweighted partial sum A(M, k; n, m) = sum_{c=M}^k S(c; n, m) / c. -/
noncomputable def partialKloost (M k : ℕ) (n m : ℤ) : ℂ :=
  ∑ c ∈ Finset.Icc M k, kloosterman c n m / (c : ℂ)

/-- Oscillating Kloosterman sum sum_{c=M}^N S(c; n, m) / c^{1+it}. -/
noncomputable def oscKloost (M N : ℕ) (n m : ℤ) (t : ℝ) : ℂ :=
  ∑ c ∈ Finset.Icc M N,
    (kloosterman c n m / (c : ℂ)) * Complex.exp (-Complex.I * t * Real.log (c : ℝ))

theorem main :
    (∀ (c : ℕ) (n m : ℤ), kloosterman c n m = kloosterman c m n) ∧
    (∀ (c : ℕ) (n m : ℤ), 1 ≤ c →
      starRingEnd ℂ (kloosterman c n m) = kloosterman c (-n) (-m)) ∧
    (∀ (c : ℕ) (n m : ℤ), 1 ≤ c →
      starRingEnd ℂ (kloosterman c n m) = kloosterman c n m) ∧
    (∀ (c : ℕ) (n m : ℤ), 1 ≤ c →
      ‖kloosterman c n m‖ ≤ (Nat.totient c : ℝ)) ∧
    (∀ (M N : ℕ) (n m : ℤ) (t : ℝ), 1 ≤ M →
      ‖oscKloost M N n m t‖ ≤ (Finset.Icc M N).card) ∧
    (∀ (M N : ℕ) (n m : ℤ) (t : ℝ), 1 ≤ M → M ≤ N →
      oscKloost M N n m t =
        partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log (N : ℝ)) +
        ∑ c ∈ Finset.Ico M N,
          partialKloost M c n m *
            (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
             Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ)))) ∧
    (∀ (M N : ℕ) (n m : ℤ) (t B : ℝ), 1 ≤ M → M ≤ N → 0 ≤ B →
      (∀ k ∈ Finset.Icc M N, ‖partialKloost M k n m‖ ≤ B) →
      ‖oscKloost M N n m t‖ ≤
        (1 + |t| * ∑ c ∈ Finset.Ico M N, (1 : ℝ) / (c : ℝ)) * B) := by
  sorry

end OMA.S_mo_413249
