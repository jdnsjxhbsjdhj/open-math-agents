import OMAStatements.S_mo_497012
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.R_mo_497012_R1

private theorem canonical_dominant {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x : M.Group} {c : M.Group →₀ LaurentPolynomial ℤ}
    (hx : IsDominant M x) (hc : IsCanonical M x c) (y : M.Group) (hy : c y ≠ 0) :
    IsDominant M y := by
  classical
  by_cases h : y = x
  · exact h.symm ▸ hx
  · by_contra hn
    exact hy (by simpa [hn] using hc.2.1 y h)

private theorem canonical_nonnegative {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x : M.Group} {c : M.Group →₀ LaurentPolynomial ℤ}
    (hc : IsCanonical M x c) (y : M.Group) (n : ℤ)
    (hn : n ∈ (c y).coeff.support) : 0 ≤ n := by
  classical
  have hp : ∃ p : Polynomial ℤ, p.toLaurent = c y := by
    by_cases h : y = x
    · exact ⟨1, by simp [h, hc.1]⟩
    · have hh := hc.2.1 y h
      split at hh
      · obtain ⟨p, hp⟩ := hh
        exact ⟨Polynomial.X * p, by rw [map_mul, Polynomial.toLaurent_X, hp]⟩
      · exact ⟨0, by simp [hh]⟩
  obtain ⟨p, hp⟩ := hp
  rw [← hp, LaurentPolynomial.support_coeff_toLaurent] at hn
  obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hn
  exact Int.natCast_nonneg m

private theorem coefficient_zero_of_no_sum {p q : LaurentPolynomial ℤ} {n : ℤ}
    (h : ∀ i ∈ p.coeff.support, ∀ j ∈ q.coeff.support, i + j ≠ n) :
    (p * q).coeff n = 0 := by
  classical
  by_contra hn
  have hm := AddMonoidAlgebra.support_coeff_mul_subset p q
    (Finsupp.mem_support_iff.mpr hn)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.mem_add.mp hm
  exact h i hi j hj hij

private theorem bound_of_dual_rows {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))} {b : ℕ}
    {x : M.Group} {c : M.Group →₀ LaurentPolynomial ℤ}
    (hx : IsDominant M x) (hc : IsCanonical M x c)
    (rows : ∀ z : M.Group, IsDominant M z →
      ∃ k : M.Group → LaurentPolynomial ℤ,
        k z = 1 ∧ (∀ y n, n ∈ (k y).coeff.support → -(b : ℤ) ≤ n) ∧
        (∀ y, y ≠ z → ∀ n ∈ (k y).coeff.support, n < 0) ∧
        ∀ f : M.Group →₀ LaurentPolynomial ℤ,
          (∀ y, f y ≠ 0 → IsDominant M y) → IsBarInvariant M f →
          LaurentPolynomial.invert (f.sum fun y a => a * k y) = f.sum fun y a => a * k y) :
    ∀ y, (c y).degree ≤ ((b : ℤ) : WithBot ℤ) := by
  classical
  let s := c.support.biUnion fun y => (c y).coeff.support
  have hmax : ∀ n ∈ s, n ≤ (b : ℤ) := by
    intro n hn
    let t := s.max' ⟨n, hn⟩
    have ht : t ∈ s := Finset.max'_mem _ _
    have hle : ∀ i ∈ s, i ≤ t := fun i hi => Finset.le_max' _ _ hi
    by_contra hnb
    have htb : (b : ℤ) < t := (lt_of_not_ge hnb).trans_le (hle n hn)
    obtain ⟨z, hz, hzt⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨k, hkz, hkmin, hkneg, hinv⟩ :=
      rows z (canonical_dominant hx hc z (Finsupp.mem_support_iff.mp hz))
    let p := c.sum fun y a => a * k y
    have hcoeff (i : ℤ) : p.coeff i = ∑ y ∈ c.support, (c y * k y).coeff i := by
      simp only [p, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    have hnegative : p.coeff (-t) = 0 := by
      rw [hcoeff]
      apply Finset.sum_eq_zero
      intro y _
      apply coefficient_zero_of_no_sum
      intro i hi j hj hij
      have := canonical_nonnegative hc y i hi
      have := hkmin y j hj
      omega
    have hpositive : p.coeff t = (c z).coeff t := by
      rw [hcoeff, Finset.sum_eq_single_of_mem z hz]
      · rw [hkz, mul_one]
      · intro y hy hyz
        apply coefficient_zero_of_no_sum
        intro i hi j hj hij
        have := hle i (Finset.mem_biUnion.mpr ⟨y, hy, hi⟩)
        have := hkneg y hyz j hj
        omega
    have hsym : LaurentPolynomial.invert p = p :=
      hinv c (canonical_dominant hx hc) hc.2.2
    have he := congrArg (fun f : LaurentPolynomial ℤ => f.coeff t) hsym
    change (LaurentPolynomial.invert p).coeff t = p.coeff t at he
    rw [LaurentPolynomial.invert_apply, hnegative, hpositive] at he
    exact Finsupp.mem_support_iff.mp hzt he.symm
  intro y
  rw [LaurentPolynomial.degree, Finset.max_le_iff]
  intro i hi
  apply WithBot.coe_le_coe.mpr
  apply hmax
  exact Finset.mem_biUnion.mpr
    ⟨y, Finsupp.mem_support_iff.mpr (fun hy => by simp [hy] at hi), hi⟩

def H1 : Prop :=
  ∀ d : AffineType, ∃ M : CoxeterMatrix (Fin (d.rank + 1)),
    ∀ i j, M.M i j = d.exponent i j

def H2 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    ∀ x : M.Group, IsDominant M x →
      ∃ c : M.Group →₀ LaurentPolynomial ℤ, IsCanonical M x c

-- The rows are the coordinates in the self-dual basis from spherical inversion.
def H3 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    ∃ b : ℕ, ∀ z : M.Group, IsDominant M z →
      ∃ k : M.Group → LaurentPolynomial ℤ,
        k z = 1 ∧
        (∀ y n, n ∈ (k y).coeff.support → -(b : ℤ) ≤ n) ∧
        (∀ y, y ≠ z → ∀ n ∈ (k y).coeff.support, n < 0) ∧
        ∀ c : M.Group →₀ LaurentPolynomial ℤ,
          (∀ y, c y ≠ 0 → IsDominant M y) → IsBarInvariant M c →
          let p := c.sum fun y a => a * k y
          LaurentPolynomial.invert p = p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_497012.main := by
  intro h1 h2 h3 d
  obtain ⟨M, hm⟩ := h1 d
  obtain ⟨b, hb⟩ := h3 d M hm
  refine ⟨M, hm, b, ?_⟩
  intro x y hxy
  obtain ⟨c, hc⟩ := h2 d M hm x hxy.1
  exact ⟨c, hc, bound_of_dual_rows hxy.1 hc hb y⟩

end OMA.R_mo_497012_R1
