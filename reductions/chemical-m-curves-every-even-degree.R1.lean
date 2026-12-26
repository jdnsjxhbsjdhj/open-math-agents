import OMAStatements.S_chemical_m_curves_every_even_degree
import Mathlib

/-!
Reduction of `chemical-m-curves-every-even-degree` into its base case and the
two parity classes of the half-degree `n / 2`.

For an even-degree plane curve `h(x, y) = 0` of degree `n = 2k`, the oval
topology and Gudkov-Rokhlin congruence distinguish `k` even (`n ≡ 0 mod 4`)
from `k` odd (`n ≡ 2 mod 4`), while `n = 6` is the lowest open degree:
* `H1`: degree `n = 6` (`M(6) = 11` bounded ovals in the open positive quadrant);
* `H2`: degrees `n ≥ 8` with `n ≡ 0 (mod 4)`;
* `H3`: degrees `n ≥ 10` with `n ≡ 2 (mod 4)`.
-/

namespace OMA.R_chemical_m_curves_every_even_degree_R1

open OMA.S_chemical_m_curves_every_even_degree

/-- If a chemical polynomial has strictly positive constant term, it has no zeros on the
nonnegative coordinate axes, so any connected component of its zero set meeting the open
first quadrant stays wholly inside the open first quadrant. -/
theorem quadrant_confined_of_const_pos (h : MvPolynomial (Fin 2) ℝ)
    (hchem : IsChemical h) (hc0 : 0 < h.coeff 0)
    {C : Set (Fin 2 → ℝ)} (hC : ∃ p ∈ zeroSet h, C = connectedComponentIn (zeroSet h) p)
    (hmeet : ∃ p ∈ C, 0 < p 0 ∧ 0 < p 1) :
    ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1 := by
  have haxis0 : ∀ p : Fin 2 → ℝ, p 1 = 0 → 0 ≤ p 0 → 0 < MvPolynomial.eval p h := by
    intro p hp1 hp0
    rw [MvPolynomial.eval_eq']
    have hnonneg : ∀ d ∈ h.support, 0 ≤ h.coeff d * ∏ i : Fin 2, p i ^ d i := by
      intro d _
      by_cases hd1 : d 1 = 0
      · have hd_eq : d = Finsupp.single 0 (d 0) := by
          ext i; fin_cases i <;> simp [hd1]
        rw [hd_eq]
        have hc := hchem.1 (d 0)
        refine mul_nonneg hc (Finset.prod_nonneg fun i _ => ?_)
        fin_cases i
        · exact pow_nonneg hp0 _
        · simp [hp1]
      · have hp : ∏ i : Fin 2, p i ^ d i = 0 := by
          rw [Fin.prod_univ_two, hp1, zero_pow hd1, mul_zero]
        rw [hp, mul_zero]
    have h0mem : (0 : Fin 2 →₀ ℕ) ∈ h.support := MvPolynomial.mem_support_iff.mpr hc0.ne'
    have hpos : 0 < h.coeff 0 * ∏ i : Fin 2, p i ^ (0 : Fin 2 →₀ ℕ) i := by simpa using hc0
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg h0mem)
  have haxis1 : ∀ p : Fin 2 → ℝ, p 0 = 0 → 0 ≤ p 1 → 0 < MvPolynomial.eval p h := by
    intro p hp0 hp1
    rw [MvPolynomial.eval_eq']
    have hnonneg : ∀ d ∈ h.support, 0 ≤ h.coeff d * ∏ i : Fin 2, p i ^ d i := by
      intro d _
      by_cases hd0 : d 0 = 0
      · have hd_eq : d = Finsupp.single 1 (d 1) := by
          ext i; fin_cases i <;> simp [hd0]
        rw [hd_eq]
        have hc := hchem.2 (d 1)
        refine mul_nonneg hc (Finset.prod_nonneg fun i _ => ?_)
        fin_cases i
        · simp [hp0]
        · exact pow_nonneg hp1 _
      · have hp : ∏ i : Fin 2, p i ^ d i = 0 := by
          rw [Fin.prod_univ_two, hp0, zero_pow hd0, zero_mul]
        rw [hp, mul_zero]
    have h0mem : (0 : Fin 2 →₀ ℕ) ∈ h.support := MvPolynomial.mem_support_iff.mpr hc0.ne'
    have hpos : 0 < h.coeff 0 * ∏ i : Fin 2, p i ^ (0 : Fin 2 →₀ ℕ) i := by simpa using hc0
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg h0mem)
  obtain ⟨q, hqZ, rfl⟩ := hC
  obtain ⟨p0, hp0C, hp0x, hp0y⟩ := hmeet
  let U : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1}
  let V : Set (Fin 2 → ℝ) := {p | p 0 < 0 ∨ p 1 < 0}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hVopen : IsOpen V :=
    (isOpen_lt (continuous_apply 0) continuous_const).union
      (isOpen_lt (continuous_apply 1) continuous_const)
  have hcover : connectedComponentIn (zeroSet h) q ⊆ U ∪ V := by
    intro p hp
    have hpZ : MvPolynomial.eval p h = 0 := connectedComponentIn_subset (zeroSet h) q hp
    by_cases hx : 0 < p 0
    · by_cases hy : 0 < p 1
      · exact .inl ⟨hx, hy⟩
      · have hy0 : p 1 ≤ 0 := le_of_not_gt hy
        rcases lt_or_eq_of_le hy0 with hlt | heq
        · exact .inr (.inr hlt)
        · exact absurd hpZ (haxis0 p heq hx.le).ne'
    · have hx0 : p 0 ≤ 0 := le_of_not_gt hx
      rcases lt_or_eq_of_le hx0 with hlt | heq
      · exact .inr (.inl hlt)
      · by_cases hy : 0 ≤ p 1
        · exact absurd hpZ (haxis1 p heq hy).ne'
        · exact .inr (.inr (lt_of_not_ge hy))
  have hconn : IsPreconnected (connectedComponentIn (zeroSet h) q) :=
    isPreconnected_connectedComponentIn
  intro p hp
  by_contra hnot
  have hpV : p ∈ V := (hcover hp).resolve_left hnot
  have hdisj : (connectedComponentIn (zeroSet h) q ∩ (U ∩ V)).Nonempty :=
    hconn U V hUopen hVopen hcover ⟨p0, hp0C, hp0x, hp0y⟩ ⟨p, hp, hpV⟩
  obtain ⟨z, _, ⟨hzx, hzy⟩, hzv⟩ := hdisj
  rcases hzv with h | h <;> linarith

/-- Base case `n = 6`: existence of a degree-`6` chemical M-curve with `M(6) = 11` ovals in the
open positive quadrant. -/
def H1 : Prop :=
  ∃ h : MvPolynomial (Fin 2) ℝ,
    h.totalDegree = 6 ∧ IsChemical h ∧ IsSmooth h ∧ (boundedComponents h).encard = M 6 ∧
    ∀ C ∈ boundedComponents h, ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1

/-- Degrees `n ≥ 8` divisible by `4` (`n = 4k`, `k ≥ 2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 4 = 0 → ∃ h : MvPolynomial (Fin 2) ℝ,
    h.totalDegree = n ∧ IsChemical h ∧ IsSmooth h ∧ (boundedComponents h).encard = M n ∧
    ∀ C ∈ boundedComponents h, ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1

/-- Degrees `n ≥ 10` congruent to `2` modulo `4` (`n = 4k + 2`, `k ≥ 2`). -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n % 4 = 2 → ∃ h : MvPolynomial (Fin 2) ℝ,
    h.totalDegree = n ∧ IsChemical h ∧ IsSmooth h ∧ (boundedComponents h).encard = M n ∧
    ∀ C ∈ boundedComponents h, ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  intro h1 h2 h3 n hn heven
  obtain ⟨k, hk⟩ := heven
  by_cases h6 : n = 6
  · subst h6; exact h1
  · by_cases h4 : n % 4 = 0
    · exact h2 n (by omega) h4
    · exact h3 n (by omega) (by omega)

end OMA.R_chemical_m_curves_every_even_degree_R1
