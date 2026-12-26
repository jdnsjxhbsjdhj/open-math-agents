import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

/-!
Truncate the Euler product before testing its local distribution. Each subset
of primes up to m specifies one divisibility pattern, whose probability is
given by the Chinese remainder theorem.

H1 is a uniform approximation problem. The average change in the product
from omitted prime divisors is bounded by the sum of 1/p² for p > m,
at most 1/m. At m ≥ h⁻⁴, Markov's inequality allows a displacement h²
with exceptional density at most h².

H2 concerns only finite sums. It asks for a discrepancy from any proposed
positive linear profile on some fixed rescaled interval at arbitrarily
small scales. Allowing the interval to depend on the profile avoids
requiring the mass in a particular window to have lower limit zero.
-/

namespace OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R1

open Set

def H1 : Prop :=
  let mass := fun (m : ℕ) (a b : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a b then
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)
      else 0
  ∀ f : ℝ → ℝ,
  (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
  ∀ h : ℝ, 0 < h → ∀ m : ℕ, 1 ≤ (m : ℝ) * h ^ 4 →
  ∀ a b : ℝ, 0 ≤ a - h ^ 2 → a + h ^ 2 ≤ b → b + h ^ 2 ≤ 1 →
    f b - f (a + h ^ 2) - h ^ 2 ≤ mass m a b ∧
    mass m a b ≤ f (b + h ^ 2) - f a + h ^ 2

def H2 : Prop :=
  let mass := fun (m : ℕ) (a b : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a b then
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)
      else 0
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, (¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) → Irrational x →
    (∀ B > (0 : ℝ), ∃ δ > 0, ∀ d : ℕ, 0 < d → Squarefree d → 0 < |(d.totient : ℝ) / d - x| →
      |(d.totient : ℝ) / d - x| < δ →
      B ≤ (d : ℝ) * |(d.totient : ℝ) / d - x| * (1 + Real.log |(d.totient : ℝ) / d - x|⁻¹)) →
    (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
      (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
    ∀ y > (0 : ℝ), ∃ u v : ℝ, u < v ∧ ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h < δ ∧ ∃ m : ℕ, 1 ≤ (m : ℝ) * h ^ 4 ∧
        ε * h < |mass m (x + u * h) (x + v * h) - y * ((v - u) * h)|

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H1_R2.H1 := by
  intro approx discrepancy f hf x hx hn hi hA hB
  rintro ⟨y, hy, hd⟩
  obtain ⟨u, v, huv, ε, he, bad⟩ := discrepancy x hx hn hi hA hB y hy
  let K := |u| + |v| + 2
  have hk : 0 < K := by unfold K; positivity
  have ht : 0 < ε / (4 * K) := by positivity
  obtain ⟨r, hr, loc⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def ht)
  let R := min r (min x (1 - x))
  have hR : 0 < R := lt_min hr (lt_min hx.1 (sub_pos.mpr hx.2))
  obtain ⟨h, hp, hs, m, hm, hb⟩ := bad
    (min (R / K) (min 1 (min (v - u) (ε / (2 * (y + 1))))))
    (lt_min (by positivity) (lt_min zero_lt_one (lt_min (sub_pos.mpr huv) (by positivity))))
  simp only [lt_min_iff] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hK := (lt_div_iff₀ hk).mp h1
  have small : h ^ 2 ≤ h := by nlinarith
  have bound (w : ℝ) (hw : |w| + 1 ≤ K) (t : ℝ) (ht' : |t| ≤ h) :
      |x + w * h + t - x| ≤ h * K := by
    rw [show x + w * h + t - x = w * h + t by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have ku : |u| + 1 ≤ K := by unfold K; linarith [abs_nonneg v]
  have kv : |v| + 1 ≤ K := by unfold K; linarith [abs_nonneg u]
  have inside (z : ℝ) (hz : |z - x| ≤ h * K) : z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨left, right⟩ := abs_le.mp hz
    have hx0 : h * K < x := (lt_min_iff.mp (lt_min_iff.mp hK).2).1
    have hx1 : h * K < 1 - x := (lt_min_iff.mp (lt_min_iff.mp hK).2).2
    exact ⟨by linarith only [left, hx0], by linarith only [right, hx1]⟩
  have err (z : ℝ) (hz : |z - x| ≤ h * K) :
      |f z - f x - (z - x) * y| ≤ ε * h / 4 := by
    have ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (lt_min_iff.mp (hz.trans_lt hK)).1
    have e := loc ⟨ball, inside z hz⟩
    change ‖f z - f x - (z - x) • y‖ ≤ ε / (4 * K) * ‖z - x‖ at e
    simp only [Real.norm_eq_abs, smul_eq_mul] at e
    refine e.trans ((mul_le_mul_of_nonneg_left hz ht.le).trans ?_)
    field_simp
    <;> linarith
  have au := bound u ku (h ^ 2) (by rwa [abs_of_nonneg (sq_nonneg h)])
  have bv := bound v kv (h ^ 2) (by rwa [abs_of_nonneg (sq_nonneg h)])
  have lo := inside _ (bound u ku (-(h ^ 2)) (by rwa [abs_neg, abs_of_nonneg (sq_nonneg h)]))
  obtain ⟨lower, upper⟩ := approx f hf h hp m hm (x + u * h) (x + v * h)
    (by simpa [sub_eq_add_neg] using lo.1) (by nlinarith) (inside _ bv).2
  have cost : h ^ 2 * y + h ^ 2 ≤ ε * h / 2 := by
    nlinarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < 2 * (y + 1))).mp h4) hp]
  have eu := abs_le.mp (err _ (bound u ku 0 (by simp [hp.le])))
  have ev := abs_le.mp (err _ (bound v kv 0 (by simp [hp.le])))
  simp only [add_zero] at eu ev
  apply (not_lt_of_ge (abs_le.mpr ?_)) hb
  constructor
  · linarith only [lower, ev.1, (abs_le.mp (err _ au)).2, cost]
  · linarith only [upper, eu.1, (abs_le.mp (err _ bv)).2, cost]

end OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R1
