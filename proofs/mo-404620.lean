import OMAStatements.S_mo_404620
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_404620

lemma isotropic (p q r : ℤ) (h : p * r - q ^ 2 = -1) :
    ∃ x y : ℤ, IsCoprime x y ∧ p * x * x + 2 * q * x * y + r * y * y = 0 := by
  by_cases hp : p = 0
  · exact ⟨1, 0, isCoprime_one_left, by subst hp; ring⟩
  · have hg : 0 < Int.gcd (1 - q) p := Int.gcd_pos_of_ne_zero_right _ hp
    obtain ⟨x, y, hc, hx, hy⟩ := Int.exists_gcd_one hg
    refine ⟨x, y, Int.isCoprime_iff_gcd_eq_one.mpr hc, ?_⟩
    have hg' : ((Int.gcd (1 - q) p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    generalize ((Int.gcd (1 - q) p : ℕ) : ℤ) = g at *
    have h0 : g ^ 2 * (p * x * x + 2 * q * x * y + r * y * y) = 0 := by
      have : g ^ 2 * (p * x * x + 2 * q * x * y + r * y * y)
        = p * (x * g) ^ 2 + 2 * q * (x * g) * (y * g) + r * (y * g) ^ 2 := by ring
      rw [this, ← hx, ← hy]
      linear_combination p * h
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hg')

lemma splits (p q r : ℤ) (h : p * r - q ^ 2 = -1) (hp : Even p) (hr : Even r) :
    Splits (Q p q r) := by
  obtain ⟨x, y, ⟨u, v, huv⟩, h0⟩ := isotropic p q r h
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ := hr
  obtain ⟨q', hq'⟩ : ∃ q', q' = (m + m) * x * (-v) + q * (x * u + y * (-v)) + (n + n) * y * u :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = m * v * v - q * v * u + n * u * u := ⟨_, rfl⟩
  have hsq : q' * q' = 1 := by
    have e : ((m + m) * x * x + 2 * q * x * y + (n + n) * y * y) * (2 * s) - q' * q'
        = ((m + m) * (n + n) - q ^ 2) * (u * x + v * y) ^ 2 := by
      rw [hq', hs]; ring
    rw [h0, h, huv] at e
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = q' * s := ⟨_, rfl⟩
  have hab : Q (m + m) q (n + n) (x, y) (-v - k * x, u - k * y) = q' := by
    simp only [Q]
    linear_combination (-k) * h0 - hq'
  refine ⟨(x, y), (-v - k * x, u - k * y), ?_, ?_, ?_, ?_⟩
  · simp only [Q]; linear_combination h0
  · simp only [Q]
    linear_combination k ^ 2 * h0 + 2 * k * hq' - 2 * hs - 2 * q' * hk - 2 * s * hsq
  · rw [hab]; exact IsUnit.of_mul_eq_one _ hsq
  · rintro ⟨v1, v2⟩
    refine ⟨(v1 * (u - k * y) - v2 * (-v - k * x), x * v2 - y * v1), ?_, ?_⟩
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-v1) * huv
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-v2) * huv
    · rintro ⟨c, d⟩ hcd
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hcd
      obtain ⟨h1, h2⟩ := hcd
      ext
      · simp only [h1, h2]; linear_combination (-c) * huv
      · simp only [h1, h2]; linear_combination (-d) * huv

lemma even_of_splits (p q r : ℤ) (h : Splits (Q p q r)) (v : ℤ × ℤ) : Even (Q p q r v v) := by
  obtain ⟨a, b, ha, hb, -, hv⟩ := h
  obtain ⟨c, hc, -⟩ := hv v
  refine ⟨c.1 * c.2 * Q p q r a b, ?_⟩
  rw [hc]
  simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linear_combination c.1 ^ 2 * ha + c.2 ^ 2 * hb

lemma det_neg (p q r : ℤ) (h : p * r - q ^ 2 = 1 ∨ p * r - q ^ 2 = -1) (hp : Even p)
    (hr : Even r) : p * r - q ^ 2 = -1 := by
  refine h.resolve_left fun h => ?_
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ := hr
  rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
  · have : 4 * (m * n - t ^ 2) = 1 := by linear_combination h
    omega
  · have : 4 * (m * n - t ^ 2 - t) = 2 := by linear_combination h
    omega

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_404620.main := by
  intro p q r h
  refine ⟨⟨fun hs => ⟨?_, ?_⟩, fun ⟨hp, hr⟩ => splits p q r (det_neg p q r h hp hr) hp hr⟩,
    det_neg p q r h⟩
  · simpa [OMA.S_mo_404620.Q] using even_of_splits p q r hs (1, 0)
  · simpa [OMA.S_mo_404620.Q] using even_of_splits p q r hs (0, 1)
