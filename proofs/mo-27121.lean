import OMAStatements.S_mo_27121
import Mathlib

namespace OMA_Helpers

open MvPowerSeries in
lemma coeff_pow_aux {A : Type} [CommRing A] (beta : A) (m d : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1)
      ((X 0 + X 1 + C beta * (X 0 * X 1) : MvPowerSeries (Fin 2) A) ^ d)
      = (if d = m + 1 then ((m + 1 : ℕ) : A) else 0) + (if d = m then beta * (m : A) else 0) := by
  obtain ⟨k, hk⟩ := Polynomial.powAddExpansion (X 0 : MvPowerSeries (Fin 2) A)
    (X 1 * (1 + C beta * X 0)) d
  have h : (X 0 + X 1 + C beta * (X 0 * X 1) : MvPowerSeries (Fin 2) A) ^ d
      = X 0 ^ d + C (d : A) * (X 0 ^ (d - 1)) * X 1 + C ((d : A) * beta) * (X 0 ^ (d - 1 + 1)) * X 1
        + (k * (1 + C beta * X 0) ^ 2) * X 1 * X 1 := by
    have h1 : (X 0 + X 1 + C beta * (X 0 * X 1) : MvPowerSeries (Fin 2) A)
      = X 0 + X 1 * (1 + C beta * X 0) := by ring
    rw [h1, hk, map_mul, map_natCast]
    ring
  have e1 : ∀ i j : ℕ, (Finsupp.single (0 : Fin 2) i = Finsupp.single 0 j) ↔ i = j := by
    intro i j
    exact (Finsupp.single_injective _).eq_iff
  have h0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1)
      (X 0 ^ d : MvPowerSeries (Fin 2) A) = 0 := by
    rw [coeff_X_pow, if_neg]
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  have h3 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m)
      ((k * (1 + C beta * X 0) ^ 2) * X 1 : MvPowerSeries (Fin 2) A) = 0 := by
    generalize k * (1 + C beta * X 0) ^ 2 = q
    rw [X, coeff_mul_monomial, if_neg]
    intro h
    have := h 1
    simp at this
  have hX : ∀ q : MvPowerSeries (Fin 2) A,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1) (q * X 1)
        = MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m) q := by
    intro q
    rw [X, coeff_add_mul_monomial, mul_one]
  rw [h, map_add, map_add, map_add, h0, hX, hX, hX, h3, coeff_C_mul, coeff_C_mul,
    coeff_X_pow, coeff_X_pow]
  simp only [e1]
  rcases d with _ | d
  · rcases m with _ | m <;> simp
  · by_cases h1 : m = d
    · subst h1; simp
    · by_cases h2 : m = d + 1
      · subst h2; simp [mul_comm]
      · have h3 : ¬ d = m := fun h => h1 h.symm
        have h4 : ¬ d + 1 = m := fun h => h2 h.symm
        simp [h1, h2, h3, h4]

lemma rec_aux {A : Type} [CommRing A] (beta : A) (f : PowerSeries A)
    (hf : OMA.S_mo_27121.IsLog beta f) (m : ℕ) :
    ((m + 1 : ℕ) : A) * PowerSeries.coeff (m + 1) f + beta * (m : A) * PowerSeries.coeff m f
      = if m = 0 then 1 else 0 := by
  obtain ⟨h0, h1, h⟩ := hf
  have hs : ∀ i : Fin 2, PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) A) :=
    fun i => PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hg : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1
      + MvPowerSeries.C beta * (MvPowerSeries.X 0 * MvPowerSeries.X 1) : MvPowerSeries (Fin 2) A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have H := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1)) h
  rw [map_add, PowerSeries.coeff_subst hg, PowerSeries.coeff_subst (hs 0),
    PowerSeries.coeff_subst (hs 1)] at H
  simp only [coeff_pow_aux] at H
  have hL : (∑ᶠ d : ℕ, PowerSeries.coeff d f • ((if d = m + 1 then ((m + 1 : ℕ) : A) else 0)
      + (if d = m then beta * (m : A) else 0)))
      = ((m + 1 : ℕ) : A) * PowerSeries.coeff (m + 1) f
        + beta * (m : A) * PowerSeries.coeff m f := by
    rw [finsum_eq_sum_of_support_subset (s := {m + 1, m})]
    · rw [Finset.sum_pair (by omega)]
      simp [mul_comm]
    · intro d hd
      by_contra hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hc
      exact hd (by simp [hc.1, hc.2])
  have hR0 : ∀ d : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1)
      (MvPowerSeries.X 0 ^ d : MvPowerSeries (Fin 2) A) = 0 := by
    intro d
    rw [MvPowerSeries.coeff_X_pow, if_neg]
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  have hR1 : ∀ d : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 1)
      (MvPowerSeries.X 1 ^ d : MvPowerSeries (Fin 2) A) = if d = 1 ∧ m = 0 then 1 else 0 := by
    intro d
    rw [MvPowerSeries.coeff_X_pow]
    congr 1
    apply propext
    constructor
    · intro h
      have a := DFunLike.congr_fun h 1
      have b := DFunLike.congr_fun h 0
      simp at a b
      exact ⟨a.symm, b⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hL] at H
  rw [H]
  simp only [hR0, hR1, smul_zero, finsum_zero, zero_add]
  rw [finsum_eq_single _ 1 (by intro d hd; simp [hd])]
  simp [h1]

lemma part1 {A : Type} [CommRing A] (beta : A) (f : PowerSeries A)
    (hf : OMA.S_mo_27121.IsLog beta f) (m : ℕ) :
    ((m + 1 : ℕ) : A) * PowerSeries.coeff (m + 1) f = (-beta) ^ m := by
  induction m with
  | zero => simpa using rec_aux beta f hf 0
  | succ m ih =>
    have h := rec_aux beta f hf (m + 1)
    rw [if_neg (by omega), mul_assoc, ih] at h
    rw [pow_succ]
    linear_combination h

lemma exp_aux {A : Type} [CommRing A] [Algebra ℚ A] (a : A) (ha : IsNilpotent a) :
    ∃ c, IsNilpotent.exp a = 1 + a + a ^ 2 * c := by
  obtain ⟨k, hk⟩ := ha
  have h2 : a ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ', Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range k, ((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ i, ?_⟩
  rw [Finset.mul_sum]
  have : ∀ i ∈ Finset.range k, ((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ (i + 1 + 1)
      = a ^ 2 * (((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ i) := by
    intro i _
    rw [mul_smul_comm]
    congr 1
    ring
  rw [Finset.sum_congr rfl this]
  simp
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_27121.main := by
  have P1 : ∀ (A : Type) [CommRing A] (beta : A) (f : PowerSeries A),
      OMA.S_mo_27121.IsLog beta f →
        ∀ n : ℕ, 1 ≤ n → (n : A) * PowerSeries.coeff n f = (-beta) ^ (n - 1) := by
    intro A _ beta f hf n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact part1 beta f hf m
  refine ⟨P1, ?_, ?_, ?_⟩
  · rintro A _ beta p hp h0 hb ⟨f, hf⟩
    have h := P1 A beta f hf p (by omega)
    rw [h0, zero_mul, neg_pow] at h
    apply hb
    have h2 : ((-1 : A) ^ (p - 1)) * (-1) ^ (p - 1) = 1 := by
      rw [← mul_pow]; simp
    calc beta ^ (p - 1) = ((-1 : A) ^ (p - 1)) * ((-1) ^ (p - 1) * beta ^ (p - 1)) := by
          rw [← mul_assoc, h2, one_mul]
      _ = 0 := by rw [← h, mul_zero]
  · rintro ⟨f, hf⟩
    have h := P1 ℤ 1 f hf 2 (by omega)
    norm_num at h
    omega
  · intro A _ _ beta e
    have hbb : ((beta⁻¹ : Aˣ) : A) * (beta : A) = 1 := by simp
    have hn : ∀ s : A, IsNilpotent s → IsNilpotent ((beta : A) * s) :=
      fun s hs => (Commute.all _ _).isNilpotent_mul_left hs
    refine ⟨?_, ?_, ?_⟩
    · intro s t hs ht
      simp only [e]
      rw [mul_add, IsNilpotent.exp_add_of_commute (Commute.all _ _) (hn s hs) (hn t ht)]
      generalize IsNilpotent.exp ((beta : A) * s) = E
      generalize IsNilpotent.exp ((beta : A) * t) = F
      linear_combination (-((beta⁻¹ : Aˣ) : A) * (E - 1) * (F - 1)) * hbb
    · intro s hs
      obtain ⟨c, hc⟩ := exp_aux _ (hn s hs)
      have : e s = (((beta⁻¹ : Aˣ) : A) * (1 + beta * s * c)) * (beta * s) := by
        simp only [e]
        rw [hc]; ring
      rw [this]
      exact (Commute.all _ _).isNilpotent_mul_left (hn s hs)
    · intro s t hs ht hst
      simp only [e] at hst
      have h1 : IsNilpotent.exp ((beta : A) * s) = IsNilpotent.exp ((beta : A) * t) := by
        have := (Units.mul_right_inj beta⁻¹).mp hst
        linear_combination this
      have hd : IsNilpotent ((beta : A) * (s - t)) :=
        hn _ ((Commute.all _ _).isNilpotent_sub hs ht)
      have h2 : (beta : A) * s = beta * t + beta * (s - t) := by ring
      rw [h2, IsNilpotent.exp_add_of_commute (Commute.all _ _) (hn t ht) hd] at h1
      have h3 : IsNilpotent.exp ((beta : A) * (s - t)) = 1 := by
        have hu := IsNilpotent.isUnit_exp (hn t ht)
        exact hu.mul_left_cancel (by rw [h1, mul_one])
      obtain ⟨c, hc⟩ := exp_aux _ hd
      rw [h3] at hc
      have hu : IsUnit (1 + (beta : A) * (s - t) * c) :=
        IsNilpotent.isUnit_one_add ((Commute.all _ _).isNilpotent_mul_right hd)
      have h4 : (1 + (beta : A) * (s - t) * c) * (beta * (s - t)) = 0 := by
        linear_combination -hc
      have h5 := (hu.mul_right_eq_zero).mp h4
      have h6 := (Units.mul_right_eq_zero beta).mp h5
      exact sub_eq_zero.mp h6
