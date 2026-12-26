import OMAStatements.S_mo_53607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53607.main := by
  refine ⟨⟨fun u ↦ Int.units_eq_one_or u |>.imp (congrArg Units.val) (congrArg Units.val), by decide⟩, ?_⟩
  intro n hn
  constructor
  · intro p ⟨k, hk⟩
    have hn_unit : IsUnit (algebraMap ℤ (Localization.Away (n : ℤ)) (n : ℤ)) :=
      IsLocalization.Away.algebraMap_isUnit (n : ℤ)
    have hmul : algebraMap ℤ (Localization.Away (n : ℤ)) (p : ℤ) *
        algebraMap ℤ (Localization.Away (n : ℤ)) (k : ℤ) =
        algebraMap ℤ (Localization.Away (n : ℤ)) (n : ℤ) := by
      rw [← map_mul]; congr 1; exact_mod_cast hk.symm
    exact isUnit_of_mul_isUnit_left (hmul ▸ hn_unit)
  · intro q hq hcop hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (n : ℤ)) v
    obtain ⟨m, hm⟩ := s.2
    have heq : algebraMap ℤ (Localization.Away (n : ℤ)) ((q : ℤ) * a) =
        algebraMap ℤ (Localization.Away (n : ℤ)) (s.1 : ℤ) := by
      rw [map_mul, ← mul_one (algebraMap ℤ (Localization.Away (n : ℤ)) (s.1 : ℤ))]
      calc algebraMap ℤ _ (q : ℤ) * algebraMap ℤ _ a
          = algebraMap ℤ _ (q : ℤ) * (v * algebraMap ℤ _ (s.1 : ℤ)) := by rw [← hs]
        _ = (algebraMap ℤ _ (q : ℤ) * v) * algebraMap ℤ _ (s.1 : ℤ) := by ring
        _ = 1 * algebraMap ℤ _ (s.1 : ℤ) := by rw [hv]
        _ = algebraMap ℤ _ (s.1 : ℤ) * 1 := by ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (n : ℤ)) _).mp heq
    obtain ⟨r, hr⟩ := c.2
    have hc_ne : (c.1 : ℤ) ≠ 0 := by
      rw [← hr]; exact pow_ne_zero r (by exact_mod_cast (by omega : n ≠ 0))
    have hZ : (q : ℤ) * a = (s.1 : ℤ) := mul_left_cancel₀ hc_ne hc
    rw [← hm] at hZ
    have hdvdZ : (q : ℤ) ∣ ((n : ℤ) ^ m) := ⟨a, hZ.symm⟩
    have hdvdN : q ∣ n ^ m := by exact_mod_cast hdvdZ
    have hdvd : q ∣ n := hq.dvd_of_dvd_pow hdvdN
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
