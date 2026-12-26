import OMAStatements.S_mo_126309

/-!
# The multiplication H^1 x H^1 to H^2 mod 2 over Q_p and the congruence class of p

Source: https://mathoverflow.net/questions/126309
Credit: @Kay0k1
-/

namespace Mo126309

open OMA.S_mo_126309 Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

lemma toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma toZMod_intCast (u : ℤ) : PadicInt.toZMod (u : ℤ_[p]) = (u : ZMod p) := map_intCast _ u

lemma two_ne (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

/-- Hensel lifting of a root of a X^2 = c. -/
lemma lift_sq (h2 : p ≠ 2) (a c x0 : ℤ_[p])
    (h0 : PadicInt.toZMod a * PadicInt.toZMod x0 ^ 2 = PadicInt.toZMod c)
    (ha : PadicInt.toZMod a ≠ 0) (hx : PadicInt.toZMod x0 ≠ 0) :
    ∃ x : ℤ_[p], a * x ^ 2 = c := by
  set F : Polynomial ℤ_[p] := C a * X ^ 2 - C c with hF
  have hev : ∀ t : ℤ_[p], F.aeval t = a * t ^ 2 - c := by
    intro t
    simp [hF]
  have hder : F.derivative.aeval x0 = a * (2 * x0) := by
    simp [hF, derivative_mul, derivative_pow]
  have h1 : ‖F.derivative.aeval x0‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    rw [← toZMod_eq_zero_iff, hder] at hlt
    rw [map_mul, map_mul, map_ofNat] at hlt
    exact mul_ne_zero ha (mul_ne_zero (two_ne p h2) hx) hlt
  have h3 : ‖F.aeval x0‖ < ‖F.derivative.aeval x0‖ ^ 2 := by
    rw [h1, one_pow, ← toZMod_eq_zero_iff, hev, map_sub, map_mul, map_pow, h0, sub_self]
  obtain ⟨z, hz, _⟩ := hensels_lemma h3
  refine ⟨z, ?_⟩
  rw [hev] at hz
  exact sub_eq_zero.mp hz

lemma units_pair (h2 : p ≠ 2) (u v : ℤ) (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    H p u v := by
  have hu' : (u : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv' : (v : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact Nat.odd_iff.mp (hp.out.odd_of_ne_two h2)
  have hf : (C (u : ZMod p) * X ^ 2).degree = 2 := degree_C_mul_X_pow 2 hu'
  have hg : (C (v : ZMod p) * X ^ 2 - C 1).degree = 2 := by
    have h := degree_C_mul_X_pow 2 hv'
    rw [degree_sub_C (by rw [h]; decide), h]
    rfl
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub] at hab
  have hsur : Function.Surjective (PadicInt.toZMod (p := p)) := by
    intro t
    refine ⟨(t.val : ℤ_[p]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨x0, hx0⟩ := hsur a
  obtain ⟨y0, hy0⟩ := hsur b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      rw [ha, hb] at hab
      simp at hab
    have h0 : PadicInt.toZMod (v : ℤ_[p]) * PadicInt.toZMod y0 ^ 2
        = PadicInt.toZMod (1 - (u : ℤ_[p]) * x0 ^ 2) := by
      rw [map_sub, map_one, map_mul, map_pow, toZMod_intCast, toZMod_intCast, hx0, hy0]
      linear_combination hab
    obtain ⟨y, hy⟩ := lift_sq p h2 _ _ y0 h0 (by rwa [toZMod_intCast]) (by rwa [hy0])
    refine ⟨x0, y, 1, fun h => one_ne_zero h.2.2, ?_⟩
    have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hy
    push_cast at this
    linear_combination -this
  · have h0 : PadicInt.toZMod (u : ℤ_[p]) * PadicInt.toZMod x0 ^ 2
        = PadicInt.toZMod (1 - (v : ℤ_[p]) * y0 ^ 2) := by
      rw [map_sub, map_one, map_mul, map_pow, toZMod_intCast, toZMod_intCast, hx0, hy0]
      linear_combination hab
    obtain ⟨x, hx⟩ := lift_sq p h2 _ _ x0 h0 (by rwa [toZMod_intCast]) (by rwa [hx0])
    refine ⟨x, y0, 1, fun h => one_ne_zero h.2.2, ?_⟩
    have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hx
    push_cast at this
    linear_combination -this

lemma norm_form_aux (u : ℤ) (hu : ¬ IsSquare (u : ZMod p)) (z x : ℤ_[p])
    (h1 : ‖z‖ = 1 ∨ ‖x‖ = 1) : ‖z ^ 2 - (u : ℤ_[p]) * x ^ 2‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
  rw [← toZMod_eq_zero_iff, map_sub, map_mul, map_pow, map_pow, toZMod_intCast, sub_eq_zero] at hlt
  have hunit : ∀ t : ℤ_[p], ‖t‖ = 1 → PadicInt.toZMod t ≠ 0 := by
    intro t ht h
    rw [toZMod_eq_zero_iff, ht] at h
    exact lt_irrefl _ h
  by_cases hx : PadicInt.toZMod x = 0
  · rw [hx] at hlt
    have hz : PadicInt.toZMod z = 0 := by
      have : PadicInt.toZMod z ^ 2 = 0 := by rw [hlt]; ring
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rcases h1 with h | h
    · exact hunit z h hz
    · exact hunit x h hx
  · apply hu
    refine ⟨PadicInt.toZMod z / PadicInt.toZMod x, ?_⟩
    field_simp
    linear_combination -hlt

lemma norm_form (u : ℤ) (hu : ¬ IsSquare (u : ZMod p)) (z x : ℚ_[p]) :
    ∃ m : ℚ_[p], ‖z ^ 2 - (u : ℚ_[p]) * x ^ 2‖ = ‖m‖ ^ 2 ∧ (m = 0 → z = 0 ∧ x = 0) := by
  have key : ∀ m : ℚ_[p], m ≠ 0 → ‖z‖ ≤ ‖m‖ → ‖x‖ ≤ ‖m‖ → (m = z ∨ m = x) →
      ‖z ^ 2 - (u : ℚ_[p]) * x ^ 2‖ = ‖m‖ ^ 2 := by
    intro m hm hz hx hor
    have hmn : 0 < ‖m‖ := norm_pos_iff.mpr hm
    have hz1 : ‖z / m‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hmn).mpr hz
    have hx1 : ‖x / m‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hmn).mpr hx
    have h := norm_form_aux p u hu ⟨z / m, hz1⟩ ⟨x / m, hx1⟩ (by
      rcases hor with h | h
      · left
        change ‖z / m‖ = 1
        rw [← h, div_self hm, norm_one]
      · right
        change ‖x / m‖ = 1
        rw [← h, div_self hm, norm_one])
    replace h : ‖(z / m) ^ 2 - (u : ℚ_[p]) * (x / m) ^ 2‖ = 1 := h
    have e : z ^ 2 - (u : ℚ_[p]) * x ^ 2 = m ^ 2 * ((z / m) ^ 2 - (u : ℚ_[p]) * (x / m) ^ 2) := by
      field_simp
    rw [e, norm_mul, norm_pow, h, mul_one]
  by_cases h0 : z = 0 ∧ x = 0
  · refine ⟨0, ?_, fun _ => h0⟩
    simp [h0.1, h0.2]
  rcases le_total ‖x‖ ‖z‖ with h | h
  · have hz : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero, norm_le_zero_iff] at h
      exact h0 ⟨hz, h⟩
    exact ⟨z, key z hz le_rfl h (Or.inl rfl), fun e => absurd e hz⟩
  · have hx : x ≠ 0 := by
      intro hx
      rw [hx, norm_zero, norm_le_zero_iff] at h
      exact h0 ⟨h, hx⟩
    exact ⟨x, key x hx h le_rfl (Or.inr rfl), fun e => absurd e hx⟩

/-- Norms of the form ‖a‖^2 and p^-1 ‖b‖^2 never coincide for nonzero a, b. -/
lemma parity (a b : ℚ_[p]) (ha : a ≠ 0) (hb : b ≠ 0) : ‖a‖ ^ 2 ≠ ‖(p : ℚ_[p]) * b ^ 2‖ := by
  intro h
  rw [← norm_pow] at h
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : a ^ 2 ≠ 0 := pow_ne_zero _ ha
  have h2 : (p : ℚ_[p]) * b ^ 2 ≠ 0 := mul_ne_zero hp0 (pow_ne_zero _ hb)
  rw [Padic.norm_eq_zpow_neg_valuation h1, Padic.norm_eq_zpow_neg_valuation h2] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h3 := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp1.ne' h
  rw [neg_inj, Padic.valuation_mul hp0 (pow_ne_zero _ hb), Padic.valuation_pow,
    Padic.valuation_pow, Padic.valuation_p] at h3
  push_cast at h3
  omega

lemma unit_p (u : ℤ) (hu : ¬ IsSquare (u : ZMod p)) : ¬ H p u p := by
  rintro ⟨x, y, z, hne, h⟩
  obtain ⟨m, hm, hm0⟩ := norm_form p u hu z x
  have e : z ^ 2 - (u : ℚ_[p]) * x ^ 2 = (p : ℚ_[p]) * y ^ 2 := by linear_combination h
  rw [e] at hm
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases hy : y = 0
  · have : m = 0 := by
      rw [hy] at hm
      simpa using hm.symm
    exact hne ⟨(hm0 this).2, hy, (hm0 this).1⟩
  · by_cases hmz : m = 0
    · rw [hmz] at hm
      simp [hy, hp.out.ne_zero] at hm
    · exact parity p m y hmz hy hm.symm

lemma p_p (h2 : p ≠ 2) : H p p p ↔ p % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  constructor
  · rintro ⟨x, y, z, hne, h⟩
    by_contra h4
    have h3 : p % 4 = 3 := by omega
    have hns : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
      push_cast
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    obtain ⟨m, hm, hm0⟩ := norm_form p (-1) hns x y
    have e : x ^ 2 - (((-1 : ℤ)) : ℚ_[p]) * y ^ 2 = x ^ 2 + y ^ 2 := by push_cast; ring
    rw [e] at hm
    have h' : z ^ 2 = (p : ℚ_[p]) * (x ^ 2 + y ^ 2) := by linear_combination h
    have hn := congrArg norm h'
    rw [norm_pow, norm_mul, hm, ← norm_pow m, ← norm_mul] at hn
    by_cases hmz : m = 0
    · obtain ⟨hx, hy⟩ := hm0 hmz
      rw [hmz] at hn
      simp at hn
      exact hne ⟨hx, hy, hn⟩
    · by_cases hz : z = 0
      · rw [hz] at hn
        simp [hmz, hp.out.ne_zero] at hn
      · exact parity p z m hz hmz hn
  · intro h4
    have hs : IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    obtain ⟨r, hr⟩ := hs
    have hr0 : r ≠ 0 := by
      intro h
      rw [h] at hr
      simp at hr
    obtain ⟨r0, hr0'⟩ : ∃ t : ℤ_[p], PadicInt.toZMod t = r :=
      ⟨(r.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have h0 : PadicInt.toZMod (1 : ℤ_[p]) * PadicInt.toZMod r0 ^ 2
        = PadicInt.toZMod (-1 : ℤ_[p]) := by
      rw [map_one, map_neg, map_one, hr0', one_mul, sq, hr]
    obtain ⟨i, hi⟩ := lift_sq p h2 1 (-1) r0 h0 (by simp) (by rwa [hr0'])
    have hi' := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hi
    push_cast at hi'
    refine ⟨1, i, 0, fun h => one_ne_zero h.1, ?_⟩
    linear_combination (-(p : ℚ_[p])) * hi'

lemma all_squares (h2 : p ≠ 2) : (∀ a : ℚ_[p], a ≠ 0 → H p a a) ↔ p % 4 = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  constructor
  · intro h
    exact (p_p p h2).mp (h p hp0)
  · intro h4 a _
    obtain ⟨x, y, z, hne, h⟩ := (p_p p h2).mpr h4
    -- a square root of -1 in Q_p
    have hs : IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    obtain ⟨r, hr⟩ := hs
    have hr0 : r ≠ 0 := by
      intro h
      rw [h] at hr
      simp at hr
    obtain ⟨r0, hr0'⟩ : ∃ t : ℤ_[p], PadicInt.toZMod t = r :=
      ⟨(r.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have h0 : PadicInt.toZMod (1 : ℤ_[p]) * PadicInt.toZMod r0 ^ 2
        = PadicInt.toZMod (-1 : ℤ_[p]) := by
      rw [map_one, map_neg, map_one, hr0', one_mul, sq, hr]
    obtain ⟨i, hi⟩ := lift_sq p h2 1 (-1) r0 h0 (by simp) (by rwa [hr0'])
    have hi' := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hi
    push_cast at hi'
    refine ⟨1, i, 0, fun h => one_ne_zero h.1, ?_⟩
    linear_combination (-a) * hi'

end Mo126309

theorem OMA.solution : type_of% @OMA.S_mo_126309.main := by
  intro p _ h2
  exact ⟨fun u v hu hv => Mo126309.units_pair p h2 u v hu hv,
    fun u hu => Mo126309.unit_p p u hu, Mo126309.p_p p h2, Mo126309.all_squares p h2⟩
