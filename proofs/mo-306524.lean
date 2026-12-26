import OMAStatements.S_mo_306524
import Mathlib

namespace OMA_Helpers
open LaurentPolynomial OMA.S_mo_306524

noncomputable def aug : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

lemma aug_T (z : ℤ) : aug (T z) = 1 := by simp [aug]

lemma frob_T (p : ℕ) (z : ℤ) : frob p (T z) = T ((p : ℤ) * z) := by
  exact AddMonoidAlgebra.mapDomain_single

lemma aug_weyl (n : ℕ) : aug (weyl n) = n + 1 := by
  simp [weyl, map_sum, aug_T]

lemma aug_frob (p : ℕ) (x : ℤ[T;T⁻¹]) : aug (frob p x) = aug x := by
  induction x using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    have h : (C a : ℤ[T;T⁻¹]) = ((a : ℤ) : ℤ[T;T⁻¹]) := by simp
    rw [h, map_mul, map_mul, map_mul, map_intCast, frob_T, aug_T, aug_T]

lemma sum_mul {R : Type*} [AddCommMonoid R] (g : ℕ → R) (p b : ℕ) :
    ∑ i ∈ Finset.range (p * b), g i
      = ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range p, g (p * j + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma weyl_mul (p b n : ℕ) (hp : 1 ≤ p) (h : n + 1 = p * (b + 1)) :
    weyl (p - 1) * frob p (weyl b) = weyl n := by
  unfold weyl
  rw [h, sum_mul, map_sum, Finset.sum_mul_sum, Finset.sum_comm, Nat.sub_add_cancel hp]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [frob_T, ← T_add]
  congr 1
  have h' : (n : ℤ) = p * (b + 1) - 1 := by
    have : ((n + 1 : ℕ) : ℤ) = ((p * (b + 1) : ℕ) : ℤ) := by rw [h]
    push_cast at this; linarith
  rw [h']
  push_cast [Nat.cast_sub hp]
  ring

lemma tilt_lt {p n : ℕ} (h : n < p) : tilt p n = weyl n := by
  rw [tilt, dif_pos (Or.inl h)]

lemma tilt_ge {p n : ℕ} (hp : 2 ≤ p) (h : p ≤ n) :
    tilt p n = small p ((n + 1) % p) * frob p (tilt p ((n + 1) / p - 1)) := by
  rw [tilt, dif_neg (by omega)]

lemma quant_ge {p n : ℕ} (h : p ≤ n) :
    quant p n = small p ((n + 1) % p) * frob p (weyl ((n + 1) / p - 1)) := by
  rw [quant, if_neg (by omega)]

lemma tilt_eq {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : ∀ c m, c < p → m + 1 = c * p ^ k →
    tilt p m = weyl m := by
  induction k with
  | zero => intro c m hc h; exact tilt_lt (by simp at h; omega)
  | succ k ih =>
    intro c m hc h
    by_cases hm : m < p
    · exact tilt_lt hm
    have h2 : m + 1 = p * (c * p ^ k) := by rw [h]; ring
    have h3 : (m + 1) % p = 0 := by rw [h2]; simp
    have h4 : (m + 1) / p = c * p ^ k := by rw [h2]; exact Nat.mul_div_cancel_left _ (by omega)
    have h5 : 1 ≤ c * p ^ k := by
      rcases Nat.eq_zero_or_pos (c * p ^ k) with h0 | h0
      · rw [h0] at h2; omega
      · exact h0
    rw [tilt_ge hp (by omega), h3, h4, ih c (c * p ^ k - 1) hc (by omega), small, if_pos rfl]
    exact weyl_mul p _ m (by omega) (by rw [Nat.sub_add_cancel h5, h2])

lemma aug_small {p r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    aug (small p r) = if r = 0 then (p : ℤ) else 2 * p := by
  unfold small
  split_ifs with h
  · rw [aug_weyl]; omega
  · rw [map_add, aug_weyl, aug_weyl]; omega

lemma dim {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : (m : ℤ) + 1 ≤ aug (tilt p m) ∧
    (aug (tilt p m) = m + 1 → ∃ c k, c < p ∧ m + 1 = c * p ^ k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm : m < p
  · rw [tilt_lt hm, aug_weyl]
    refine ⟨le_rfl, fun _ => ?_⟩
    by_cases h : m + 1 = p
    · exact ⟨1, 1, by omega, by simpa using h⟩
    · exact ⟨m + 1, 0, by omega, by simp⟩
  have hr : (m + 1) % p < p := Nat.mod_lt _ (by omega)
  have hd := Nat.div_add_mod (m + 1) p
  have hb : 1 ≤ (m + 1) / p := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (by omega) (by omega)
  rw [tilt_ge hp (by omega), map_mul, aug_frob, aug_small hp hr]
  obtain ⟨i1, i2⟩ := ih ((m + 1) / p - 1) (by omega)
  generalize (m + 1) % p = r at *
  generalize (m + 1) / p = b at *
  generalize aug (tilt p (b - 1)) = x at *
  have hb' : ((b - 1 : ℕ) : ℤ) + 1 = b := by exact_mod_cast Nat.sub_add_cancel hb
  rw [hb'] at i1 i2
  have hdz : (p : ℤ) * b + r = m + 1 := by exact_mod_cast hd
  have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hrz : (r : ℤ) < p := by exact_mod_cast hr
  have hp0 : (p : ℤ) ≠ 0 := by linarith
  split_ifs with h0
  · subst h0
    refine ⟨by push_cast at hdz; nlinarith, fun h => ?_⟩
    have : x = b := by
      have : (p : ℤ) * x = p * b := by push_cast at hdz; linarith
      exact mul_left_cancel₀ hp0 this
    obtain ⟨c, k, hc, hk⟩ := i2 this
    refine ⟨c, k + 1, hc, ?_⟩
    rw [Nat.sub_add_cancel hb] at hk
    rw [← hd, hk]; ring
  · have : (m : ℤ) + 1 < 2 * p * x := by nlinarith
    exact ⟨this.le, fun h => absurd h this.ne'⟩

lemma agree {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (h : p ≤ n) :
    tilt p n = quant p n ↔ ∃ c k, c < p ∧ (n + 1) / p = c * p ^ k := by
  have hb : 1 ≤ (n + 1) / p := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have hr : (n + 1) % p < p := Nat.mod_lt _ (by omega)
  rw [tilt_ge hp h, quant_ge h]
  constructor
  · intro e
    have e2 := congrArg aug e
    rw [map_mul, map_mul, aug_frob, aug_frob, aug_small hp hr, aug_weyl] at e2
    have e3 := mul_left_cancel₀ (by split_ifs <;> omega) e2
    obtain ⟨c, k, hc, hk⟩ := (dim hp _).2 e3
    exact ⟨c, k, hc, by rw [← hk, Nat.sub_add_cancel hb]⟩
  · rintro ⟨c, k, hc, hk⟩
    rw [tilt_eq hp k c _ hc (by rw [← hk, Nat.sub_add_cancel hb])]

lemma one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : tilt p n = quant p n ↔
    ∃ c k r, c < p ∧ 1 ≤ k ∧ r < p ∧ n + 1 = c * p ^ k + r := by
  by_cases h : n < p
  · rw [tilt_lt h, quant, if_pos h]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    by_cases h' : n + 1 = p
    · exact ⟨1, 1, 0, by omega, le_rfl, by omega, by simpa using h'⟩
    · exact ⟨0, 1, n + 1, by omega, le_rfl, by omega, by simp⟩
  rw [agree hp (by omega)]
  constructor
  · rintro ⟨c, k, hc, hk⟩
    refine ⟨c, k + 1, (n + 1) % p, hc, by omega, Nat.mod_lt _ (by omega), ?_⟩
    have := Nat.div_add_mod (n + 1) p
    rw [hk] at this
    rw [pow_succ]; linarith
  · rintro ⟨c, k, r, hc, hk, hr, e⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨c, j, hc, ?_⟩
    have : n + 1 = r + p * (c * p ^ j) := by rw [e]; ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_306524 in
theorem OMA.solution : type_of% @OMA.S_mo_306524.main := by
  intro p hpp
  have hp := hpp.two_le
  have hsq : p ^ 2 + p - 1 + 1 = p * (p + 1) := by
    have : p ^ 2 + p = p * (p + 1) := by ring
    omega
  have hge : p ≤ p ^ 2 + p - 1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ p ^ 2 + p by nlinarith)]
  have hdiv : (p ^ 2 + p - 1 + 1) / p = p + 1 := by
    rw [hsq]; exact Nat.mul_div_cancel_left _ (by omega)
  have hmod : (p ^ 2 + p - 1 + 1) % p = 0 := by rw [hsq]; simp
  refine ⟨one hp, fun n => ⟨fun h => ?_, fun h m hm => ?_⟩, ?_, ?_⟩
  · by_contra hn
    obtain ⟨c, k, hc, hk⟩ := (agree hp hge).1 (h _ (not_lt.1 hn))
    rw [hdiv] at hk
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have h1 : p ∣ p + 1 := ⟨c * p ^ k, by rw [hk]; ring⟩
      have h2 := (Nat.dvd_add_right (dvd_refl p)).1 h1
      have := Nat.le_of_dvd one_pos h2
      omega
  · by_cases hmp : m < p
    · rw [tilt_lt hmp, quant, if_pos hmp]
    refine (agree hp (by omega)).2 ?_
    have : (m + 1) / p < p + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← hsq]; omega
    by_cases h1 : (m + 1) / p = p
    · exact ⟨1, 1, by omega, by simpa using h1⟩
    · exact ⟨(m + 1) / p, 0, by omega, by simp⟩
  · rw [quant_ge hge, hmod, hdiv, small, if_pos rfl]
    exact weyl_mul p p _ (by omega) hsq
  · have a1 : (p + 1) / p = 1 := by
      rw [Nat.add_div_left _ (by omega), Nat.div_eq_of_lt (by omega)]
    have a2 : (p + 1) % p = 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have a3 : frob p (weyl 0) = 1 := by simp [weyl, frob_T]
    rw [tilt_ge hp hge, hmod, hdiv, Nat.add_sub_cancel, tilt_ge hp le_rfl, a1, a2,
      tilt_lt (show 1 - 1 < p by omega), Nat.sub_self, a3, mul_one, small, if_pos rfl, small,
      if_neg one_ne_zero, Nat.sub_add_cancel (by omega : 1 ≤ p), map_add, mul_add,
      weyl_mul p p _ (by omega) hsq, weyl_mul p (p - 1 - 1) (p ^ 2 - p - 1) (by omega) ?_]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have : (q + 2) ^ 2 = (q + 2) * (q + 1) + (q + 2) := by ring
    have h3 : 0 < (q + 2) * (q + 1) := by positivity
    have h4 : q + 2 - 1 - 1 + 1 = q + 1 := by omega
    rw [h4]; omega
