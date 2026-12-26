import OMAStatements.S_mo_378285
import Mathlib

namespace OMA_Helpers

lemma conj_mul_one {a : ℂ} (h : ‖a‖ = 1) : a * (starRingEnd ℂ) a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

lemma four {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a + b + c + d = 0) : b = -a ∨ c = -a ∨ d = -a := by
  have h2 := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_zero] at h2
  have a1 := conj_mul_one ha
  have b1 := conj_mul_one hb
  have c1 := conj_mul_one hc
  have d1 := conj_mul_one hd
  generalize (starRingEnd ℂ) a = a' at *
  generalize (starRingEnd ℂ) b = b' at *
  generalize (starRingEnd ℂ) c = c' at *
  generalize (starRingEnd ℂ) d = d' at *
  have e3 : b*c*d + a*c*d + a*b*d + a*b*c = 0 := by
    linear_combination (a*b*c*d) * h2 - b*c*d*a1 - a*c*d*b1 - a*b*d*c1 - a*b*c*d1
  have : (b + a) * ((c + a) * (d + a)) = 0 := by
    linear_combination a^2 * h + e3
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (eq_neg_of_add_eq_zero_left h)
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

lemma ne_neg {a : ℂ} (ha : ‖a‖ = 1) : a ≠ -a := by
  intro h
  have : a = 0 := by linear_combination h / 2
  simp [this] at ha

lemma nrm {x y : ℝ} (h : x * x + y * y = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_one]

lemma sq3 : ∃ s : ℝ, s * s = 3 ∧ 17/10 < s ∧ s < 9/5 := by
  refine ⟨√3, Real.mul_self_sqrt (by norm_num), ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma tri : ∃ e : Fin 3 → ℂ, Function.Injective e ∧ (∀ j, ‖e j‖ = 1) ∧ ∑ j, e j = 0 ∧
    ∀ k, e k ≠ -e 0 := by
  obtain ⟨s, hs, h1, h2⟩ := sq3
  refine ⟨![⟨1, 0⟩, ⟨-1/2, s/2⟩, ⟨-1/2, -s/2⟩], ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [Complex.ext_iff] at h; try linarith)
  · intro j
    fin_cases j <;> exact nrm (by nlinarith)
  · simp [Fin.sum_univ_succ, Complex.ext_iff]
    ring
  · intro k h
    fin_cases k <;> simp [Complex.ext_iff] at h <;> linarith

lemma hex : ∃ e : Fin 6 → ℂ, Function.Injective e ∧ (∀ j, ‖e j‖ = 1) ∧ ∑ j, e j = 0 ∧
    ∀ k, e k ≠ -e 0 := by
  obtain ⟨s, hs, h1, h2⟩ := sq3
  refine ⟨![⟨1, 0⟩, ⟨-1/2, s/2⟩, ⟨-1/2, -s/2⟩, ⟨0, 1⟩, ⟨s/2, -1/2⟩, ⟨-s/2, -1/2⟩], ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         have hr := congrArg Complex.re h
         have hi := congrArg Complex.im h
         simp at hr hi
         try linarith)
  · intro j
    fin_cases j <;> exact nrm (by nlinarith)
  · simp [Fin.sum_univ_succ, Complex.ext_iff]
    constructor <;> ring
  · intro k h
    have hr := congrArg Complex.re h
    fin_cases k <;> simp at hr <;> linarith

open OMA.S_mo_378285 in
lemma small (n : ℕ) (e : Fin n → ℂ) (θ : Fin n → ℕ) (ha : IsAdmissible e θ)
    (hb : IsBalanced e θ) (hp : Even (∑ j, θ j)) (h4 : ∑ j, θ j ≤ 4) :
    IsLocallyImmersed e θ := by
  obtain ⟨hi, hn, hpos⟩ := ha
  have hn4 : n ≤ 4 := by
    have : ∑ j : Fin n, 1 ≤ ∑ j, θ j := Finset.sum_le_sum fun j _ => hpos j
    simp at this
    omega
  unfold IsBalanced at hb
  interval_cases n
  · exact fun j => j.elim0
  · exfalso
    have h0 := hpos 0
    have h1 := hn 0
    simp at hb
    rcases hb with h | h
    · omega
    · simp [h] at h1
  · have p0 := hpos 0
    have p1 := hpos 1
    have n0 := hn 0
    have n1 := hn 1
    simp only [Fin.sum_univ_two] at hb hp h4
    have hq : θ 0 = θ 1 := by
      have h := congrArg norm (eq_neg_of_add_eq_zero_left hb)
      simpa [n0, n1] using h
    have hz : (θ 1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
    have h : e 0 + e 1 = 0 := by
      rw [hq, ← mul_add] at hb
      exact (mul_eq_zero.1 hb).resolve_left hz
    intro j
    fin_cases j
    · exact ⟨1, eq_neg_of_add_eq_zero_right h, hq.symm⟩
    · exact ⟨0, eq_neg_of_add_eq_zero_left h, hq⟩
  · exfalso
    have p0 := hpos 0
    have p1 := hpos 1
    have p2 := hpos 2
    have key : ∀ i j k : Fin 3, j ≠ k → 2 * e i + e j + e k = 0 → False := by
      intro i j k hjk h
      rcases four (hn i) (hn i) (hn j) (hn k) (by linear_combination h) with h' | h' | h'
      · exact ne_neg (hn i) h'
      · apply hjk; apply hi
        linear_combination 2 * h' - h
      · apply hjk; apply hi
        linear_combination h - 2 * h'
    simp only [Fin.sum_univ_three] at hb hp h4
    have : (θ 0 = 2 ∧ θ 1 = 1 ∧ θ 2 = 1) ∨ (θ 0 = 1 ∧ θ 1 = 2 ∧ θ 2 = 1) ∨
        (θ 0 = 1 ∧ θ 1 = 1 ∧ θ 2 = 2) := by
      obtain ⟨r, hr⟩ := hp
      omega
    rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] at hb <;> push_cast at hb
    · exact key 0 1 2 (by decide) (by linear_combination hb)
    · exact key 1 0 2 (by decide) (by linear_combination hb)
    · exact key 2 0 1 (by decide) (by linear_combination hb)
  · have p0 := hpos 0
    have p1 := hpos 1
    have p2 := hpos 2
    have p3 := hpos 3
    simp only [Fin.sum_univ_four] at hb hp h4
    have t0 : θ 0 = 1 := by omega
    have t1 : θ 1 = 1 := by omega
    have t2 : θ 2 = 1 := by omega
    have t3 : θ 3 = 1 := by omega
    have ht : ∀ j, θ j = 1 := by
      intro j; fin_cases j <;> assumption
    simp only [ht, Nat.cast_one, one_mul] at hb
    have key : ∀ i j k l : Fin 4, e i + e j + e k + e l = 0 → ∃ m, e m = -e i ∧ θ m = θ i := by
      intro i j k l h
      rcases four (hn i) (hn j) (hn k) (hn l) h with h | h | h
      · exact ⟨j, h, by simp [ht]⟩
      · exact ⟨k, h, by simp [ht]⟩
      · exact ⟨l, h, by simp [ht]⟩
    intro j
    fin_cases j
    · exact key 0 1 2 3 hb
    · exact key 1 0 2 3 (by linear_combination hb)
    · exact key 2 0 1 3 (by linear_combination hb)
    · exact key 3 0 1 2 (by linear_combination hb)

end OMA_Helpers

open OMA.S_mo_378285 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_378285.main := by
  have h1 : ∀ (n : ℕ) (θ : Fin n → ℕ), PhaseCompatible θ ↔ Even (∑ j, θ j) := by
    intro n θ
    exact (Finset.even_sum_iff_even_card_odd θ).symm
  obtain ⟨e, he, hn, hs, hk⟩ := tri
  obtain ⟨f, fe, fn, fs, fk⟩ := hex
  refine ⟨h1, fun n e θ ha hb hp h4 => small n e θ ha hb ((h1 n θ).1 hp) h4, ?_, ?_, ?_⟩
  · refine ⟨e, ⟨he, hn, fun _ => by norm_num⟩, by simpa [IsBalanced] using hs, ?_, ?_⟩
    · rw [h1]; decide
    · intro h
      obtain ⟨k, h, -⟩ := h 0
      exact hk k h
  · refine ⟨e, ⟨he, hn, fun _ => by norm_num⟩, ?_, ?_, by simp, ?_⟩
    · unfold IsBalanced
      rw [← Finset.mul_sum, hs, mul_zero]
    · rw [h1]; decide
    · intro h
      obtain ⟨k, h, -⟩ := h 0
      exact hk k h
  · refine ⟨f, ⟨fe, fn, fun _ => by norm_num⟩, by simpa [IsBalanced] using fs, ?_, ?_⟩
    · rw [h1]; decide
    · intro h
      obtain ⟨k, h, -⟩ := h 0
      exact fk k h
