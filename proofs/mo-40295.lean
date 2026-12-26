import OMAStatements.S_mo_40295
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_40295

lemma bound {p : ℕ} {a b c : ℤ} (h : IsReduced4p p a b c) :
    3 * (a * c) ≤ 4 * (p : ℤ) ∧ 3 * a ^ 2 ≤ 4 * (p : ℤ) := by
  obtain ⟨ha, hc, hd, -, hb, hac, -⟩ := h
  have h1 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2
  have h2 : a ^ 2 ≤ a * c := by nlinarith
  constructor <;> nlinarith

lemma mem {p : ℕ} {a b c : ℤ} (h : IsReduced4p p a b c) : (a, b, c) ∈ reducedSet p := by
  have hB := bound h
  have h' := h
  obtain ⟨ha, hc, hd, -, hb, hac, -⟩ := h'
  have hb' := abs_le.mp hb
  have hap : a ≤ p := by
    by_contra hh
    push Not at hh
    have : (0:ℤ) ≤ p := Int.natCast_nonneg p
    rcases Nat.lt_or_ge p 1 with h0 | h0
    · have : (p:ℤ) = 0 := by exact_mod_cast (by omega : p = 0)
      nlinarith
    · have : (1:ℤ) ≤ p := by exact_mod_cast h0
      nlinarith
  have hcp : c ≤ 2 * p := by nlinarith
  unfold reducedSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hap⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, hcp⟩⟩⟩, h⟩
  · show -(p:ℤ) ≤ b
    omega
  · show b ≤ p
    omega
  · show 1 ≤ c
    omega

lemma red_of_mem {p : ℕ} {t : ℤ × ℤ × ℤ} (h : t ∈ reducedSet p) :
    IsReduced4p p t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp h).2

lemma factor {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : 0 < x) (hxy : x ≤ y) (h : x * y = p) :
    x = 1 ∧ y = p := by
  lift x to ℕ using hx.le
  lift y to ℕ using by omega
  have h' : x * y = p := by exact_mod_cast h
  have h2 := hp.two_le
  rcases (Nat.dvd_prime hp).mp ⟨y, h'.symm⟩ with h1 | h1
  · subst h1
    simp at h'
    simp [h']
  · subst h1
    have : y = 1 := by
      have := hp.pos
      nlinarith
    omega

lemma amb {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {a b c : ℤ} (h : IsReduced4p p a b c) :
    (b = 0 ∨ |b| = a ∨ a = c ↔
      (a, b, c) = (1, 0, (p : ℤ)) ∨ (a, b, c) = (2, 2, ((p : ℤ) + 1) / 2)) := by
  obtain ⟨ha, hc, hd, -, hb, hac, hs⟩ := h
  have h2 := hp.two_le
  have hbe : Even b := by
    have : Even (b ^ 2) := ⟨2 * a * c - 2 * p, by linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨k, hk⟩ := hbe
  have hb' := abs_le.mp hb
  constructor
  · intro H
    by_cases h0 : b = 0
    · left
      subst h0
      obtain ⟨h1, h3⟩ := factor hp ha hac (by linarith)
      rw [h1, h3]
    right
    have hb0 : 0 ≤ b := hs (by tauto)
    rw [abs_of_nonneg hb0] at H
    rcases H with H | H | H
    · exact absurd H h0
    · obtain ⟨h1, h3⟩ := factor hp (x := k) (y := 2 * c - k) (by omega) (by omega)
        (by subst H; subst hk; linarith)
      simp only [Prod.mk.injEq]
      omega
    · exfalso
      have hka : k < a := by omega
      obtain ⟨h1, h3⟩ := factor hp (x := a - k) (y := a + k) (by omega) (by omega)
        (by subst H; subst hk; linarith)
      omega
  · rintro (H | H) <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl, rfl⟩ := H <;> simp

lemma opp {p : ℕ} {a b c : ℤ} (h : IsReduced4p p a b c) (hn : ¬(b = 0 ∨ |b| = a ∨ a = c)) :
    IsReduced4p p a (-b) c ∧ (a, -b, c) ≠ (a, b, c) := by
  obtain ⟨ha, hc, hd, hg, hb, hac, hs⟩ := h
  refine ⟨⟨ha, hc, by linarith [neg_sq b], by rwa [Int.neg_gcd], by rwa [abs_neg], hac, ?_⟩, ?_⟩
  · rw [abs_neg]
    intro h
    exact absurd (Or.inr h) hn
  · simp only [ne_eq, Prod.mk.injEq]
    omega

lemma redA {p : ℕ} (hp : p.Prime) : IsReduced4p p 1 0 p := by
  have := hp.two_le
  refine ⟨by norm_num, by omega, by ring, by simp, by simp, by omega, by simp⟩

lemma redB {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    IsReduced4p p 2 2 (((p : ℤ) + 1) / 2) := by
  have := hp.two_le
  refine ⟨by norm_num, by omega, by omega, ?_, by norm_num, by omega, by simp⟩
  have h1 : Int.gcd 2 (((p : ℤ) + 1) / 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-((p : ℤ) / 4), 1, by omega⟩
  rw [h1]; rfl

lemma even_card {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) : Even (reducedSet p).card := by
  have h2 := hp.two_le
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
  have key : ∀ t ∈ reducedSet p, t ≠ (1, 0, (p : ℤ)) → t ≠ (2, 2, ((p : ℤ) + 1) / 2) →
      ¬(t.2.1 = 0 ∨ |t.2.1| = t.1 ∨ t.1 = t.2.2) := by
    intro t ht h1 h2 h3
    rcases (amb hp h4 (red_of_mem ht)).mp h3 with h | h
    · exact h1 h
    · exact h2 h
  refine Finset.sum_involution (fun t _ => if t = (1, 0, (p : ℤ)) then (2, 2, ((p : ℤ) + 1) / 2)
    else if t = (2, 2, ((p : ℤ) + 1) / 2) then (1, 0, (p : ℤ)) else (t.1, -t.2.1, t.2.2))
    ?_ ?_ ?_ ?_
  · intro t ht
    decide
  · intro t ht _
    split_ifs with h1 h3
    · rw [h1]; simp
    · rw [h3]; simp
    · exact (opp (red_of_mem ht) (key t ht h1 h3)).2
  · intro t ht
    split_ifs with h1 h3
    · exact mem (redB hp h4)
    · exact mem (redA hp)
    · exact mem (opp (red_of_mem ht) (key t ht h1 h3)).1
  · intro t ht
    by_cases h1 : t = (1, 0, (p : ℤ))
    · subst h1; simp
    by_cases h3 : t = (2, 2, ((p : ℤ) + 1) / 2)
    · subst h3; simp
    have hk := key t ht h1 h3
    obtain ⟨a, b, c⟩ := t
    have e1 : (a, -b, c) ≠ (1, 0, (p : ℤ)) := by
      simp only [ne_eq, Prod.mk.injEq] at *
      omega
    have e2 : (a, -b, c) ≠ (2, 2, ((p : ℤ) + 1) / 2) := by
      intro h
      simp only [Prod.mk.injEq] at h
      apply hk
      right; left
      show |b| = a
      rw [← abs_neg, h.2.1, h.1]; rfl
    simp only [if_neg h1, if_neg h3, if_neg e1, if_neg e2, neg_neg]

lemma two_le_card {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) : 2 ≤ (reducedSet p).card :=
  Finset.one_lt_card.mpr ⟨_, mem (redA hp), _, mem (redB hp h4), by simp⟩

lemma root {p : ℕ} (hp : p.Prime) (a b c : ℤ) (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = -(4 * (p : ℤ))) :
    let τ : ℂ := ((-(b : ℝ) : ℂ) + Complex.I * (Real.sqrt (4 * (p : ℝ)) : ℂ)) / (2 * (a : ℂ))
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 ∧ 0 < τ.im := by
  intro τ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : ((Real.sqrt (4 * (p : ℝ)) : ℝ) : ℂ) ^ 2 = 4 * (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hsp : 0 < Real.sqrt (4 * (p : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hdC : (b : ℂ) ^ 2 - 4 * a * c = -(4 * (p : ℂ)) := by exact_mod_cast hd
  constructor
  · simp only [τ, Complex.ofReal_intCast]
    generalize ((Real.sqrt (4 * (p : ℝ)) : ℝ) : ℂ) = s at hs
    field_simp
    linear_combination (s ^ 2) * Complex.I_sq - hs - hdC
  · have : τ = ((-(b : ℝ) / (2 * a) : ℝ) : ℂ) +
        ((Real.sqrt (4 * (p : ℝ)) / (2 * a) : ℝ) : ℂ) * Complex.I := by
      simp only [τ]
      push_cast
      field_simp
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    positivity

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_40295.main := by
  intro p hp h4
  exact ⟨fun a b c h => (OMA_Helpers.bound h).2, fun a b c h => OMA_Helpers.mem h,
    fun a b c h => OMA_Helpers.amb hp h4 h, fun a b c h hn => OMA_Helpers.opp h hn,
    ⟨OMA_Helpers.two_le_card hp h4, OMA_Helpers.even_card hp h4⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, OMA_Helpers.root hp⟩
