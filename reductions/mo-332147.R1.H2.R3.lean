import OMAReductions.R_mo_332147_R1

/-!
# A simultaneous two-sign reduction of Sun's problem

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Problem: https://mathoverflow.net/questions/332147
Step: https://lefttosolve.com/p/mo-332147.R1.H2/
Analytic reference: https://arxiv.org/abs/1709.07609v3, Corollary 1.2.

The signs of -n and 2n specify a single Frobenius element of the field
obtained by adjoining their square roots. When 2n is square, only the
positive second sign is possible. The sharp joint threshold is n = 48.

H1 is finite. H2 is the explicit dyadic prime-counting inequality obtained
from Grenié and Molteni, Corollary 1.2, for a quadratic or biquadratic
extension. The proof below removes its error term quantitatively.
-/

namespace OMA.R_mo_332147_R1_H2_R3

open Real

/-- The bounded simultaneous sign test. -/
def H1 : Prop :=
  ∀ n : ℕ, 48 ≤ n → n < 2^20 →
    ∀ a b : ℤ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
      (b = 1 ∨ ¬ IsSquare (2*n)) →
        ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
          jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b

/-- Dyadic Chebotarev estimate, with degree at most four and absolute
discriminant at most 1024 n². The error is the sum of the endpoint bounds. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^20 ≤ n →
    ∀ a b : ℤ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
      (b = 1 ∨ ¬ IsSquare (2*n)) →
        let S := (Finset.Ioo n (2*n)).filter fun p =>
          p.Prime ∧ jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b
        let E := fun x : ℝ => √x *
          ((1/(2*π) + 3/log x) * log (1024*(n : ℝ)^2) +
            4*(log x/(8*π) + 1/(4*π) + 6/log x))
        (n : ℝ) / log (2*n) ≤ 4*(S.card : ℝ) + (E n + E (2*n))

lemma log_bounds {x : ℝ} (hx : 2^20 ≤ x) :
    13 ≤ log x ∧ log (2*x) ≤ (21/20) * log x ∧
      log (1024*x^2) ≤ (5/2) * log x := by
  have xp : 0 < x := by linarith
  have h := log_le_log (by norm_num : (0 : ℝ) < 2^20) hx
  rw [log_pow] at h
  rw [log_mul (by norm_num) xp.ne', log_mul (by norm_num) (by positivity),
    show (1024 : ℝ) = 2^10 by norm_num, log_pow, log_pow]
  norm_num at h ⊢
  exact ⟨by linarith [log_two_gt_d9], by linarith, by linarith⟩

lemma log_sq_bound {x : ℝ} (hx : 2^20 ≤ x) :
    (log x)^2 ≤ (49/256) * √x := by
  have xp : 0 < x := by linarith
  have hl := (log_bounds hx).1
  have hr : 1024 ≤ √x := (le_sqrt (by norm_num) xp.le).2 (by linarith)
  have hrr : 32 ≤ √√x := (le_sqrt (by norm_num) (sqrt_nonneg _)).2 (by linarith)
  have ha := log_div_self_antitoneOn
    (show exp 1 ≤ (32 : ℝ) by linarith [exp_one_lt_three])
    (show exp 1 ≤ √√x by linarith [exp_one_lt_three]) hrr
  change log (√√x) / √√x ≤ log 32 / 32 at ha
  rw [log_sqrt (sqrt_nonneg _), log_sqrt xp.le,
    show (32 : ℝ) = 2^5 by norm_num, log_pow] at ha
  norm_num at ha
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp ha
  have bound : log x ≤ (7/16) * √√x := by
    nlinarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (sqrt_nonneg (√x))]
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ log x) bound 2
  rw [mul_pow, sq_sqrt (sqrt_nonneg _)] at sq
  linarith

lemma endpoint_bound {n x : ℝ} (hn : 2^20 ≤ n)
    (hlo : n ≤ x) (hhi : x ≤ 2*n) :
    √x * ((1/(2*π) + 3/log x) * log (1024*n^2) +
        4*(log x/(8*π) + 1/(4*π) + 6/log x)) ≤
      √x * ((7/5) * log n) := by
  obtain ⟨hl,hu,hd⟩ := log_bounds hn
  have np : 0 < n := by linarith
  have xp := np.trans_le hlo
  have xl : 13 ≤ log x := hl.trans (log_le_log np hlo)
  have xu := (log_le_log xp hhi).trans hu
  have pi3 := Real.pi_gt_three
  have e₁ : 1/(2*π) ≤ (1/6 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e₂ : 3/log x ≤ (3/13 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) xl
  have e₃ : log x/(8*π) ≤ ((21/20)*log n)/24 := by
    exact div_le_div₀ (by linarith) xu (by norm_num) (by linarith)
  have e₄ : 1/(4*π) ≤ (1/12 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e₅ : 6/log x ≤ (6/13 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) xl
  have first := mul_le_mul (add_le_add e₁ e₂) hd
    (log_nonneg (show 1 ≤ 1024*n^2 by nlinarith)) (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg x)
  linarith

theorem quantitative (h : H2) (n : ℕ) (hn : 2^20 ≤ n)
    (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hadm : b = 1 ∨ ¬ IsSquare (2*n)) :
    let S := (Finset.Ioo n (2*n)).filter fun p =>
      p.Prime ∧ jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b
    (n : ℝ) / (16*log n) ≤ (S.card : ℝ) := by
  intro S
  have hx : (2 : ℝ)^20 ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  obtain ⟨hl, hu, -⟩ := log_bounds hx
  have hlp : 0 < log n := by linarith
  have h2p := hlp.trans_le (log_le_log np (show (n : ℝ) ≤ 2*n by linarith))
  have hs : √(2*(n : ℝ)) ≤ (3/2)*√n := by
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      ((sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (sqrt_nonneg _)
  have E₁ := endpoint_bound hx le_rfl (by linarith)
  have E₂ := endpoint_bound hx (show (n : ℝ) ≤ 2*n by linarith) le_rfl
  have hE := mul_le_mul_of_nonneg_right hs (show 0 ≤ (7/5)*log n by positivity)
  have est := h n hn a b ha hb hadm
  dsimp only at est
  have gross : (n : ℝ) / log (2*n) ≤ 4*(S.card : ℝ) + (7/2)*√n*log n := by
    linarith
  have mainpart : (20/21) * (n : ℝ) ≤ n / log (2*n) * log n := by
    rw [div_mul_eq_mul_div (a := (n : ℝ)), le_div_iff₀ h2p]
    nlinarith [mul_le_mul_of_nonneg_left hu np.le]
  have err := mul_le_mul_of_nonneg_left (log_sq_bound hx) (sqrt_nonneg (n : ℝ))
  have sq := sq_sqrt np.le
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right gross hlp.le]

theorem every_pair (small : H1) (large : H2) (n : ℕ) (hn : 48 ≤ n)
    (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hadm : b = 1 ∨ ¬ IsSquare (2*n)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b := by
  rcases lt_or_ge n (2^20) with h | h
  · exact small n hn h a b ha hb hadm
  let S := (Finset.Ioo n (2*n)).filter fun p =>
    p.Prime ∧ jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b
  have lb : (n : ℝ) / (16*log n) ≤ (S.card : ℝ) := quantitative large n h a b ha hb hadm
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog := log_pos hp
  have spos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) lb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast spos)
  obtain ⟨hm,hprime,hneg,hpos⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hm
  exact ⟨p,hprime,lo,hi,hneg,hpos⟩

private theorem small_neg (n : ℕ) (hn : 6 < n) (hu : n < 48) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (-(n : ℤ)) p = -1 := by
  interval_cases n
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨47, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨47, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨61, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨61, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨59, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨67, by decide, by decide, by decide, by norm_num⟩

private theorem small_pos (n : ℕ) (hn : 5 < n) (hu : n < 48) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1 := by
  interval_cases n
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨59, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨59, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨59, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨67, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨59, by decide, by decide, by decide, by norm_num⟩

/-- The simultaneous threshold 48 is best possible. -/
theorem sharp_47 : ¬ ∃ p : ℕ, p.Prime ∧ 47 < p ∧ p < 2*47 ∧
      jacobiSym (-47) p = -1 ∧ jacobiSym (2*47) p = 1 := by
  rintro ⟨p,hp,lo,hi,neg,pos⟩
  interval_cases p <;> first | (solve | norm_num at hp) | (solve | norm_num at neg) | norm_num at pos

theorem both_assertions : H1 → H2 →
    (∀ n : ℕ, 6 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      jacobiSym (-(n : ℤ)) p = -1) ∧
    (∀ n : ℕ, 5 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      jacobiSym (2*(n : ℤ)) p = 1) := by
  intro small large
  have joint (n : ℕ) (hn : 48 ≤ n) := every_pair small large n hn (-1) 1
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  constructor
  · intro n hn
    rcases lt_or_ge n 48 with hu | hu
    · exact small_neg n hn hu
    obtain ⟨p,hp,lo,hi,neg,-⟩ := joint n hu
    exact ⟨p,hp,lo,hi,neg⟩
  · intro n hn
    rcases lt_or_ge n 48 with hu | hu
    · exact small_pos n hn hu
    obtain ⟨p,hp,lo,hi,-,pos⟩ := joint n hu
    exact ⟨p,hp,lo,hi,pos⟩

theorem main : H1 → H2 → OMA.R_mo_332147_R1.H2 := by
  intro small large
  obtain ⟨neg, pos⟩ := both_assertions small large
  exact ⟨neg, fun n hn _ => pos n hn⟩

end OMA.R_mo_332147_R1_H2_R3
