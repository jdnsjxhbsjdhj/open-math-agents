import OMAReductions.R_oeis_a177800_R1_H1_R1_H1_R1
import Mathlib
-- Step oeis-a177800.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a177800.R1.H1.R1.H1.R1
-- Credit: @GTXFerrari
-- Source: https://arxiv.org/abs/1611.09985 (Konieczny, Section 2, carry recursion)

/-!
# Type II estimate for binary digit signs

A division into logarithmic bands reduces the hyperbola to rectangles.
Cauchy-Schwarz and short shifts lead to complete odd row energies.
On a power-of-two modulus use three independent high-digit translations.
Their common direction on the first product gives a cyclic cube average.
Two five-bit transitions cancel, providing the power saving.
-/

namespace Hyperbola
open Finset
open scoped ComplexConjugate

/-- Rows in a common logarithmic interval have close right endpoints.
The additive one accounts for taking integer parts. -/
lemma floor_width {m M : ℕ} (X : ℕ) (hm : 0 < m) (hle : m ≤ M)
    {K : ℝ} (hK : 0 < K) (he : ⌊K * Real.log m⌋₊ = ⌊K * Real.log M⌋₊) :
    ((X / m - X / M : ℕ) : ℝ) ≤ (X : ℝ) / K * (m : ℝ)⁻¹ + 1 := by
  have hM : 0 < M := hm.trans_le hle
  have mp : (0 : ℝ) < m := by positivity
  have Mp : (0 : ℝ) < M := by positivity
  have ml : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have e : Real.log M - Real.log m ≤ 1 / K := by
    have w := Nat.lt_floor_add_one (K * Real.log M)
    rw [← he] at w
    have h := Nat.floor_le (mul_nonneg hK.le (Real.log_nonneg ml))
    rw [le_div_iff₀ hK]
    linarith
  have a : 1 - (m : ℝ) / M ≤ 1 / K := by
    have h := Real.log_le_sub_one_of_pos (div_pos mp Mp)
    rw [Real.log_div mp.ne' Mp.ne'] at h
    linarith
  have b : (X : ℝ) / m - (X : ℝ) / M ≤ (X : ℝ) / K * (m : ℝ)⁻¹ := by
    calc
      _ = (X : ℝ) / m * (1 - (m : ℝ) / M) := by field_simp
      _ ≤ (X : ℝ) / m * (1 / K) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have c : (X : ℝ) / M < ((X / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ Mp]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self (X / M))
  rw [Nat.cast_sub (Nat.div_le_div_left hle hm)]
  linarith [show ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m from Nat.cast_div_le]

lemma tail_bound {N R : ℕ} (hr : N ≤ R) (F : ℕ → ℂ) (L : ℝ)
    (hf : ∀ n, ‖F n‖ ≤ L) :
    ‖(∑ n ∈ Icc 1 R, F n) - ∑ n ∈ Icc 1 N, F n‖ ≤ ((R - N : ℕ) : ℝ) * L := by
  have e : Icc 1 N ∪ Ioc N R = Icc 1 R := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have d : Disjoint (Icc 1 N) (Ioc N R) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [← e, sum_union d, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hf n).trans_eq
    (by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]))

/-- Sum disjoint bands, paying a bound B for each nonempty band and
a variable error for each individual summand. -/
lemma sum_bands (S T : Finset ℕ) (key : ℕ → ℕ) (g : ℕ → ℂ) (e : ℕ → ℝ)
    (B : ℝ) (hb : 0 ≤ B) (hk : ∀ m ∈ S, key m ∈ T)
    (h : ∀ j ∈ T,
      let s := S.filter (fun m => key m = j)
      s.Nonempty → ‖∑ m ∈ s, g m‖ ≤ B + ∑ m ∈ s, e m) :
    ‖∑ m ∈ S, g m‖ ≤ (T.card : ℝ) * B + ∑ m ∈ S, e m := by
  rw [← sum_fiberwise_of_maps_to hk g, ← sum_fiberwise_of_maps_to hk e,
    ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply norm_sum_le_of_le
  intro j hj
  rcases (S.filter fun m => key m = j).eq_empty_or_nonempty with hs | hs
  · simp [hs, hb]
  · exact h j hj hs

lemma error_sum (X U : ℕ) {K L : ℝ} (hK : 0 < K) (hl : 0 ≤ L) :
    (∑ m ∈ Ioc U (X / (U+1)), ((X : ℝ) / K * (m : ℝ)⁻¹ + 1) * L) ≤
      ((X : ℝ) / K * (1 + Real.log X) + (X : ℝ) / (U + 1)) * L := by
  have h := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  apply mul_le_mul_of_nonneg_right _ hl
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · refine le_trans ?_ h
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [mem_Ioc] at hm
      exact mem_Icc.mpr ⟨by omega, hm.2.trans (Nat.div_le_self _ _)⟩
    · intros; positivity
  · refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
    simpa using (Nat.cast_div_le (m := X) (n := U+1) (α := ℝ))

/-- Replace the moving upper endpoint by a constant on each fiber of
m ↦ floor(K log m). Taking the largest m gives an inscribed rectangle. -/
theorem to_rectangles : ∀ (X U : ℕ) (K B L : ℝ), 1 ≤ X → 0 < K → 0 ≤ B → 0 ≤ L →
  ∀ F : ℕ → ℕ → ℂ, (∀ m n, ‖F m n‖ ≤ L) →
  (∀ M N : ℕ, U < M → U < N → M * N ≤ X →
    ∀ S : Finset ℕ, S ⊆ Icc 1 M → ‖∑ m ∈ S, ∑ n ∈ Icc 1 N, F m n‖ ≤ B) →
  ‖∑ m ∈ Ioc U (X / (U+1)), ∑ n ∈ Icc 1 (X/m), F m n‖ ≤
    (K * Real.log X + 1) * B +
    ((X : ℝ) / K * (1 + Real.log X) + (X : ℝ) / (U + 1)) * L := by
  intro X U K B L hx hk hb hl F hf hbox
  let T := range (⌊K * Real.log X⌋₊ + 1)
  let S := Ioc U (X / (U+1))
  let key := fun m : ℕ => ⌊K * Real.log m⌋₊
  let g := fun m : ℕ => ∑ n ∈ Icc 1 (X/m), F m n
  let e := fun m : ℕ => ((X : ℝ) / K * (m : ℝ)⁻¹ + 1) * L
  have ht : (T.card : ℝ) ≤ K * Real.log X + 1 := by
    dsimp only [T]
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hk.le
      (Real.log_nonneg (by exact_mod_cast hx)))) _
  have hkey (m : ℕ) (hm : m ∈ S) : key m ∈ T := by
    obtain ⟨hu,hr⟩ := mem_Ioc.mp hm
    have hp : 0 < m := by omega
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hr.trans (Nat.div_le_self _ _))) hk.le)
  refine le_trans (sum_bands S T key g e B hb hkey ?_)
    (add_le_add (mul_le_mul_of_nonneg_right ht hb) (error_sum X U hk hl))
  intro j _ s hs
  let M := s.max' hs
  have hM : M ∈ s := s.max'_mem hs
  obtain ⟨hm, hj⟩ := mem_filter.mp hM
  obtain ⟨hu,hmx⟩ := mem_Ioc.mp hm
  have hp : 0 < M := by omega
  have hmn := (Nat.le_div_iff_mul_le (Nat.succ_pos U)).mp hmx
  have hn : U < X/M := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have sub : s ⊆ Icc 1 M := by
    intro m h
    have := (mem_Ioc.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨by omega, le_max' s m h⟩
  have b := hbox M (X/M) hu hn (Nat.mul_div_le X M) s sub
  let p := fun m => ∑ n ∈ Icc 1 (X/M), F m n
  change ‖∑ m ∈ s, g m‖ ≤ B + ∑ m ∈ s, e m
  rw [← sub_add_cancel (∑ m ∈ s, g m) (∑ m ∈ s, p m), add_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add b ?_)
  apply norm_sum_le_of_le
  intro m h
  obtain ⟨hpos,hle⟩ := mem_Icc.mp (sub h)
  have he : key m = key M := (mem_filter.mp h).2.trans hj.symm
  exact (tail_bound (Nat.div_le_div_left hle hpos) (F m) L (hf m)).trans
    (mul_le_mul_of_nonneg_right (floor_width X hpos hle hk he) hl)

open Finset in
def TypeII : Prop := ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ, 0 < B ∧
  ∀ (X : ℕ) (z : ℂ), 2 ≤ X → ‖z‖ = 1 →
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ Real.log n) →
  (∀ k : ℕ, k ≤ ⌊(X : ℝ)^(1/32 : ℝ)⌋₊ → a k = 0 ∧ b k = 0) →
  ‖∑ m ∈ Icc 1 X, (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) *
      ((-1 : ℂ) ^ (Nat.digits 2 (m*n)).sum * z^(m*n))‖ ≤ B * (X : ℝ)^(1-η)

def H1 : Prop := ∀ (X U : ℕ) (K B L : ℝ), 1 ≤ X → 0 < K → 0 ≤ B → 0 ≤ L →
  ∀ F : ℕ → ℕ → ℂ, (∀ m n, ‖F m n‖ ≤ L) →
  (∀ M N : ℕ, U < M → U < N → M * N ≤ X →
    ∀ S : Finset ℕ, S ⊆ Icc 1 M → ‖∑ m ∈ S, ∑ n ∈ Icc 1 N, F m n‖ ≤ B) →
  ‖∑ m ∈ Ioc U (X / (U+1)), ∑ n ∈ Icc 1 (X/m), F m n‖ ≤
    (K * Real.log X + 1) * B +
    ((X : ℝ) / K * (1 + Real.log X) + (X : ℝ) / (U + 1)) * L

/-- Average cancellation of four binary digit signs on complete rectangles.
There are no arbitrary coefficients, phases, moving boundaries or complex norms. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ X : ℕ, 2 ≤ X →
    let U := ⌊(X : ℝ)^(1/32 : ℝ)⌋₊
    let t := fun j : ℕ => (-1 : ℝ) ^ (Nat.digits 2 j).sum
    ∀ M N : ℕ, U < M → M ≤ N → M*N ≤ X →
      (∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ∑ h ∈ Icc 0 N,
        |∑ n ∈ Icc 1 (N-h), (t (m*(n+h)) * t (r*(n+h))) * (t (m*n) * t (r*n))|) ≤
        C * (X : ℝ)^(2-δ)

lemma weighted_cs (T : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ T, 0 < w n)
    (b f : ℕ → ℂ) :
    ‖∑ n ∈ T, b n * f n‖^2 ≤
      (∑ n ∈ T, ‖b n‖^2 / w n) * ∑ n ∈ T, w n * ‖f n‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun n hn => div_nonneg (sq_nonneg _) (hw n hn).le
  · exact fun n hn => mul_nonneg (hw n hn).le (sq_nonneg _)
  intro n hn
  rw [norm_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (hw n hn).ne']

lemma expand (S T : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :
    ((∑ n ∈ T, w n * ‖∑ m ∈ S, a m * K m n‖^2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ r ∈ S, (a m * conj (a r)) *
        ∑ n ∈ T, (w n : ℂ) * (K m n * conj (K r n)) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
    map_sum,map_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L4259-L4276 (via LTS Wiki)
-- Adapt the comparison to general kernels, positive weights and complex coefficients.
theorem weighted_bilinear (S T : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ T, 0 < w n)
    (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) :
    ‖∑ m ∈ S, a m * ∑ n ∈ T, b n * K m n‖^2 ≤
      (∑ n ∈ T, ‖b n‖^2 / w n) *
      ∑ m ∈ S, ∑ r ∈ S, ‖∑ n ∈ T, (w n : ℂ) * (K m n * conj (K r n))‖ := by
  have e : (∑ m ∈ S, a m * ∑ n ∈ T, b n * K m n) =
      ∑ n ∈ T, b n * ∑ m ∈ S, a m * K m n := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => mul_left_comm _ _ _
  rw [e]
  refine (weighted_cs T w hw b (fun n => ∑ m ∈ S, a m * K m n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun n hn =>
    div_nonneg (sq_nonneg _) (hw n hn).le)
  have hp : 0 ≤ ∑ n ∈ T, w n * ‖∑ m ∈ S, a m * K m n‖^2 :=
    sum_nonneg fun n hn => mul_nonneg (hw n hn).le (sq_nonneg _)
  have he : ‖((∑ n ∈ T, w n * ‖∑ m ∈ S, a m * K m n‖^2 : ℝ) : ℂ)‖ =
      ∑ n ∈ T, w n * ‖∑ m ∈ S, a m * K m n‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  rw [← he,expand]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => (norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun r hr => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (ha m hm) (norm_nonneg _) (ha r hr))

/-- Cauchy over both row indices. -/
lemma sq_double (M : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, g m r)^2 ≤
      (M : ℝ)^2 * ∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, (g m r)^2 := by
  let S := (Icc 1 M) ×ˢ Icc 1 M
  have h : (∑ p ∈ S, g p.1 p.2)^2 ≤ (∑ _p ∈ S, (1 : ℝ)) * ∑ p ∈ S, (g p.1 p.2)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  simpa [S, sum_product, Nat.card_Icc, sq] using h

/-- The fourth power is controlled by the sum of squared row correlations.
Neither family of bounded coefficients occurs in that sum. -/
lemma fourth (M N : ℕ) (a b : ℕ → ℂ) (K : ℕ → ℕ → ℂ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m * (b n * K m n)‖ ^ 4 ≤
      ((M : ℝ) * N)^2 *
        ∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, K m n * conj (K r n)‖ ^ 2 := by
  have h := weighted_bilinear (Icc 1 M) (Icc 1 N) (fun _ => 1) (fun _ _ => zero_lt_one)
    a b K (fun m _ => ha m)
  simp only [div_one, Complex.ofReal_one, one_mul] at h
  conv_lhs at h => simp only [Finset.mul_sum]
  have eb : (∑ n ∈ Icc 1 N, ‖b n‖^2) ≤ (N : ℝ) := by
    refine (sum_le_sum (s := Icc 1 N) fun n _ =>
      pow_le_one₀ (norm_nonneg (b n)) (hb n) (n := 2)).trans_eq ?_
    simp
  have d := h.trans (mul_le_mul_of_nonneg_right eb
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) d 2).trans ?_
  rw [mul_pow, mul_pow, mul_comm ((M : ℝ)^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sq_double M fun m r => ‖∑ n ∈ Icc 1 N, K m n * conj (K r n)‖) (sq_nonneg _)

/-- The two triangles of a Hermitian square have the same real part.
Including the nonnegative diagonal twice gives a convenient upper bound. -/
lemma triangular (S : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ n ∈ S, f n‖ ^ 2 ≤
      2 * (∑ n ∈ S, ∑ k ∈ S with n ≤ k, f k * conj (f n)).re := by
  let G := fun n k => if n ≤ k then (f k * conj (f n)).re else 0
  have h (n k : ℕ) : (f k * conj (f n)).re ≤ G n k + G k n := by
    rcases lt_trichotomy n k with a | rfl | a
    · simp [G, a.le, a.not_ge]
    · simp only [G, le_refl, if_true, Complex.mul_conj, Complex.ofReal_re]
      exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · simp only [G, a.le, a.not_ge, if_false, if_true, zero_add]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      exact le_of_eq (by ring)
  have e : ‖∑ n ∈ S, f n‖ ^ 2 = ∑ n ∈ S, ∑ k ∈ S, (f k * conj (f n)).re := by
    have hc : ((‖∑ n ∈ S, f n‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ k ∈ S, f k * conj (f n) := by
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hc
  rw [e]
  refine (sum_le_sum fun n _ => sum_le_sum fun k _ => h n k).trans_eq ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun n k => G k n), two_mul]
  simp only [G, sum_filter, Complex.re_sum, apply_ite Complex.re, Complex.zero_re]

/-- Parameterize the upper triangular half of a square by nonnegative shifts. -/
lemma shift_triangle (N : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N with n ≤ k, F n k) =
    ∑ h ∈ Icc 0 N, ∑ n ∈ Icc 1 (N-h), F n (n+h) := by
  have e (h : ℕ) : Icc 1 (N-h) = (Icc 1 N).filter (fun n => n+h ≤ N) := by
    ext n
    simp only [mem_Icc, mem_filter]
    omega
  simp_rw [e, sum_filter]
  rw [sum_comm (s := Icc 0 N)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter, ← sum_filter]
  have hp := (mem_Icc.mp hn).1
  refine sum_bij (fun k _ => k-n) ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_Icc]; intros; omega
  · simp only [mem_filter, mem_Icc]; intros; omega
  · intro h hh
    simp only [mem_filter, mem_Icc] at hh
    exact ⟨n+h, by simp only [mem_filter, mem_Icc]; omega, by omega⟩
  · intro k hk
    rw [Nat.add_sub_of_le (mem_filter.mp hk).2]

/-- A bound for every linear phase from one list of real autocorrelations. -/
lemma remove_phase (N : ℕ) (t : ℕ → ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖∑ n ∈ Icc 1 N, (t n : ℂ) * u^n‖ ^ 2 ≤
      2 * ∑ h ∈ Icc 0 N, |∑ n ∈ Icc 1 (N-h), t (n+h) * t n| := by
  refine (triangular (Icc 1 N) (fun n => (t n : ℂ) * u^n)).trans ?_
  rw [shift_triangle N (fun n k => (t k : ℂ) * u^k * conj ((t n : ℂ) * u^n)),
    Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun h _ => ?_
  have e (n : ℕ) : (t (n+h) : ℂ) * u^(n+h) * conj ((t n : ℂ) * u^n) =
      ((t (n+h) * t n : ℝ) : ℂ) * u^h := by
    have a : u^n * conj (u^n) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hu, one_pow, one_pow,
        Complex.ofReal_one]
    rw [map_mul, Complex.conj_ofReal, pow_add, Complex.ofReal_mul]
    linear_combination (norm := ring) (t (n+h) : ℂ) * t n * u^h * a
  simp_rw [e]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hu, one_pow, mul_one]

/-- The phase difference of two rows has fixed frequency. Taking the
autocorrelation thus leaves an ordinary real four-sign sum. -/
lemma row_difference (N m r : ℕ) (t : ℕ → ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ n ∈ Icc 1 N, ((t (m*n) : ℂ) * z^(m*n)) *
        conj ((t (r*n) : ℂ) * z^(r*n))‖ ^ 2 ≤
      2 * ∑ h ∈ Icc 0 N, |∑ n ∈ Icc 1 (N-h),
        (t (m*(n+h)) * t (r*(n+h))) * (t (m*n) * t (r*n))| := by
  let u := z^m * conj (z^r)
  have hu : ‖u‖ = 1 := by simp [u, norm_pow, hz]
  have e (n : ℕ) : ((t (m*n) : ℂ) * z^(m*n)) * conj ((t (r*n) : ℂ) * z^(r*n)) =
      ((t (m*n) * t (r*n) : ℝ) : ℂ) * u^n := by
    dsimp only [u]
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, pow_mul, pow_mul,
      map_pow, mul_pow]
    ring
  simp_rw [e]
  exact remove_phase N (fun n => t (m*n) * t (r*n)) u hu

lemma box_fourth (M N : ℕ) (t : ℕ → ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
      a m * (b n * ((t (m*n) : ℂ) * z^(m*n)))‖ ^ 4 ≤
      ((M : ℝ) * N)^2 * (2 * ∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ∑ h ∈ Icc 0 N,
      |∑ n ∈ Icc 1 (N-h), (t (m*(n+h)) * t (r*(n+h))) * (t (m*n) * t (r*n))|) := by
  let K := fun m n : ℕ => (t (m*n) : ℂ) * z^(m*n)
  refine (fourth M N a b K ha hb).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun r _ => row_difference N m r t z hz

lemma fourth_root {x C δ y : ℝ} (hx : 1 ≤ x) (hc : 0 < C)
    (hy : y ^ 4 ≤ x^2 * (2 * (C * x^(2-δ)))) :
    y ≤ (2*C+1) * x^(1-δ/4) := by
  have hp : 0 < x := by linarith
  have h : 2*C ≤ (2*C+1)^4 := by
    have he := pow_le_pow_right₀ (show 1 ≤ 2*C+1 by linarith) (show 1 ≤ 4 by decide)
    rw [pow_one] at he
    linarith
  have bound : y^4 ≤ ((2*C+1) * x^(1-δ/4))^4 := by
    refine hy.trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
    calc
      _ = 2*C * x^((1-δ/4) * (4 : ℕ)) := by
        rw [show (1-δ/4) * ((4 : ℕ) : ℝ) = (2 : ℕ) + (2-δ) by norm_num; ring,
          Real.rpow_add hp, Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact le_of_not_gt fun h =>
    bound.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide))

/-- If needed, transpose the rectangle before expanding the correlations.
The hypothesis always uses the smaller dimension for the row indices. -/
lemma rectangle {X U : ℕ} (hx : 1 ≤ (X : ℝ)) {C δ : ℝ} (hc : 0 < C)
    (t : ℕ → ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ M N : ℕ, U < M → M ≤ N → M*N ≤ X →
    (∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ∑ h ∈ Icc 0 N,
      |∑ n ∈ Icc 1 (N-h), (t (m*(n+h)) * t (r*(n+h))) * (t (m*n) * t (r*n))|) ≤
      C * (X : ℝ)^(2-δ))
    (M N : ℕ) (hm : U < M) (hn : U < N) (hmn : M*N ≤ X)
    (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
      a m * (b n * ((t (m*n) : ℂ) * z^(m*n)))‖ ≤
      (2*C+1) * (X : ℝ)^(1-δ/4) := by
  have one (M N : ℕ) (hm : U < M) (hle : M ≤ N) (hmn : M*N ≤ X)
      (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
      ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
      a m * (b n * ((t (m*n) : ℂ) * z^(m*n)))‖ ≤
        (2*C+1) * (X : ℝ)^(1-δ/4) := by
    apply fourth_root hx hc
    refine (box_fourth M N t z hz a b ha hb).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmn) _)
      (mul_le_mul_of_nonneg_left (h M N hm hle hmn) (by norm_num))
      (by positivity) (sq_nonneg _)
  rcases le_total M N with hl | hl
  · exact one M N hm hl hmn a b ha hb
  rw [sum_comm]
  have he (m n : ℕ) : a m * (b n * ((t (m*n) : ℂ) * z^(m*n))) =
      b n * (a m * ((t (n*m) : ℂ) * z^(n*m))) := by rw [mul_comm m n, mul_left_comm]
  simp_rw [he]
  exact one N M hn hl (by rwa [mul_comm]) b a hb ha

/-- A subset of the rows is represented by zeroing coefficients, including
when that subset is empty or nonconsecutive. -/
lemma mask (M N : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 M)
    (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :
    (∑ m ∈ S, ∑ n ∈ Icc 1 N, a m * f m n) =
    ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, (if m ∈ S then a m else 0) * f m n := by
  rw [← sum_subset hs (f := fun m => ∑ n ∈ Icc 1 N,
    (if m ∈ S then a m else 0) * f m n) (by intro m _ h; simp [h])]
  exact sum_congr rfl fun m hm => by simp [hm]

lemma bounded_hyperbola (h₁ : H1) {X U : ℕ} (hx : 1 ≤ X) {C δ K : ℝ}
    (hc : 0 < C) (hk : 0 < K) (t : ℕ → ℝ) (ht : ∀ n, |t n| ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (h : ∀ M N : ℕ, U < M → M ≤ N → M*N ≤ X →
    (∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ∑ h ∈ Icc 0 N,
      |∑ n ∈ Icc 1 (N-h), (t (m*(n+h)) * t (r*(n+h))) * (t (m*n) * t (r*n))|) ≤
      C * (X : ℝ)^(2-δ))
    (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Ioc U (X / (U+1)), ∑ n ∈ Icc 1 (X/m),
        a m * (b n * ((t (m*n) : ℂ) * z^(m*n)))‖ ≤
      (K * Real.log X + 1) * ((2*C+1) * (X : ℝ)^(1-δ/4)) +
        ((X : ℝ) / K * (1 + Real.log X) + (X : ℝ) / (U + 1)) := by
  let F (m n : ℕ) := a m * (b n * ((t (m*n) : ℂ) * z^(m*n)))
  have hf (m n : ℕ) : ‖F m n‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (ha m) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (mul_le_one₀ (hb n) (abs_nonneg _) (ht _))
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  refine (h₁ X U K ((2*C+1) * (X : ℝ)^(1-δ/4)) 1 hx hk (by positivity) zero_le_one
    F hf ?_).trans_eq (by rw [mul_one])
  intro M N hm hn hmn S hs
  dsimp only [F]
  rw [mask M N S hs a (fun m n => b n * ((t (m*n) : ℂ) * z^(m*n)))]
  refine rectangle hx' hc t z hz h M N hm hn hmn _ b ?_ hb
  intro m
  split
  · exact ha m
  · simp

/-- Because each coefficient sequence vanishes up to U, only rows with
U < m ≤ X/(U+1) can contribute. -/
lemma restrict_support (X U : ℕ) (a b : ℕ → ℝ) (F : ℕ → ℂ)
    (hc : ∀ k ≤ U, a k = 0 ∧ b k = 0) :
    (∑ m ∈ Icc 1 X, (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) * F (m*n)) =
    ∑ m ∈ Ioc U (X/(U+1)), (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) * F (m*n) := by
  symm
  apply sum_subset
  · intro m hm
    obtain ⟨hu, hm⟩ := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨by omega, hm.trans (Nat.div_le_self _ _)⟩
  intro m hm h
  by_cases hu : m ≤ U
  · simp [(hc m hu).1]
  have hp : 0 < m := (mem_Icc.mp hm).1
  suffices he : ∑ n ∈ Icc 1 (X/m), (b n : ℂ) * F (m*n) = 0 by rw [he, mul_zero]
  apply sum_eq_zero
  intro n hn
  have hnu : n ≤ U := by
    by_contra! hh
    have d := (Nat.le_div_iff_mul_le hp).mp
      (le_trans (show U+1 ≤ n from hh) (mem_Icc.mp hn).2)
    rw [mul_comm] at d
    exact h (mem_Ioc.mpr ⟨lt_of_not_ge hu, (Nat.le_div_iff_mul_le (Nat.succ_pos U)).mpr d⟩)
  simp [(hc n hnu).2]

/-- Extract a single factor for the logarithmically bounded column weights. -/
lemma normalize (X U : ℕ) (a b : ℕ → ℝ) (F : ℕ → ℂ) {L : ℝ} (hl : 0 < L)
    (hb : ∀ n ≤ X, |b n| ≤ L) :
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) ∧
      ‖∑ m ∈ Ioc U (X/(U+1)), (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) * F (m*n)‖ =
      L * ‖∑ m ∈ Ioc U (X/(U+1)), ∑ n ∈ Icc 1 (X/m),
        (a m : ℂ) * (c n * F (m*n))‖ := by
  let c := fun n => if n ≤ X then (b n : ℂ) / L else 0
  refine ⟨c, ?_, ?_⟩
  · intro n
    dsimp only [c]
    split
    next h =>
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hl.le, div_le_one hl]
      exact hb n h
    · simp
  have ne : (L : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hL : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg hl.le]
  conv_rhs => lhs; rw [← hL]
  rw [← norm_mul]
  congr 1
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n hn => ?_
  have hn' := (mem_Icc.mp hn).2.trans (Nat.div_le_self _ _)
  simp only [c, if_pos hn']
  field_simp

lemma loss {x C δ d u : ℝ} (hx : 1 ≤ x) (hc : 0 < C)
    (hd : 0 < d) (hdδ : d ≤ δ / 8) (hu : x^d ≤ u) :
    (1 + Real.log x) * ((x^d * Real.log x + 1) * ((2*C+1) * x^(1-δ/4)) +
       (x / x^d * (1 + Real.log x) + x / u)) ≤
    ((2*C+3) * (1 + (d/4)⁻¹)^2) * x^(1-d/2) := by
  have hp : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hK := Real.one_le_rpow hx hd.le
  have he : x^d * x^(1-δ/4) ≤ x^(1-d) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hb : (x^d * Real.log x + 1) * ((2*C+1) * x^(1-δ/4)) ≤
      (1 + Real.log x) * (2*C+1) * x^(1-d) := by
    calc
      _ ≤ (x^d * (1 + Real.log x)) * ((2*C+1) * x^(1-δ/4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_add, mul_one]
        linarith
      _ = (1 + Real.log x) * (2*C+1) * (x^d * x^(1-δ/4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have e : x / x^d = x^(1-d) := by rw [Real.rpow_sub hp, Real.rpow_one]
  have ht : x / x^d * (1 + Real.log x) + x / u ≤
      2 * (1 + Real.log x) * x^(1-d) := by
    calc
      _ ≤ x / x^d * (1 + Real.log x) + x / x^d :=
        add_le_add le_rfl (div_le_div_of_nonneg_left hp.le (by positivity) hu)
      _ ≤ _ := by rw [e]; nlinarith [mul_nonneg hl (Real.rpow_nonneg hp.le (1-d))]
  have hlog : 1 + Real.log x ≤ (1 + (d/4)⁻¹) * x^(d/4) := by
    rw [add_mul, one_mul]
    have k := Real.log_le_rpow_div hp.le (show 0 < d/4 by positivity)
    rw [div_eq_mul_inv, mul_comm] at k
    exact add_le_add (Real.one_le_rpow hx (by positivity)) k
  refine (mul_le_mul_of_nonneg_left (add_le_add hb ht)
    (by positivity : 0 ≤ 1 + Real.log x)).trans ?_
  calc
    _ = (2*C+3) * (1 + Real.log x)^2 * x^(1-d) := by ring
    _ ≤ (2*C+3) * ((1 + (d/4)⁻¹) * x^(d/4))^2 * x^(1-d) := by
      gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, ← mul_assoc, mul_assoc _ (x ^ _),
        ← Real.rpow_add hp]
      congr 2
      norm_num
      ring

theorem main : H1 → H2 → TypeII := by
  intro h₁ h₂
  obtain ⟨δ,hδ,C,hC,h⟩ := h₂
  let d := min (δ/8) (1/32 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  refine ⟨d/2, by positivity, (2*C+3) * (1 + (d/4)⁻¹)^2, by positivity, ?_⟩
  intro X z hX hz a b ha hb hc
  let U := ⌊(X : ℝ)^(1/32 : ℝ)⌋₊
  let t := fun j : ℕ => (-1 : ℝ) ^ (Nat.digits 2 j).sum
  have ht (j : ℕ) : |t j| ≤ 1 := by simp [t, abs_pow]
  have hx : 1 ≤ X := by omega
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hl := Real.log_nonneg hx'
  have hlog (n : ℕ) (hn : n ≤ X) : |b n| ≤ 1 + Real.log X := by
    apply (hb n).trans
    by_cases h0 : n = 0
    · subst n; rw [Nat.cast_zero, Real.log_zero]; positivity
    · have h' := Real.log_le_log (by positivity : (0 : ℝ) < n) (by exact_mod_cast hn : (n : ℝ) ≤ X)
      linarith
  let F := fun j : ℕ => (t j : ℂ) * z^j
  have he (j : ℕ) : (-1 : ℂ) ^ (Nat.digits 2 j).sum * z^j = F j := by simp [F, t]
  have hlp : 0 < 1 + Real.log X := by positivity
  obtain ⟨c,hc',equ⟩ := normalize X U a b F hlp hlog
  simp_rw [he]
  rw [restrict_support X U a b F hc, equ]
  have hu : (X : ℝ)^d ≤ (U : ℝ) + 1 :=
    (Real.rpow_le_rpow_of_exponent_le hx' (min_le_right _ _)).trans
      (Nat.lt_floor_add_one _).le
  refine le_trans ?_ (loss hx' hC hd (min_le_left _ _) hu)
  apply mul_le_mul_of_nonneg_left _ hlp.le
  exact bounded_hyperbola h₁ hx hC (by positivity) t ht z hz (h X hX)
    (fun m => (a m : ℂ)) c (fun m => by simpa using ha m) hc'

theorem typeII_of_four_signs : H2 → TypeII :=
  main to_rectangles

end Hyperbola
/-! # Long autocorrelations controlled by short shifts

Place H zero-padded translates of the same real sequence in the columns of A.
Each upper diagonal of A Aᵀ sums to H times the autocorrelation at that lag.
Cauchy along each diagonal bounds the total by the sum of squared entries,
which is the same for Aᵀ A. The latter only sees shifts below H.
-/

namespace ShortShifts
open Finset

def corr (N : ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (N-d), u (n+d) * u n

def col (N : ℕ) (u : ℕ → ℝ) (i x : ℕ) : ℝ :=
  if x-i ∈ Icc 1 N then u (x-i) else 0

lemma cross {N H i j h d : ℕ} (u : ℕ → ℝ) (hi : i ≤ H) (hd : d+j = i+h) :
    ∑ x ∈ Icc 1 (N+H), col N u i x * col N u j (x+h) = corr N u d := by
  let S := Icc 1 (N+H)
  let T := S.filter fun x => x-i ∈ Icc 1 (N-d)
  have ht : T ⊆ S := filter_subset _ _
  change ∑ x ∈ S, _ = _
  rw [← sum_subset ht]
  · refine sum_bij (fun x _ => x-i) ?_ ?_ ?_ ?_
    · exact fun x hx => (mem_filter.mp hx).2
    · simp only [T, S, mem_filter, mem_Icc]
      intros
      omega
    · intro n hn
      refine ⟨n+i, ?_, by omega⟩
      simp only [T, S, mem_filter, mem_Icc] at hn ⊢
      omega
    · intro x hx
      have hn := (mem_filter.mp hx).2
      have e : x+h-j = x-i+d := by simp only [mem_Icc] at hn; omega
      have a : x-i ∈ Icc 1 N := by simp only [mem_Icc] at hn ⊢; omega
      have b : x+h-j ∈ Icc 1 N := by simp only [mem_Icc] at hn ⊢; omega
      rw [col, col, if_pos a, if_pos b, e, mul_comm]
  · intro x hx hnot
    by_cases h1 : x-i ∈ Icc 1 N
    · have h2 : x+h-j ∉ Icc 1 N := by
        simp only [T, mem_filter, hx, true_and, mem_Icc] at h1 hnot ⊢
        omega
      simp [col, h2]
    · simp [col, h1]

lemma gram {α β : Type*} (S : Finset α) (T : Finset β) (A : β → α → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, (∑ i ∈ T, A i x * A i y)^2) =
    ∑ i ∈ T, ∑ j ∈ T, (∑ x ∈ S, A i x * A j x)^2 := by
  simp only [sq, sum_mul_sum]
  have ex := sum_comm (s := S ×ˢ S) (t := T ×ˢ T)
    (f := fun p q => A q.1 p.1 * A q.1 p.2 * (A q.2 p.1 * A q.2 p.2))
  simp only [sum_product] at ex
  rw [ex]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma remap (S T : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (into : ∀ i ∈ S, f i ∈ T) (inj : Set.InjOn f S) :
    ∑ i ∈ S, g (f i) ≤ ∑ j ∈ T, g j := by
  rw [← sum_image inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hg j)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact into i hi

lemma tri {H : ℕ} (D : ℕ → ℕ → ℝ) (V : ℕ → ℝ)
    (hv : ∀ d, 0 ≤ V d) (hs : ∀ i j, D i j = D j i)
    (he : ∀ i ∈ range H, ∀ j ≤ i, D i j = V (i-j)) :
    (∑ i ∈ range H, ∑ j ∈ range H, D i j) ≤
      2 * H * ∑ d ∈ range H, V d := by
  let A (i j : ℕ) := if j ≤ i then V (i-j) else 0
  have hu (i : ℕ) (hi : i ∈ range H) :
      ∑ j ∈ range H, A i j ≤ ∑ d ∈ range H, V d := by
    simp only [A, ← sum_filter]
    refine remap _ _ (fun j => i-j) V hv ?_ ?_
    · simp only [mem_range, mem_filter] at hi ⊢
      intros
      omega
    · intro j hj k hk hjk
      simp only [mem_coe, mem_filter] at hj hk
      dsimp at hjk
      omega
  calc
    _ ≤ ∑ i ∈ range H, ∑ j ∈ range H, (A i j + A j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases h : j ≤ i
      · rw [he i hi j h]
        simpa [A,h] using (show 0 ≤ A j i by unfold A; split <;> simp [hv])
      · rw [hs i j, he j hj i (by omega)]
        simp [A, h, show i ≤ j by omega]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := range H) (t := range H) (f := fun i j => A j i)]
      have hh := sum_le_sum hu
      simpa only [sum_const, card_range, nsmul_eq_mul, two_mul, add_mul] using add_le_add hh hh

def entry (N H : ℕ) (u : ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ i ∈ range H, col N u i x * col N u i y

lemma rowBound (N H : ℕ) (u : ℕ → ℝ) (x : ℕ) (hx : x ∈ Icc 1 (N+H)) :
    ∑ h ∈ Icc 0 N, (entry N H u x (x+h))^2 ≤
      ∑ y ∈ Icc 1 (N+H), (entry N H u x y)^2 := by
  let S := (Icc 0 N).filter fun h => x+h ≤ N+H
  rw [← sum_subset (show S ⊆ Icc 0 N from filter_subset _ _)]
  · refine remap S _ (fun h => x+h) (fun y => (entry N H u x y)^2) (fun _ => sq_nonneg _) ?_ ?_
    · simp only [S, mem_filter, mem_Icc] at hx ⊢
      intros
      omega
    · intro h _ k _ he
      exact Nat.add_left_cancel he
  · intro h hh hout
    have hn : ¬ x+h ≤ N+H := fun e => hout (mem_filter.mpr ⟨hh,e⟩)
    suffices entry N H u x (x+h) = 0 by simp [this]
    refine sum_eq_zero fun i hi => ?_
    have ho : x+h-i ∉ Icc 1 N := by simp only [mem_range, mem_Icc] at hi ⊢; omega
    simp [col, ho]

lemma cs {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ i ∈ S, g i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (g i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g

lemma diag (N H : ℕ) (u : ℕ → ℝ) (h : ℕ) :
    ((H : ℝ) * corr N u h)^2 ≤ ((N : ℝ)+H) *
      ∑ x ∈ Icc 1 (N+H), (entry N H u x (x+h))^2 := by
  have he : (∑ x ∈ Icc 1 (N+H), entry N H u x (x+h)) = (H : ℝ) * corr N u h := by
    unfold entry
    rw [sum_comm]
    have aux (i : ℕ) (hi : i ∈ range H) :
        ∑ x ∈ Icc 1 (N+H), col N u i x * col N u i (x+h) = corr N u h :=
      cross u (mem_range.mp hi).le (Nat.add_comm h i)
    rw [sum_congr rfl aux, sum_const, card_range, nsmul_eq_mul]
  rw [← he]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_add] using
    cs (Icc 1 (N+H)) (fun x => entry N H u x (x+h))

/-- A short interval of shifts controls the full second moment, for any real sequence. -/
theorem short_bound {N H : ℕ} (u : ℕ → ℝ) (hp : 0 < H) (hh : H ≤ N) :
    (H : ℝ) * (∑ h ∈ Icc 0 N, corr N u h ^ 2) ≤
      4 * N * ∑ d ∈ range H, corr N u d ^ 2 := by
  let S := Icc 1 (N+H)
  let V (d : ℕ) := corr N u d ^ 2
  let D (i j : ℕ) := (∑ x ∈ S, col N u i x * col N u j x)^2
  have hg : (∑ x ∈ S, ∑ y ∈ S, entry N H u x y ^ 2) ≤
      2 * H * ∑ d ∈ range H, V d := by
    unfold entry
    rw [gram]
    refine tri D V (fun _ => sq_nonneg _) ?_ ?_
    · intro i j
      simp only [D, mul_comm]
    · intro i hi j hj
      have e := cross (N := N) (j := j) (h := 0) (d := i-j) u (mem_range.mp hi).le (by omega)
      simp only [Nat.add_zero] at e
      exact congrArg (· ^ 2) e
  have he : (∑ h ∈ Icc 0 N, ∑ x ∈ S, entry N H u x (x+h) ^ 2) ≤
      2 * H * ∑ d ∈ range H, V d := by
    rw [sum_comm]
    exact (sum_le_sum fun x hx => rowBound N H u x hx).trans hg
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < H by positivity)
  calc
    _ = ∑ h ∈ Icc 0 N, ((H : ℝ) * corr N u h)^2 := by
      simp only [mul_pow, ← mul_sum]
      ring
    _ ≤ ((N : ℝ)+H) * (∑ h ∈ Icc 0 N, ∑ x ∈ S, entry N H u x (x+h) ^ 2) := by
      rw [mul_sum]
      exact sum_le_sum fun h _ => diag N H u h
    _ ≤ ((N : ℝ)+N) * (2 * H * ∑ d ∈ range H, V d) :=
      mul_le_mul (add_le_add le_rfl (by exact_mod_cast hh)) he
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by unfold V; ring

def odds (M : ℕ) : Finset ℕ := (Icc 1 M).filter Odd

lemma split_even (M : ℕ) (f : ℕ → ℝ) (hf : ∀ m, f (2*m) = f m) :
    (∑ m ∈ Icc 1 M, f m) =
      (∑ m ∈ Icc 1 (M/2), f m) + ∑ m ∈ odds M, f m := by
  have e : (∑ n ∈ Icc 1 M with ¬ Odd n, f n) = ∑ m ∈ Icc 1 (M/2), f m := by
    refine sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_Icc, Nat.odd_iff]
      intros
      omega
    · simp only [mem_filter, mem_Icc, Nat.odd_iff]
      intros
      omega
    · intro m hm
      refine ⟨2*m, ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.odd_iff] at hm ⊢
      omega
    · intro n hn
      have h : 2*(n/2) = n := by
        simp only [mem_filter, Nat.odd_iff] at hn
        omega
      exact (congrArg f h).symm.trans (hf (n/2))
  rw [← e, add_comm]
  exact (sum_filter_add_sum_filter_not _ Odd f).symm

/-- Repeated halving costs a constant in the quadratic bound. -/
lemma odd_cs (M : ℕ) (f : ℕ → ℝ) (hf : ∀ m, f (2*m) = f m) :
    (∑ m ∈ Icc 1 M, f m)^2 ≤ 12 * M * ∑ m ∈ odds M, f m ^ 2 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hz : M = 0
    · simp [hz]
    have hcard : ((odds M).card : ℝ) ≤ M := by
      exact_mod_cast (show (odds M).card ≤ M by
        simpa using card_le_card (show odds M ⊆ Icc 1 M from filter_subset _ _))
    have ht : ((M/2 : ℕ):ℝ) ≤ (M:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast Nat.div_mul_le_self M 2
    have hs : odds (M/2) ⊆ odds M := by
      intro m hm
      simp only [odds, mem_filter, mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
    have hsum : (∑ m ∈ odds (M/2), f m ^ 2) ≤ ∑ m ∈ odds M, f m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    have he : (∑ m ∈ Icc 1 (M/2), f m)^2 ≤ 12 * ((M:ℝ)/2) * ∑ m ∈ odds M, f m ^ 2 := by
      refine (ih (M/2) (by omega)).trans ?_
      gcongr
    have ho : (∑ m ∈ odds M, f m)^2 ≤ (M:ℝ) * ∑ m ∈ odds M, f m ^ 2 :=
      (cs (odds M) f).trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
    rw [split_even M f hf]
    nlinarith only [he, ho, sq_nonneg
      ((∑ m ∈ Icc 1 (M/2), f m) - 2 * ∑ m ∈ odds M, f m)]

lemma double_sign (n : ℕ) :
    (-1:ℝ) ^ (Nat.digits 2 (2*n)).sum = (-1:ℝ) ^ (Nat.digits 2 n).sum := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hn)]
  simp

/-- Short-shift energy, excluding the equal rows and the zero shift. -/
def offEnergy (M N H : ℕ) (a : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ odds M, ∑ r ∈ (odds M).erase m,
    ∑ h ∈ Ico 1 H, corr N (a m r) h ^ 2

lemma corr_sq {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) (N h : ℕ) :
    corr N u h ^ 2 ≤ (N : ℝ)^2 := by
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) by positivity)]
  unfold corr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Icc 1 (N-h), (1:ℝ) := by
      refine sum_le_sum fun n _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hu _) (hu _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    _ ≤ _ := by simp

lemma discard {M N H : ℕ} (hH : 0 < H) (hM : H ≤ M)
    (a : ℕ → ℕ → ℕ → ℝ) (ha : ∀ m r n, |a m r n| ≤ 1) :
    (∑ m ∈ odds M, ∑ r ∈ odds M, ∑ h ∈ range H, corr N (a m r) h ^ 2) ≤
      offEnergy M N H a + 2 * ((M:ℝ) * N)^2 := by
  let S := odds M
  have hcard : (S.card : ℝ) ≤ M := by
    exact_mod_cast (show S.card ≤ M by
      simpa using card_le_card (show S ⊆ Icc 1 M from filter_subset _ _))
  let E (m r : ℕ) := ∑ h ∈ Ico 1 H, corr N (a m r) h ^ 2
  have h0 : (range H).erase 0 = Ico 1 H := by
    ext h
    simp only [mem_erase, mem_range, mem_Ico]
    omega
  have bound (m : ℕ) (hm : m ∈ S) :
      (∑ r ∈ S, ∑ h ∈ range H, corr N (a m r) h ^ 2) ≤
        (∑ r ∈ S.erase m, E m r) + 2 * M * (N : ℝ)^2 := by
    have hdiag : E m m ≤ (M:ℝ) * (N:ℝ)^2 := by
      refine (sum_le_sum fun h _ => corr_sq (ha m m) N h).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show H-1 ≤ M by omega)) (sq_nonneg _)
    calc
      _ ≤ ∑ r ∈ S, (E m r + (N:ℝ)^2) := by
        refine sum_le_sum fun r _ => ?_
        rw [← sum_erase_add _ _ (mem_range.mpr hH), h0]
        exact add_le_add le_rfl (corr_sq (ha m r) N 0)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_erase_add S (E m) hm, sum_const, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg (N : ℝ))]
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  change offEnergy M N H a + _ ≤ _
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  exact le_of_eq (by ring)

def longMass (M N : ℕ) (a : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 M, ∑ h ∈ Icc 0 N, |corr N (a m r) h|

lemma averaged {M N H : ℕ} (hH : 0 < H) (hM : H ≤ M) (hN : M ≤ N)
    (a : ℕ → ℕ → ℕ → ℝ) (ha : ∀ m r n, |a m r n| ≤ 1)
    (hl : ∀ m r, a (2*m) r = a m r) (hr : ∀ m r, a m (2*r) = a m r) :
    (H:ℝ) * longMass M N a ^ 2 ≤
      1152 * ((M:ℝ)*N)^2 * (offEnergy M N H a + 2 * ((M:ℝ)*N)^2) := by
  let S := odds M
  let E := ∑ m ∈ S, ∑ r ∈ S, ∑ h ∈ Icc 0 N, corr N (a m r) h ^ 2
  have e0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let g (m r : ℕ) := ∑ h ∈ Icc 0 N, |corr N (a m r) h|
  have hrow (m : ℕ) : (∑ r ∈ Icc 1 M, g m r)^2 ≤
      12 * M * (((N:ℝ)+1) * ∑ r ∈ S, ∑ h ∈ Icc 0 N, corr N (a m r) h ^ 2) := by
    refine (odd_cs M (g m) (fun r => by simp only [g, hr])).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    simpa [g, Nat.card_Icc, sq_abs] using cs (Icc 0 N) (fun h => |corr N (a m r) h|)
  have hcs : longMass M N a ^ 2 ≤ 12 * M * (12 * M * (((N:ℝ)+1) * E)) := by
    refine (odd_cs M (fun m => ∑ r ∈ Icc 1 M, g m r) (fun m => by simp only [g, hl])).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold E
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun m _ => hrow m
  have he : (H:ℝ) * E ≤ 4 * N * (offEnergy M N H a + 2 * ((M:ℝ)*N)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (discard hH hM a ha)
      (show (0:ℝ) ≤ 4 * (N:ℝ) by positivity))
    unfold E
    simp only [mul_sum]
    refine sum_le_sum fun m _ => sum_le_sum fun r _ => ?_
    simpa only [mul_sum] using short_bound (a m r) hH (hM.trans hN)
  have hn : (N:ℝ) + 1 ≤ 2*N := by
    have : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  calc
    _ ≤ (H:ℝ) * (12 * M * (12 * M * (2*(N:ℝ) * E))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hcs.trans ?_
      gcongr
    _ = 12 * (M:ℝ) * (12 * M * (2*(N:ℝ))) * (H * E) := by ring
    _ ≤ 12 * (M:ℝ) * (12 * M * (2*(N:ℝ))) * (4 * N *
        (offEnergy M N H a + 2 * ((M:ℝ)*N)^2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

lemma power_loss {x y w h b C δ : ℝ} (hx : 0 < x) (hc : 0 < C)
    (hw : 0 ≤ w) (hsize : w ≤ x) (hh : x^δ ≤ h)
    (he : b ≤ C*h*x^(2-δ))
    (hy : h*y^2 ≤ 1152*w^2*(b + 2*w^2)) :
    y ≤ (1152*(C+2)+1)*x^(2-δ/2) := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hsq : w^2 ≤ x^2 := by gcongr
  have hdiag : x^2 ≤ h * x^(2-δ) := by
    calc
      _ = x^δ * x^(2-δ) := by
        rw [← Real.rpow_add hx, show δ + (2-δ) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have hb : b + 2*w^2 ≤ (C+2)*h*x^(2-δ) := by
    linarith only [he, hsq, hdiag]
  have hnum : 1152*(C+2) ≤ (1152*(C+2)+1)^2 := by nlinarith
  have ht : y^2 ≤ ((1152*(C+2)+1)*x^(2-δ/2))^2 := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ 1152*w^2*((C+2)*h*x^(2-δ)) := hy.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ ≤ 1152*x^2*((C+2)*h*x^(2-δ)) := by gcongr
      _ = h * (1152*(C+2) * x^((2-δ/2) * (2:ℕ))) := by
        rw [show (2-δ/2) * ((2:ℕ):ℝ) = (2:ℕ) + (2-δ) by push_cast; ring,
          Real.rpow_add hx, Real.rpow_natCast]
        ring
      _ ≤ _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum (by positivity)) hp.le
  exact le_of_not_gt fun hgt => ht.not_gt (pow_lt_pow_left₀ hgt (by positivity) (by decide))

/-- The shift length can vary with the rectangle. The exponent is shared. -/
def shortEstimate : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ X : ℕ, 2 ≤ X →
    let U := ⌊(X:ℝ)^(1/32 : ℝ)⌋₊
    let t := fun j : ℕ => (-1 : ℝ) ^ (Nat.digits 2 j).sum
    ∀ M N : ℕ, U < M → M ≤ N → M*N ≤ X →
      ∃ H : ℕ, (X:ℝ)^δ ≤ H ∧ H ≤ M ∧
        offEnergy M N H (fun m r n => t (m*n) * t (r*n)) ≤ C * H * (X:ℝ)^(2-δ)

theorem sufficient : shortEstimate → Hyperbola.H2 := by
  rintro ⟨δ, hd, C, hc, h⟩
  refine ⟨δ/2, by positivity, 1152*(C+2)+1, by positivity, ?_⟩
  intro X hx U t M N hm hn hmn
  obtain ⟨H, hh, hM, he⟩ := h X hx M N hm hn hmn
  let a := fun m r n : ℕ => t (m*n) * t (r*n)
  have ha (m r n : ℕ) : |a m r n| ≤ 1 := by simp [a, t, abs_mul, abs_pow]
  have hH : 0 < H := by
    have : (0:ℝ) < H := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hl (m r : ℕ) : a (2*m) r = a m r := by
    funext n
    simp only [a, t, mul_assoc 2, double_sign]
  have hr (m r : ℕ) : a m (2*r) = a m r := by
    funext n
    simp only [a, t, mul_assoc 2, double_sign]
  exact power_loss (by positivity) hc (by positivity) (by exact_mod_cast hmn) hh he
    (averaged hH hM hn a ha hl hr)

end ShortShifts

/-
For a truncated row derivative only those n with a carry through the high
digits matter. The count telescopes. A second Gram expansion then extends
the positive symmetric sum from incomplete to complete dyadic rectangles.
-/
namespace DyadicRows
open Finset ShortShifts

def t (j : ℕ) : ℝ := (-1 : ℝ) ^ (Nat.digits 2 j).sum

@[simp] lemma sign_abs (j : ℕ) : |t j| = 1 := by simp [t, abs_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/oeis-a292569.R1.lean#L19-L60 (via LTS Wiki)
lemma sign_split (j k : ℕ) : t j = t (j % 2^k) * t (j / 2^k) := by
  let n := j % 2^k
  let m := j / 2^k
  have hn : (Nat.digits 2 n).length ≤ k :=
    (Nat.digits_length_le_iff (by decide) n).mpr (Nat.mod_lt _ (by positivity))
  have e : n + 2^k * m = j := Nat.mod_add_div _ _
  change t j = t n * t m
  by_cases hm : m = 0
  · rw [hm] at e
    simp only [mul_zero, add_zero] at e
    rw [e, hm]
    simp [t]
  have ha := Nat.digits_append_zeroes_append_digits (b := 2) (n := n)
    (k := k - (Nat.digits 2 n).length) (by decide) (Nat.pos_of_ne_zero hm)
  rw [Nat.add_sub_of_le hn, e] at ha
  unfold t
  rw [← ha, List.sum_append, List.sum_append]
  simp [pow_add]

def diff (Q m n h : ℕ) : ℝ := (↑(m*(n+h)/Q) : ℝ) - ↑(m*n/Q)

lemma diff_nonneg (Q m n h : ℕ) : 0 ≤ diff Q m n h := by
  unfold diff
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/proofs/ZagierMZV.zagier_conjecture.R1.H3.R1.H2.R1.H1.lean#L64-L83 (via LTS Wiki)
lemma window (g : ℕ → ℝ) (hg : Monotone g) (h0 : ∀ n, 0 ≤ g n) {N h : ℕ} (hh : h ≤ N) :
    ∑ n ∈ Icc 1 (N-h), (g (n+h) - g n) ≤ h * g N := by
  let A (n : ℕ) := g (n+1)
  have e : (∑ n ∈ Icc 1 (N-h), (g (n+h) - g n)) =
      ∑ n ∈ range (N-h), (A (h+n) - A n) := by
    refine sum_bij (fun n _ => n-1) ?_ ?_ ?_ ?_
    · simp only [mem_Icc, mem_range]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro n hn
      refine ⟨n+1, ?_, by omega⟩
      simp only [mem_Icc, mem_range] at hn ⊢
      omega
    · intro n hn
      simp only [mem_Icc] at hn
      unfold A
      rw [show h+(n-1)+1 = n+h by omega, show n-1+1 = n by omega]
  have he := sum_range_add A h (N-h)
  have hf := sum_range_add A (N-h) h
  rw [Nat.add_sub_of_le hh] at he
  rw [Nat.sub_add_cancel hh] at hf
  have hu : ∑ i ∈ range h, A (N-h+i) ≤ h * g N := by
    simpa using (sum_le_sum (s := range h) (f := fun i => A (N-h+i)) (g := fun _ => g N)
      fun i hi => hg (show N-h+i+1 ≤ N by have := mem_range.mp hi; omega))
  rw [e, sum_sub_distrib]
  linarith only [he, hf, hu, show 0 ≤ ∑ i ∈ range h, A i from sum_nonneg fun i _ => h0 _]

def row (h m n : ℕ) := t (m*(n+h)) * t (m*n)

def low (Q h m n : ℕ) := t (m*(n+h) % Q) * t (m*n % Q)

@[simp] lemma abs_row (h m n : ℕ) : |row h m n| = 1 := by simp [row, abs_mul]
@[simp] lemma abs_low (Q h m n : ℕ) : |low Q h m n| = 1 := by simp [low, abs_mul]

lemma carry (k m n h : ℕ) :
    |row h m n - low (2^k) h m n| ≤ 2 * diff (2^k) m n h := by
  by_cases he : m*(n+h)/2^k = m*n/2^k
  · have hsq : t (m*n/2^k)^2 = 1 := by rw [← sq_abs, sign_abs, one_pow]
    have heq : row h m n = low (2^k) h m n := by
      rw [row, sign_split (m*(n+h)) k, sign_split (m*n) k, he, low]
      rw [mul_mul_mul_comm, ← sq, hsq, mul_one]
    simp [heq, diff, he]
  · have hm : m*n/2^k < m*(n+h)/2^k :=
      lt_of_le_of_ne (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) (Ne.symm he)
    have hu : 1 ≤ diff (2^k) m n h := by
      unfold diff
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hm
    refine (abs_sub _ _).trans ?_
    rw [abs_row, abs_low]
    linarith

lemma carry_sum {N H M k h m : ℕ} (hH : 0 < H) (hM : 0 < M) (hm : m ≤ M)
    (hh : h ≤ H) (hn : h ≤ N) (hq : M * H^2 ≤ 2^k) :
    (∑ n ∈ Icc 1 (N-h), |row h m n - low (2^k) h m n|) ≤ 2 * N / H := by
  have hw : ∑ n ∈ Icc 1 (N-h), diff (2^k) m n h ≤
      (h:ℝ) * (↑(m*N / 2^k):ℝ) := by
    refine window (fun n => (↑(m*n/2^k):ℝ)) ?_ (fun _ => by positivity) hn
    exact fun i j hij => Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij))
  have hs : h * (m*N / 2^k) * H ≤ N := by
    apply le_of_mul_le_mul_left _ hM
    calc
      _ ≤ M * (H * (m*N / 2^k) * H) := by gcongr
      _ = (M * H^2) * (m*N / 2^k) := by ring
      _ ≤ 2^k * (m*N / 2^k) := Nat.mul_le_mul_right _ hq
      _ ≤ m*N := Nat.mul_div_le _ _
      _ ≤ M*N := Nat.mul_le_mul_right _ hm
  refine (sum_le_sum fun n _ => carry k m n h).trans ?_
  rw [← mul_sum, le_div_iff₀ (by positivity)]
  have hr : (h:ℝ) * (↑(m*N / 2^k):ℝ) * H ≤ N := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg H), hr]

def pairSum (T : Finset ℕ) (A : ℕ → ℕ → ℝ) (m r : ℕ) : ℝ :=
  ∑ n ∈ T, A m n * A r n

def energy (S T : Finset ℕ) (A : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ S, ∑ r ∈ S, pairSum T A m r ^ 2

lemma energy_flip (S T : Finset ℕ) (A : ℕ → ℕ → ℝ) :
    energy S T A = energy T S (fun n m => A m n) := gram S T (fun n m => A m n)

lemma pair_abs (N h m r : ℕ) (A : ℕ → ℕ → ℝ) (ha : ∀ i j, |A i j| = 1) :
    |pairSum (Icc 1 (N-h)) A m r| ≤ N := by
  unfold pairSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, ha]

lemma pair_diff {N H M k h m r : ℕ} (hH : 0 < H) (hM : 0 < M) (hm : m ≤ M) (hr : r ≤ M)
    (hh : h ≤ H) (hn : h ≤ N) (hq : M * H^2 ≤ 2^k) :
    |pairSum (Icc 1 (N-h)) (row h) m r - pairSum (Icc 1 (N-h)) (low (2^k) h) m r| ≤
      4 * N / H := by
  let A := row h
  let B := low (2^k) h
  have step (n : ℕ) : |A m n * A r n - B m n * B r n| ≤
      |A m n-B m n| + |A r n-B r n| := by
    rw [show A m n * A r n - B m n * B r n =
      (A m n - B m n) * A r n + B m n * (A r n - B r n) by ring]
    refine (abs_add_le _ _).trans ?_
    simp [abs_mul, A, B]
  unfold pairSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => step n).trans ?_)
  rw [sum_add_distrib]
  refine (add_le_add (carry_sum hH hM hm hh hn hq) (carry_sum hH hM hr hh hn hq)).trans ?_
  exact le_of_eq (by ring)

lemma pair_sq {N H M k h m r : ℕ} (hH : 0 < H) (hM : 0 < M) (hm : m ≤ M) (hr : r ≤ M)
    (hh : h ≤ H) (hn : h ≤ N) (hq : M * H^2 ≤ 2^k) :
    pairSum (Icc 1 (N-h)) (row h) m r ^ 2 ≤
      pairSum (Icc 1 (N-h)) (low (2^k) h) m r ^ 2 + 8 * (N:ℝ)^2 / H := by
  let a := pairSum (Icc 1 (N-h)) (row h) m r
  let b := pairSum (Icc 1 (N-h)) (low (2^k) h) m r
  have hp : |a+b| ≤ (N:ℝ)+N :=
    (abs_add_le _ _).trans (add_le_add (pair_abs N h m r _ (abs_row h))
      (pair_abs N h m r _ (abs_low (2^k) h)))
  rw [add_comm, ← sub_le_iff_le_add, sq_sub_sq, mul_comm]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (pair_diff hH hM hm hr hh hn hq) hp (abs_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

lemma truncate {N H M k h : ℕ} (hH : 0 < H) (hM : H ≤ M) (hmn : M ≤ N)
    (hh : h ≤ H) (hq : M * H^2 ≤ 2^k) :
    energy (odds M) (Icc 1 (N-h)) (row h) ≤
      energy (odds M) (Icc 1 (N-h)) (low (2^k) h) + 8 * ((M:ℝ)*N)^2 / H := by
  let S := odds M
  have hb (m : ℕ) (hm : m ∈ S) : m ≤ M := (mem_Icc.mp (mem_filter.mp hm).1).2
  have hcard : (S.card : ℝ) ≤ M := by
    exact_mod_cast (show S.card ≤ M by
      simpa using card_le_card (show S ⊆ Icc 1 M from filter_subset _ _))
  unfold energy
  refine (sum_le_sum fun m hm => sum_le_sum fun r hr =>
    pair_sq hH (lt_of_lt_of_le hH hM) (hb m hm) (hb r hr) hh
      (hh.trans (hM.trans hmn)) hq).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ (M:ℝ) * (M * (8 * (N:ℝ)^2 / H)) := by
      change (S.card:ℝ) * (S.card * _) ≤ _
      gcongr
    _ = _ := by ring

lemma energy_mono {S U : Finset ℕ} (T : Finset ℕ) (A : ℕ → ℕ → ℝ) (hs : S ⊆ U) :
    energy S T A ≤ energy U T A := by
  refine (sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg
    (f := fun r => pairSum T A m r ^ 2) hs (fun _ _ _ => sq_nonneg _)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma low_period (Q h m n : ℕ) : low Q h m (n%Q) = low Q h m n := by
  unfold low
  have he : n%Q + h ≡ n+h [MOD Q] := (Nat.mod_modEq n Q).add_right h
  rw [show (m * (n%Q+h)) % Q = (m * (n+h)) % Q from he.mul_left m, Nat.mul_mod_mod]

lemma cover {N q : ℕ} (hq : 0 < q) (h : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hp : ∀ n, f (n%q) = f n) :
    ∑ n ∈ Icc 1 (N-h), f n ≤ (((N/q:ℕ):ℝ)+1) * ∑ a ∈ range q, f a := by
  let S := Icc 1 (N-h)
  let e := fun n : ℕ => (n/q, n%q)
  have he : Set.InjOn e S := by
    intro n _ m _ hnm
    have hd := congrArg Prod.fst hnm
    have hr := congrArg Prod.snd hnm
    dsimp [e] at hd hr
    calc
      _ = n%q + q*(n/q) := (Nat.mod_add_div n q).symm
      _ = _ := by rw [hd, hr, Nat.mod_add_div]
  have hi : S.image e ⊆ range (N/q+1) ×ˢ range q := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right ((mem_Icc.mp hn).2.trans (Nat.sub_le ..)))),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  calc
    _ = ∑ p ∈ S.image e, f p.2 := by
      rw [sum_image he]
      simp only [S, e, hp]
    _ ≤ ∑ p ∈ range (N/q+1) ×ˢ range q, f p.2 :=
      sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => hf _
    _ = _ := by simp [sum_product]

/-- The only energy still needed has a full dyadic period of columns,
and all odd row residues. -/
def complete (q h : ℕ) := energy (odds q) (range q) (low q h)

lemma complete_bound {M N q : ℕ} (hq : 0 < q) (hm : M ≤ q) (h : ℕ) :
    energy (odds M) (Icc 1 (N-h)) (low q h) ≤
      (((N/q:ℕ):ℝ)+1)^2 * complete q h := by
  have hs : odds M ⊆ odds q := by
    intro m hmem
    simp only [odds, mem_filter, mem_Icc] at hmem ⊢
    exact ⟨⟨hmem.1.1, hmem.1.2.trans hm⟩, hmem.2⟩
  refine (energy_mono _ _ hs).trans ?_
  unfold complete
  rw [energy_flip, energy_flip (odds q) (range q)]
  let g (x y : ℕ) := (∑ m ∈ odds q, low q h m x * low q h m y)^2
  have e (x : ℕ) : ∑ y ∈ Icc 1 (N-h), g x y ≤
      (((N/q:ℕ):ℝ)+1) * ∑ y ∈ range q, g x y :=
    cover hq h (g x) (fun _ => sq_nonneg _) (fun _ => by simp only [g, low_period])
  have w : (∑ x ∈ Icc 1 (N-h), ∑ y ∈ range q, g x y) ≤
      (((N/q:ℕ):ℝ)+1) * ∑ x ∈ range q, ∑ y ∈ range q, g x y :=
    cover hq h _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => by simp only [g, low_period])
  refine (sum_le_sum fun x _ => e x).trans ?_
  rw [← mul_sum, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left w (by positivity)

/-- The area of the completed square times the number of periods. -/
lemma completion_cost {N M H q : ℕ} (hh : 0 < H) (hmn : M ≤ N) (hq : q ≤ 2*(M*H^2)) :
    (((N/q:ℕ):ℝ)+1) * (q:ℝ)^2 ≤ 6 * ((M:ℝ)*N) * (H:ℝ)^4 := by
  have hc : (N/q+1) * q^2 ≤ 6 * (M*N) * H^4 := by
    have hq' : q ≤ 2 * (N*H^2) :=
      hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmn))
    have hn : N ≤ N * H^2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc
      _ = (N/q*q + q) * q := by ring
      _ ≤ (3*(N*H^2)) * (2*(M*H^2)) := by
        exact Nat.mul_le_mul (by have := Nat.div_mul_le_self N q; omega) hq
      _ = _ := by ring
  exact_mod_cast hc

lemma analytic_cost {x q H A C ε δ : ℝ} (hx : 1 ≤ x) (hq : 0 < q)
    (hH : 0 < H) (hA : 0 ≤ A) (hC : 0 < C)
    (h1 : x^δ ≤ H) (h2 : H ≤ 2*x^δ) (h3 : x^(9*δ) ≤ q^ε)
    (ha : A*q^2 ≤ 6*x*H^4) :
    A^2 * (C*q^(4-ε)) + 8*x^2/H ≤ (18432*C+8)*x^(2-δ) := by
  have xp : 0 < x := by linarith
  have hs : H^9 ≤ 512*q^ε := by
    calc
      _ ≤ (2*x^δ)^9 := by gcongr
      _ = 512*x^(9*δ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast xp.le]
        norm_num [mul_comm]
      _ ≤ _ := by gcongr
  have hc : H*(A^2 * (C*q^(4-ε))) ≤ 18432*C*x^2 := by
    rw [Real.rpow_sub hq, Real.rpow_ofNat]
    calc
      _ = C * (A*q^2)^2 * H / q^ε := by ring
      _ ≤ C * (6*x*H^4)^2 * H / q^ε := by gcongr
      _ = 36*C*x^2 * H^9 / q^ε := by ring
      _ ≤ 36*C*x^2 * (512*q^ε) / q^ε := by gcongr
      _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_left _ hH
  calc
    _ ≤ (18432*C+8)*x^2 := by
      rw [mul_add H, mul_div_cancel₀ _ hH.ne']
      linarith
    _ = x^δ * ((18432*C+8)*x^(2-δ)) := by
      rw [mul_left_comm, ← Real.rpow_add xp,
        show δ+(2-δ) = (2:ℕ) by push_cast; ring, Real.rpow_natCast]
    _ ≤ _ := by gcongr

lemma choose_scale {X M : ℕ} {ε δ : ℝ} (hx : 1 ≤ (X:ℝ))
    (hm : ⌊(X:ℝ)^(1/32:ℝ)⌋₊ < M)
    (hd : 0 < δ) (he : 0 < ε) (hδ : δ ≤ 1/32) (hl : 9*δ ≤ 1/32*ε) :
    ∃ H k : ℕ, let q := 2^k
      0 < H ∧ H ≤ M ∧ M*H^2 ≤ q ∧ q ≤ 2*(M*H^2) ∧
      (X:ℝ)^δ ≤ H ∧ (H:ℝ) ≤ 2*(X:ℝ)^δ ∧
      (X:ℝ)^(9*δ) ≤ (q:ℝ)^ε ∧ ∀ h : ℕ, h < H → (h:ℝ) ≤ (q:ℝ)^ε := by
  let H := ⌊(X:ℝ)^δ⌋₊ + 1
  have hp : 0 < H := Nat.succ_pos _
  have hM : H ≤ M := Nat.lt_of_le_of_lt
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hδ)) hm
  let k := (Nat.log 2 (M*H^2)).succ
  let q : ℕ := 2^k
  have hq : M*H^2 ≤ q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M*H^2)).le
  have hqb : q ≤ 2*(M*H^2) := by
    have : 0 < M := hp.trans_le hM
    unfold q k
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity))
  have hw : (X:ℝ)^(9*δ) ≤ (q:ℝ)^ε := by
    calc
      _ ≤ (X:ℝ)^((1/32:ℝ)*ε) := Real.rpow_le_rpow_of_exponent_le hx hl
      _ = ((X:ℝ)^(1/32:ℝ))^ε := Real.rpow_mul (by positivity) _ _
      _ ≤ (M:ℝ)^ε := Real.rpow_le_rpow (by positivity) (Nat.lt_of_floor_lt hm).le he.le
      _ ≤ (q:ℝ)^ε := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (Nat.le_mul_of_pos_right M (by positivity)).trans hq) he.le
  refine ⟨H, k, hp, hM, hq, hqb, ?_, ?_, hw, ?_⟩
  · simpa [H] using (Nat.lt_floor_add_one ((X:ℝ)^δ)).le
  · unfold H
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (X:ℝ)^δ by positivity), Real.one_le_rpow hx hd.le]
  · intro h hh
    have hu : h ≤ ⌊(X:ℝ)^δ⌋₊ := Nat.le_of_lt_succ hh
    exact ((Nat.le_floor_iff (by positivity)).mp hu).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : δ ≤ 9*δ)).trans hw)

/-- One saving, uniformly for short shifts on full power-of-two boxes. -/
def fullEstimate : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ k h : ℕ, 0 < h → (h:ℝ) ≤ ((2^k:ℕ):ℝ)^ε →
      complete (2^k) h ≤ C * ((2^k:ℕ):ℝ)^(4-ε)

lemma sum_shifts {M N H : ℕ} (K : ℝ) (hk : 0 ≤ K)
    (he : ∀ h ∈ Ico 1 H, energy (odds M) (Icc 1 (N-h)) (row h) ≤ K) :
    offEnergy M N H (fun m r n => t (m*n) * t (r*n)) ≤ H * K := by
  let S := odds M
  let R (m r h : ℕ) := pairSum (Icc 1 (N-h)) (row h) m r ^ 2
  have id (m r h : ℕ) :
      corr N (fun n => t (m*n) * t (r*n)) h = pairSum (Icc 1 (N-h)) (row h) m r := by
    refine sum_congr rfl fun n _ => ?_
    unfold row
    ring
  unfold offEnergy
  simp only [id]
  calc
    _ ≤ ∑ m ∈ S, ∑ r ∈ S, ∑ h ∈ Ico 1 H, R m r h := by
      exact sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (erase_subset m S)
        fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ h ∈ Ico 1 H, energy S (Icc 1 (N-h)) (row h) := by
      have e := sum_comm (s := S ×ˢ S) (t := Ico 1 H) (f := fun p h => R p.1 p.2 h)
      simpa only [sum_product, energy, R] using e
    _ ≤ ∑ _h ∈ Ico 1 H, K := sum_le_sum he
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) hk

theorem to_short : fullEstimate → shortEstimate := by
  rintro ⟨ε, hε, C, hc, h⟩
  let δ := min (1/32 : ℝ) (ε/288)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, 18432*C+8, by positivity, ?_⟩
  intro X hx U signs M N hm hn hmn
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  obtain ⟨H,k,hH,hmH,hq,hq2,hxH,hHx,hpow,hshift⟩ := choose_scale hx1 hm hd hε
    (min_le_left _ _) (by linarith [show δ ≤ ε/288 from min_le_right _ _])
  let q : ℕ := 2^k
  have hqp : 0 < q := by unfold q; positivity
  have hmQ : M ≤ q := (Nat.le_mul_of_pos_right _ (show 0 < H^2 by positivity)).trans hq
  have harea : (M:ℝ) * N ≤ X := by exact_mod_cast hmn
  refine ⟨H, hxH, hmH, ?_⟩
  rw [mul_right_comm (18432*C+8), mul_comm _ (H:ℝ)]
  apply sum_shifts _ (by positivity)
  intro d hd'
  obtain ⟨hd1, hdH⟩ := mem_Ico.mp hd'
  have hcq : complete q d ≤ C * (q:ℝ)^(4-ε) := h k d hd1 (hshift d hdH)
  have ha : (((N/q:ℕ):ℝ)+1) * (q:ℝ)^2 ≤ 6 * X * (H:ℝ)^4 := by
    refine (completion_cost hH hn hq2).trans ?_
    gcongr
  refine (truncate hH hmH hn hdH.le hq).trans ?_
  refine le_trans ?_ (analytic_cost hx1 (show 0 < (q:ℝ) by positivity)
    (by positivity) (by positivity) hc hxH hHx hpow ha)
  exact add_le_add ((complete_bound hqp hmQ d).trans
    (mul_le_mul_of_nonneg_left hcq (sq_nonneg _))) (by gcongr)

/-- Multiplication by an odd integer permutes the full residues, and also
the odd residues when the modulus is even. -/
lemma perm_sum (S : Finset ℕ) {q u : ℕ} (hc : Nat.Coprime q u)
    (hb : ∀ x ∈ S, x < q) (hi : ∀ x ∈ S, u*x%q ∈ S) (f : ℕ → ℝ) :
    (∑ x ∈ S, f (u*x%q)) = ∑ x ∈ S, f x := by
  let g := fun x => u*x%q
  have he : Set.InjOn g S := by
    intro x hx y hy h
    exact (Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt (hb x hx) (hb y hy)
  have hsur : S.image g = S := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn he).ge
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact hi x hx
  exact (sum_image (f := f) he).symm.trans (by rw [hsur])

lemma low_scale (q u h m n : ℕ) :
    low q (h*u) m (u*n%q) = low q h (u*m%q) n := by
  rw [low_period, low, low, Nat.mod_mul_mod, Nat.mod_mul_mod]
  rw [show m * (u*n+h*u) = u*m*(n+h) by ring, show m*(u*n) = u*m*n by ring]

theorem odd_shift (k h : ℕ) {u : ℕ} (hu : Odd u) :
    complete (2^k) (h*u) = complete (2^k) h := by
  by_cases hk : k = 0
  · simp [hk, complete, energy, pairSum, low, Nat.mod_one]
  let q := 2^k
  have hq : 0 < q := by unfold q; positivity
  have hdiv : 2 ∣ q := dvd_pow_self _ hk
  have hc : Nat.Coprime q u := (Nat.coprime_two_left.mpr hu).pow_left k
  have hb (m : ℕ) (hm : m ∈ odds q) : m < q := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    refine lt_of_le_of_ne (mem_Icc.mp h1).2 ?_
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.odd_iff] at h2
    omega
  have hi (m : ℕ) (hm : m ∈ odds q) : u*m%q ∈ odds q := by
    have he : Odd (u*m%q) := by
      rw [Nat.odd_iff]
      have hmod : u*m%q%2 = (u*m)%2 := (Nat.mod_modEq (u*m) q).of_dvd hdiv
      rw [hmod]
      exact Nat.odd_iff.mp (hu.mul (mem_filter.mp hm).2)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by rw [Nat.odd_iff] at he; omega, (Nat.mod_lt _ hq).le⟩, he⟩
  have eq (m r : ℕ) :
      pairSum (range q) (low q (h*u)) m r =
        pairSum (range q) (low q h) (u*m%q) (u*r%q) := by
    unfold pairSum
    rw [← perm_sum (range q) hc (fun _ => mem_range.mp) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq))]
    simp only [low_scale]
  let F (m r : ℕ) := pairSum (range q) (low q h) m r ^ 2
  change (∑ m ∈ odds q, ∑ r ∈ odds q, pairSum (range q) (low q (h*u)) m r ^ 2) =
    ∑ m ∈ odds q, ∑ r ∈ odds q, F m r
  simp only [eq]
  refine Eq.trans ?_ (perm_sum (odds q) hc hb hi (fun m => ∑ r ∈ odds q, F m r))
  exact sum_congr rfl fun m _ => perm_sum (odds q) hc hb hi (F (u*m%q))

def dyadicEstimate : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ k j : ℕ, ((2^j:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^ε →
      complete (2^k) (2^j) ≤ C * ((2^k:ℕ):ℝ)^(4-ε)

theorem to_full : dyadicEstimate → fullEstimate := by
  rintro ⟨ε, he, C, hc, h⟩
  refine ⟨ε, he, C, hc, ?_⟩
  intro k d hd hdq
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  rw [odd_shift k _ hu]
  have hpos : 0 < u := by by_contra! hn; simp [show u = 0 by omega] at hd
  exact h k j ((show ((2^j:ℕ):ℝ) ≤ (↑(2^j*u:ℕ):ℝ) by
    exact_mod_cast Nat.le_mul_of_pos_right (2^j) hpos).trans hdq)

end DyadicRows
/-! # A power saving for cyclic binary cube averages

The carry recursion is inspired by Konieczny, "Gowers norms for the Thue-Morse
and Rudin-Shapiro sequences", §2, Lemma 2.1, https://arxiv.org/abs/1611.09985.
Here the parameters run independently modulo a power of two. There is no
boundary term. Two specified transitions on blocks of five bits cancel.
-/

namespace BinaryCube
open Finset DyadicRows
open scoped BigOperators

abbrev Pt := ℕ × ℕ × ℕ × ℕ
abbrev Offset := Fin 8 → ℕ

def box (b : ℕ) : Finset Pt := range b ×ˢ range b ×ˢ range b ×ˢ range b

def pack (b : ℕ) (l w : Pt) : Pt :=
  (l.1+b*w.1, l.2.1+b*w.2.1, l.2.2.1+b*w.2.2.1, l.2.2.2+b*w.2.2.2)

def vertices (p : Pt) : Offset :=
  let x := p.1
  let a := p.2.1
  let b := p.2.2.1
  let c := p.2.2.2
  ![x, x+a, x+b, x+a+b, x+c, x+a+c, x+b+c, x+a+b+c]

def T (b n : ℕ) : ℝ := t (n % b)

def signs (b : ℕ) (r : Offset) (p : Pt) : ℝ :=
  ∏ i, T b (vertices p i + r i)

noncomputable def moment (b : ℕ) (r : Offset) : ℝ := 𝔼 p ∈ box b, signs b r p

def carry (l : Pt) (r : Offset) : Offset := fun i => (vertices l i+r i)/32

lemma card_box (b : ℕ) : (box b).card = b^4 := by
  simp only [box, card_product, card_range]
  ring

lemma vertices_pack (l w : Pt) (i : Fin 8) :
    vertices (pack 32 l w) i = vertices l i + 32*vertices w i := by
  fin_cases i <;> simp [vertices, pack] <;> omega

lemma carry_lt {l : Pt} (hl : l ∈ box 32) {r : Offset} (hr : ∀ i, r i < 4) (i : Fin 8) :
    carry l r i < 4 := by
  have h := hr i
  simp only [box, mem_product, mem_range] at hl
  unfold carry
  fin_cases i <;> simp [vertices] at h ⊢ <;> omega

lemma split_sign (k n : ℕ) (b : ℕ) :
    T (2^k*b) n = T (2^k) n * T b (n / 2^k) := by
  unfold T
  rw [sign_split (n%(2^k*b)) k, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]

lemma split_cube (b : ℕ) (r : Offset) (l w : Pt) :
    signs (32*b) r (pack 32 l w) = signs 32 r l * signs b (carry l r) w := by
  unfold signs
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [vertices_pack, show vertices l i + 32*vertices w i + r i =
       vertices l i + r i + 32*vertices w i by omega]
  rw [show (32:ℕ) = 2^5 by decide, split_sign]
  norm_num [Nat.add_mul_div_left, Nat.add_mul_mod_self_left, carry, T, add_comm]

lemma expect_pack (b : ℕ) (f : Pt → ℝ) :
    (𝔼 p ∈ box (32*b), f p) = 𝔼 l ∈ box 32, 𝔼 w ∈ box b, f (pack 32 l w) := by
  let bot : Pt → Pt := fun p => (p.1%32, p.2.1%32, p.2.2.1%32, p.2.2.2%32)
  let top : Pt → Pt := fun p => (p.1/32, p.2.1/32, p.2.2.1/32, p.2.2.2/32)
  symm
  rw [← expect_product' (box 32) (box b)]
  refine expect_bij' (fun p _ => pack 32 p.1 p.2) (fun p _ => (bot p, top p)) ?_ ?_ ?_ ?_ ?_
  · simp only [box, mem_product, mem_range, pack]
    intros
    omega
  · simp only [box, mem_product, mem_range, bot, top]
    intros
    omega
  · rintro ⟨⟨x,a,b,c⟩,⟨y,d,e,g⟩⟩ hp
    simp only [box, mem_product, mem_range] at hp
    simp only [pack, bot, top, Prod.mk.injEq]
    omega
  · rintro ⟨x,a,b,c⟩ _
    simp only [pack, bot, top, Nat.mod_add_div]
  · intros; rfl

lemma recursion (b : ℕ) (r : Offset) :
    moment (32*b) r = 𝔼 l ∈ box 32, signs 32 r l * moment b (carry l r) := by
  unfold moment
  rw [expect_pack]
  refine expect_congr rfl fun l _ => ?_
  simp only [split_cube, mul_expect]

def p₀ : Pt := (0,0,0,0)
def p₁ : Pt := (4,4,4,4)
def unitPt : Pt := (1,1,1,1)

lemma small_vertex (i : Fin 8) : vertices unitPt i ≤ 4 ∧
    vertices p₀ i = 0 ∧ vertices p₁ i = 4*vertices unitPt i := by
  fin_cases i <;> decide

lemma unit_negative : (∏ i, t (vertices unitPt i)) = -1 := by
  simp only [Fin.prod_univ_succ, vertices, unitPt, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [t, Nat.digits_of_two_le_of_pos, Nat.digits_zero]

lemma cancel (r : Offset) (hr : ∀ i, r i < 4) :
    carry p₁ r = carry p₀ r ∧ signs 32 r p₁ = -signs 32 r p₀ := by
  constructor
  · funext i
    have := small_vertex i
    have := hr i
    unfold carry
    omega
  · have h (i : Fin 8) : T 32 (vertices p₁ i + r i) =
        t (vertices unitPt i) * T 32 (vertices p₀ i + r i) := by
      obtain ⟨hi,h0,h1⟩ := small_vertex i
      have := hr i
      unfold T
      rw [h0, zero_add, Nat.mod_eq_of_lt (show vertices p₁ i + r i < 32 by omega),
        Nat.mod_eq_of_lt (show r i < 32 by omega), sign_split (vertices p₁ i + r i) 2,
        show (vertices p₁ i + r i) % 2^2 = r i by omega,
        show (vertices p₁ i + r i) / 2^2 = vertices unitPt i by omega, mul_comm]
    simp only [signs, h, prod_mul_distrib, unit_negative, neg_one_mul]

lemma signs_abs (b : ℕ) (r : Offset) (p : Pt) : |signs b r p| = 1 := by
  simp [signs, T, abs_prod]

noncomputable def rate : ℝ := 1 - 2 / 32^4

lemma contraction {f : Pt → ℝ} {B : ℝ} {W : Finset Pt} (hw : W.card = 32^4)
    (h0 : p₀ ∈ W) (h1 : p₁ ∈ W.erase p₀) (h : ∀ p ∈ W, |f p| ≤ B)
    (hc : f p₁ = -f p₀) : |𝔼 p ∈ W, f p| ≤ rate * B := by
  let S := (W.erase p₀).erase p₁
  have hs : S.card = 32^4 - 2 := by
    unfold S
    rw [card_erase_of_mem h1, card_erase_of_mem h0, hw]
    decide
  have e : ∑ p ∈ W, f p = ∑ p ∈ S, f p := by
    rw [← sum_erase_add _ f h0, ← sum_erase_add _ f h1, hc]
    unfold S
    ring
  have hu : |∑ p ∈ S, f p| ≤ S.card * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := S) (f := fun p => |f p|) (g := fun _ => B)
      fun p hp => h p (mem_of_mem_erase (mem_of_mem_erase hp)))
  rw [expect_eq_sum_div_card, e, hw, abs_div, abs_of_nonneg (show 0 ≤ ((↑(32^4:ℕ)):ℝ) by positivity)]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans ?_
  rw [hs]
  norm_num [rate]
  linarith


lemma contract_moment {k : ℕ} {B : ℝ} (hB : ∀ r : Offset, (∀ i, r i < 4) → |moment k r| ≤ B)
    (r : Offset) (hr : ∀ i, r i < 4) : |moment (32*k) r| ≤ rate * B := by
  rw [recursion]
  refine contraction (card_box _) (by simp [p₀, box]) (by simp [p₀, p₁, box]) ?_ ?_
  · intro p hp
    rw [abs_mul, signs_abs, one_mul]
    exact hB _ (carry_lt hp hr)
  · obtain ⟨he, ho⟩ := cancel r hr
    rw [he, ho, neg_mul]

theorem decay : ∃ γ : ℝ, 0 < γ ∧ ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ r : Offset,
    (∀ i, r i < 4) → |moment (2^k) r| ≤ B * ((2^k:ℕ):ℝ)^(-γ) := by
  have hpos : 0 < rate := by norm_num [rate]
  have hlt : rate < 1 := by norm_num [rate]
  let γ := -Real.logb 32 rate
  have hγ : 0 < γ := neg_pos.mpr (Real.logb_neg (by norm_num) hpos hlt)
  have he : (32:ℝ)^(-γ) = rate := by
    unfold γ
    rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hpos]
  refine ⟨γ,hγ,rate⁻¹, by positivity, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hr
    by_cases hl : 5 ≤ k
    · have hk : 2^k = 32 * 2^(k-5) := by
        calc
          _ = 2^(5+(k-5)) := by rw [Nat.add_sub_of_le hl]
          _ = _ := by rw [pow_add]; norm_num
      rw [hk]
      refine (contract_moment (ih (k-5) (by omega)) r hr).trans ?_
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      norm_num only [Nat.cast_ofNat]
      rw [he]
      exact le_of_eq (by ring)
    · have hm : |moment (2^k) r| ≤ 1 := by
        unfold moment
        refine (abs_expect_le _ _).trans ?_
        refine expect_le ?_ (fun p _ => (signs_abs _ _ p).le)
        rw [← card_pos, card_box]
        positivity
      have hk : ((2^k:ℕ):ℝ) ≤ 32 := by
        exact_mod_cast (show 2^k ≤ 32 from pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ))
          (show k ≤ 5 by omega))
      apply hm.trans
      rw [← div_eq_inv_mul, le_div_iff₀ hpos, one_mul, ← he]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hk (neg_nonpos.mpr hγ.le)

end BinaryCube



/-! # Removing three bounded invariant factors by Cauchy-Schwarz -/

namespace ShiftCS
open Finset
open scoped BigOperators

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

def delta (u : G) (f : G → ℝ) (x : G) := f x * f (x + u)

lemma translate (u : G) (f : G → ℝ) : (𝔼 x, f (x + u)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight u) _ _ fun _ => rfl

lemma avg_sq (f : G → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  let m := 𝔼 x, f x
  have h : 0 ≤ 𝔼 x, ((f x)^2 - f x * (2*m) + m^2) :=
    expect_nonneg fun x _ => by nlinarith [sq_nonneg (f x - m)]
  rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, expect_const univ_nonempty] at h
  dsimp [m] at h
  nlinarith

lemma avg_four (f : G → ℝ) : (𝔼 x, f x)^4 ≤ 𝔼 x, (f x)^4 := by
  simp only [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq f) 2).trans (avg_sq fun x => f x ^ 2)

def Good (v : H →+ G) (g : G → ℝ) : Prop :=
  (∀ x, |g x| ≤ 1) ∧ ∀ x t, g (x + v t) = g x

omit [Fintype G] [Fintype H] in
lemma Good.delta {v : H →+ G} {g : G → ℝ} (h : Good v g) (u : G) :
    Good v (ShiftCS.delta u g) := by
  constructor
  · intro x
    rw [ShiftCS.delta, abs_mul]
    exact mul_le_one₀ (h.1 x) (abs_nonneg _) (h.1 _)
  · intro x t
    rw [ShiftCS.delta, ShiftCS.delta, h.2, add_right_comm x (v t) u, h.2]

lemma average_shift (v : H →+ G) (f : G → ℝ) :
    (𝔼 x, 𝔼 t, f (x + v t)) = 𝔼 x, f x := by
  rw [expect_comm]
  simp only [translate, expect_const univ_nonempty]

lemma step (v : H →+ G) (f g : G → ℝ) (h : Good v g) :
    (𝔼 x, f x * g x)^2 ≤ 𝔼 t, 𝔼 x, delta (v t) f x := by
  let S := fun x => 𝔼 t, f (x + v t)
  have e : (𝔼 x, f x * g x) = 𝔼 x, S x * g x := by
    rw [← average_shift v (fun x => f x * g x)]
    simp only [h.2, S, expect_mul]
  rw [e]
  refine (avg_sq _).trans ?_
  calc
    _ ≤ 𝔼 x, (S x)^2 := expect_le_expect fun x _ => by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.1 _))
    _ = 𝔼 a, 𝔼 b, 𝔼 x, f (x + v a) * f (x + v b) := by
      simp only [S, sq, mul_expect, expect_mul]
      rw [expect_comm]
      refine expect_congr rfl fun a _ => ?_
      refine Eq.trans ?_ (expect_comm univ univ (fun x b => f (x + v a) * f (x + v b)))
      exact expect_congr rfl fun x _ => expect_congr rfl fun b _ => mul_comm _ _
    _ = _ := by
      refine Eq.trans ?_ (expect_const (univ_nonempty (α := H)) _)
      refine expect_congr rfl fun a _ => ?_
      rw [← translate a (fun b => 𝔼 x, f (x + v a) * f (x + v b))]
      refine expect_congr rfl fun b _ => ?_
      simp only [map_add, add_comm (v b) (v a), ← add_assoc]
      exact translate (v a) (delta (v b) f)

omit [Fintype G] in
lemma delta_mul (u : G) (f g : G → ℝ) (x : G) :
    delta u (fun y => f y * g y) x = delta u f x * delta u g x := by
  unfold delta
  ring

lemma two (v w : H →+ G) (f g h : G → ℝ) (hg : Good v g) (hh : Good w h) :
    (𝔼 x, f x * h x * g x)^4 ≤ 𝔼 a, 𝔼 b, 𝔼 x, delta (w b) (delta (v a) f) x := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (step v (fun x => f x * h x) g hg) 2).trans ?_
  refine (avg_sq _).trans (expect_le_expect fun a _ => ?_)
  simp only [delta_mul]
  exact step w _ _ (hh.delta (v a))

lemma three (v w u : H →+ G) (f g h i : G → ℝ) (hg : Good v g) (hh : Good w h)
    (hi : Good u i) : (𝔼 x, f x * i x * h x * g x)^8 ≤
      𝔼 a, 𝔼 b, 𝔼 c, 𝔼 x, delta (u c) (delta (w b) (delta (v a) f)) x := by
  rw [show (8:ℕ) = 2*4 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (step v (fun x => f x * i x * h x) g hg) 4).trans ?_
  refine (avg_four _).trans (expect_le_expect fun a _ => ?_)
  simp only [delta_mul]
  exact two w u _ _ _ (hh.delta (v a)) (hi.delta (v a))

end ShiftCS



/-! # Averaging along the high digits -/

namespace HighBits
open Finset
open scoped BigOperators

variable {Q K : ℕ} [NeZero Q]

lemma avg_val (F : ℕ → ℝ) :
    (𝔼 z : ZMod Q, F z.val) = 𝔼 i ∈ range Q, F i := by
  refine expect_bij' (fun z _ => z.val) (fun i _ => (i : ZMod Q)) ?_ ?_ ?_ ?_ ?_
  · exact fun z _ => mem_range.mpr z.val_lt
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => ZMod.natCast_zmod_val _
  · exact fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h)
  · intros; rfl

lemma avg_mod (hK : K ∣ Q) (F : ℕ → ℝ) :
    (𝔼 z : ZMod Q, F (z.val%K)) = 𝔼 i ∈ range K, F i := by
  have hq : 0 < Q := NeZero.pos _
  have hk := Nat.pos_of_dvd_of_pos hK hq
  rw [avg_val (fun i => F (i%K))]
  obtain ⟨R,hR⟩ := hK
  have hr : 0 < R := Nat.pos_of_mul_pos_left (hR ▸ hq : 0 < K*R)
  rw [hR]
  symm
  calc
    _ = 𝔼 z ∈ range K ×ˢ range R, F z.1 := by
      rw [expect_product]
      simp only [expect_const (nonempty_range_iff.mpr hr.ne')]
    _ = _ := by
      refine expect_bij' (fun p _ => p.1+K*p.2) (fun n _ => (n%K,n/K)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ h
        simp only [mem_product, mem_range] at h
        apply mem_range.mpr
        calc
          _ < K+K*b := Nat.add_lt_add_right h.1 _
          _ = K*(b+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h.2
      · intro n h
        rw [mem_product, mem_range, mem_range, Nat.div_lt_iff_lt_mul hk, mul_comm R K]
        exact ⟨Nat.mod_lt _ hk, mem_range.mp h⟩
      · rintro ⟨a,b⟩ h
        simp only [mem_product, mem_range] at h
        simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hk, Nat.mod_eq_of_lt h.1,
          Nat.div_eq_of_lt h.1, zero_add]
      · intro n _
        exact Nat.mod_add_div _ _
      · rintro ⟨a,b⟩ h
        simp only [mem_product, mem_range] at h
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1]

lemma bad_density (hK : K ∣ Q) :
    (𝔼 z : ZMod Q, if K ∣ z.val then (1:ℝ) else 0) = (K:ℝ)⁻¹ := by
  have hk := Nat.pos_of_dvd_of_pos hK (NeZero.pos Q)
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [avg_mod hK (fun i => if i = 0 then (1:ℝ) else 0)]
  simp [expect_eq_sum_div_card, hk, one_div]


open DyadicRows BinaryCube ShiftCS

def U (K : ℕ) (z : ZMod Q) : ℝ := T K z.val

lemma mod_add (hK : K ∣ Q) (z a : ZMod Q) :
    (z+a).val%K = (z.val%K + a.val%K)%K := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hK, ← Nat.add_mod]

lemma high_digit {w : ℕ} (hQ : Q = 2^w*K) (y z : ZMod Q) :
    t (y + (↑(2^w:ℕ) : ZMod Q) * z).val =
      t (y.val%2^w) * U K (z + ((y.val/2^w:ℕ) : ZMod Q)) := by
  have hK : K ∣ Q := hQ ▸ dvd_mul_left _ _
  have e : y + (↑(2^w:ℕ) : ZMod Q) * z = ↑(y.val+2^w*z.val:ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast, sign_split _ w]
  unfold U T
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hK, ZMod.val_natCast_of_lt
    (lt_of_le_of_lt (Nat.div_le_self y.val (2^w)) y.val_lt),
    Nat.mod_mod_of_dvd _ (show 2^w ∣ Q by rw [hQ]; exact dvd_mul_right _ _),
    Nat.add_mul_mod_self_left]
  have e' (n : ℕ) : n%Q/2^w = n/2^w%K := by rw [hQ, Nat.mod_mul_right_div_self]
  rw [e', Nat.add_mul_div_left _ _ (by positivity), add_comm]

lemma U_cube (hK : K ∣ Q) (z a b c : ZMod Q) :
    delta c (delta b (delta a (U K))) z =
      signs K 0 (z.val%K,a.val%K,b.val%K,c.val%K) := by
  have drop (x y d : ℕ) : ((x+y)%K+d)%K = (x+y+d)%K := Nat.mod_add_mod _ _ _
  simp only [delta, U, signs, Fin.prod_univ_succ, vertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Pi.zero_apply, add_zero, Fin.prod_univ_zero, mul_one, T,
    mod_add hK, drop, Nat.mod_mod]
  simp only [add_assoc, add_comm, add_left_comm]
  ring

lemma U_moment (hK : K ∣ Q) :
    (𝔼 z : ZMod Q, 𝔼 a, 𝔼 b, 𝔼 c, delta c (delta b (delta a (U K))) z) = moment K 0 := by
  simp only [U_cube hK]
  unfold moment BinaryCube.box
  simp only [expect_product]
  rw [avg_mod hK (fun x => 𝔼 a : ZMod Q, 𝔼 b : ZMod Q, 𝔼 c : ZMod Q,
    signs K 0 (x,a.val%K,b.val%K,c.val%K))]
  refine expect_congr rfl fun x _ => ?_
  rw [avg_mod hK (fun a => 𝔼 b : ZMod Q, 𝔼 c : ZMod Q, signs K 0 (x,a,b.val%K,c.val%K))]
  refine expect_congr rfl fun a _ => ?_
  rw [avg_mod hK (fun b => 𝔼 c : ZMod Q, signs K 0 (x,a,b,c.val%K))]
  exact expect_congr rfl fun b _ => avg_mod hK (fun c => signs K 0 (x,a,b,c))


def along (w : ℕ) (y z : ZMod Q) := t (y + (↑(2^w:ℕ) : ZMod Q) * z).val

lemma along_cube {w : ℕ} (hQ : Q = 2^w*K) (y z a b c : ZMod Q) :
    delta c (delta b (delta a (along w y))) z =
      delta c (delta b (delta a (U K))) (z + ((y.val/2^w:ℕ) : ZMod Q)) := by
  have hs : (t (y.val%2^w))^2 = 1 := by rw [← sq_abs, sign_abs, one_pow]
  have hd (p : ZMod Q) : delta a (along w y) p =
      delta a (U K) (p + ((y.val/2^w:ℕ) : ZMod Q)) := by
    unfold delta along
    rw [high_digit hQ, high_digit hQ, mul_mul_mul_comm, ← sq, hs, one_mul,
      add_right_comm p a]
  have he (p : ZMod Q) : delta b (delta a (along w y)) p =
      delta b (delta a (U K)) (p + ((y.val/2^w:ℕ) : ZMod Q)) := by
    conv_lhs => rw [delta, hd, hd, add_right_comm p b]
    rfl
  conv_lhs => rw [delta, he, he, add_right_comm z c]
  rfl

lemma along_moment {w : ℕ} (hQ : Q = 2^w*K) (y : ZMod Q) :
    (𝔼 z : ZMod Q, 𝔼 a, 𝔼 b, 𝔼 c, delta c (delta b (delta a (along w y))) z)
      = moment K 0 := by
  have hK : K ∣ Q := hQ ▸ dvd_mul_left _ _
  simp only [along_cube hQ]
  exact (ShiftCS.translate ((y.val/2^w:ℕ) : ZMod Q)
    (fun z => 𝔼 a, 𝔼 b, 𝔼 c, delta c (delta b (delta a (U K))) z)).trans (U_moment hK)


variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
lemma base_first (F : G → ZMod Q → ZMod Q → ZMod Q → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 x, F x a b c) = 𝔼 x, 𝔼 a, 𝔼 b, 𝔼 c, F x a b c := by
  symm
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun b _ => expect_comm _ _ (fun x c => F x a b c)

def Raises (P : G → ZMod Q) (w : ℕ) (v : ZMod Q →+ G) : Prop :=
  ∀ x z, P (x + v z) = P x + (↑(2^w:ℕ) : ZMod Q)*z

lemma along_bound {w : ℕ} (hQ : Q = 2^w*K) (P : G → ZMod Q) (v u l : ZMod Q →+ G)
    (hv : Raises P w v) (hu : Raises P w u) (hl : Raises P w l)
    (g h i : G → ℝ) (hg : Good v g) (hh : Good u h) (hi : Good l i) :
    (𝔼 x, t (P x).val * i x * h x * g x)^8 ≤ moment K 0 := by
  let f := fun x => t (P x).val
  let F := fun x a b c => delta (l c) (delta (u b) (delta (v a) f)) x
  refine (three v u l f g h i hg hh hi).trans (le_of_eq ?_)
  rw [base_first F, ← average_shift v, ← expect_const (univ_nonempty (α := G)) (moment K 0)]
  refine expect_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (along_moment hQ (P x))
  refine expect_congr rfl fun z _ => expect_congr rfl fun a _ =>
    expect_congr rfl fun b _ => expect_congr rfl fun c _ => ?_
  unfold Raises at hv hu hl
  simp only [F, f, delta, hv, hu, hl, along, mul_add]
  simp only [add_assoc]

end HighBits



/-! # Translations preserving each unwanted factor -/

namespace HighBits
open Finset
open scoped BigOperators

variable {Q k s : ℕ} [NeZero Q]

omit [NeZero Q] in
lemma odd_unit (hQ : Q = 2^k) {u : ℕ} (hu : Odd u) : IsUnit (u : ZMod Q) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  rw [hQ]
  exact ((Nat.coprime_two_left.mpr hu).pow_left k).symm

lemma solve_mult (hQ : Q = 2^k) {n : ZMod Q} (hn : ¬ 2^s ∣ n.val) :
    ∃ b : ZMod Q, n*b = ↑(2^s:ℕ) := by
  have hne : n.val ≠ 0 := by
    rintro e
    exact hn (e ▸ dvd_zero _)
  obtain ⟨j, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hne
  have hj : j ≤ s := by
    by_contra! h
    exact hn (he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 h.le) u)
  have ht : n = (↑(2^j:ℕ):ZMod Q)*↑u := by
    rw [← Nat.cast_mul, ← he, ZMod.natCast_zmod_val]
  refine ⟨(↑u:ZMod Q)⁻¹*↑(2^(s-j):ℕ), ?_⟩
  rw [ht, mul_assoc, ← mul_assoc (↑u:ZMod Q), ZMod.mul_inv_of_unit _ (odd_unit hQ hu),
    one_mul, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hj]

def dir (a b : ZMod Q) : ZMod Q →+ (ZMod Q × ZMod Q) where
  toFun z := (a*z,b*z)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Prod.mk_add_mk]

def phase (L m n : ZMod Q) (x : ZMod Q × ZMod Q) :=
  (m+L*x.1)*(n+L*x.2)

omit [NeZero Q] in
lemma phase_shift {L : ZMod Q} (hL : L^2 = 0) (m n a b z : ZMod Q)
    (x : ZMod Q × ZMod Q) :
    phase L m n (x + dir a b z) = phase L m n x + L*(n*a+m*b)*z := by
  change (m+L*(x.1+a*z))*(n+L*(x.2+b*z)) = _
  unfold phase
  linear_combination (x.1*b*z + x.2*a*z + a*b*z^2)*hL

omit [NeZero Q] in
lemma directions (m n h K : ZMod Q) (hm : IsUnit m)
    (hn : ∃ b : ZMod Q, n*b = K) (hh : ∃ c : ZMod Q, h*c = K) :
    ∃ a b c d : ZMod Q, m*a = K ∧ n*b = K ∧ n*c+m*d = K ∧ (n+h)*c+m*d = 0 := by
  obtain ⟨b,hb⟩ := hn
  obtain ⟨c,hc⟩ := hh
  refine ⟨m⁻¹*K,b,-c,m⁻¹*((n+h)*c),?_,hb,?_,?_⟩ <;>
    rw [← mul_assoc m m⁻¹, ZMod.mul_inv_of_unit _ hm, one_mul]
  · linear_combination hc
  · ring

open DyadicRows BinaryCube ShiftCS

def A (h m n : ZMod Q) : ℝ := t (m*n).val * t (m*(n+h)).val

omit [NeZero Q] in
@[simp] lemma abs_A (h m n : ZMod Q) : |A h m n| = 1 := by
  simp [A, abs_mul]

def weighted (h : ZMod Q) (g j : ZMod Q → ℝ) (x : ZMod Q × ZMod Q) :=
  A h x.1 x.2 * j x.2 * g x.1

def dirPair (L : ZMod Q) : (ZMod Q × ZMod Q) →+ (ZMod Q × ZMod Q) where
  toFun x := (L*x.1,L*x.2)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Prod.mk_add_mk]

lemma local_eighth {w : ℕ} (hQ : Q = 2^w*2^s) (hk : Q = 2^k)
    (L m n h : ZMod Q) (hL : L^2 = 0) (hD : L*↑(2^s:ℕ) = ↑(2^w:ℕ))
    (hm : Odd m.val) (hn : ¬ 2^s ∣ n.val) (hh : ∃ c, h*c = ↑(2^s:ℕ))
    (g j : ZMod Q → ℝ) (hg : ∀ a, |g a| ≤ 1) (hj : ∀ a, |j a| ≤ 1) :
    (𝔼 x, weighted h g j ((m,n) + dirPair L x))^8 ≤ moment (2^s) 0 := by
  have hmu : IsUnit m := by
    simpa only [ZMod.natCast_zmod_val] using (odd_unit hk hm)
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := directions m n h ↑(2^s:ℕ) hmu (solve_mult hk hn) hh
  have rs (a b : ZMod Q) (hab : n*a+m*b = ↑(2^s:ℕ)) :
      Raises (phase L m n) w (dir a b) := by
    intro x z
    rw [phase_shift hL, hab, hD]
  let G := fun x : ZMod Q × ZMod Q => g (m+L*x.1)
  let J := fun x : ZMod Q × ZMod Q => j (n+L*x.2)
  let I := fun x => t (phase L m (n+h) x).val
  have g1 : Good (dir 0 a) G := by
    refine ⟨fun x => hg _, ?_⟩
    intro x z
    change g (m+L*(x.1+0*z)) = _
    simp [G]
  have g2 : Good (dir b 0) J := by
    refine ⟨fun x => hj _, ?_⟩
    intro x z
    change j (n+L*(x.2+0*z)) = _
    simp [J]
  have g3 : Good (dir c d) I := by
    refine ⟨fun x => (sign_abs _).le, ?_⟩
    intro x z
    simp only [I, phase_shift hL, hd, mul_zero, zero_mul, add_zero]
  have he (x : ZMod Q × ZMod Q) : weighted h g j ((m,n) + dirPair L x) =
      t (phase L m n x).val * I x * J x * G x := by
    change t ((m+L*x.1)*(n+L*x.2)).val * t ((m+L*x.1)*(n+L*x.2+h)).val *
      j (n+L*x.2) * g (m+L*x.1) = _
    rw [add_right_comm n _ h]
    rfl
  simp only [he]
  exact along_bound hQ (phase L m n) (dir 0 a) (dir b 0) (dir c d)
    (rs _ _ (by simpa only [mul_zero, zero_add] using ha))
    (rs _ _ (by simpa only [mul_zero, add_zero] using hb))
    (rs _ _ hc) G J I g1 g2 g3

lemma parity {L : ℕ} (hQ : 2 ∣ Q) (hL : 2 ∣ L) (m x : ZMod Q) :
    Odd (m+(L:ZMod Q)*x).val ↔ Odd m.val := by
  have e : m+(L:ZMod Q)*x = ↑(m.val+L*x.val:ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
  rw [Nat.odd_iff, Nat.odd_iff, e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hQ,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hL x.val), add_zero, Nat.mod_mod]

lemma global_mean {w L : ℕ} (hQ : Q = 2^w*2^s) (hk : Q = 2^k)
    (he : 2 ∣ Q) (hL : 2 ∣ L) (hL2 : Q ∣ L^2) (hD : L*2^s = 2^w)
    (h : ZMod Q) (hh : ∃ c, h*c = ↑(2^s:ℕ))
    (g j : ZMod Q → ℝ) (hg : ∀ a, |g a| ≤ 1) (hj : ∀ a, |j a| ≤ 1)
    (hg0 : ∀ a, ¬Odd a.val → g a = 0)
    {R : ℝ} (hR : 0 ≤ R) (hm : moment (2^s) 0 ≤ R^8) :
    (𝔼 m, 𝔼 n, A h m n * j n * g m) ≤ R + ((2^s:ℕ):ℝ)⁻¹ := by
  let F := weighted h g j
  let v := dirPair (L:ZMod Q)
  have hsub (p : ZMod Q × ZMod Q) : (𝔼 x, F (p+v x)) ≤
      R + if 2^s ∣ p.2.val then (1:ℝ) else 0 := by
    rcases p with ⟨m,n⟩
    by_cases hn : 2^s ∣ n.val
    · rw [if_pos hn]
      refine expect_le univ_nonempty fun x _ => ?_
      apply le_trans (le_abs_self _)
      unfold F weighted
      rw [abs_mul, abs_mul, abs_A, one_mul]
      exact (mul_le_one₀ (hj _) (abs_nonneg _) (hg _)).trans (le_add_of_nonneg_left hR)
    rw [if_neg hn, add_zero]
    by_cases ho : Odd m.val
    · have hl : (L:ZMod Q)^2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact hL2
      have hd : (L:ZMod Q)*↑(2^s:ℕ) = ↑(2^w:ℕ) := by rw [← Nat.cast_mul, hD]
      apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hR
      exact (local_eighth hQ hk _ m n h hl hd ho hn hh g j hg hj).trans hm
    · refine expect_le univ_nonempty fun x _ => ?_
      have hz : g (m+↑L*x.1) = 0 := hg0 _ (mt (parity he hL m x.1).mp ho)
      change A h _ _ * j _ * g (m+↑L*x.1) ≤ R
      rw [hz, mul_zero]
      exact hR
  have eq : (𝔼 p, F p) = 𝔼 m, 𝔼 n, A h m n * j n * g m := by
    rw [← univ_product_univ, expect_product]
    rfl
  rw [← eq, ← average_shift v]
  refine (expect_le_expect fun p _ => hsub p).trans (le_of_eq ?_)
  rw [expect_add_distrib, expect_const univ_nonempty, ← univ_product_univ, expect_product]
  simp only [expect_const univ_nonempty, bad_density (show 2^s ∣ Q by rw [hQ]; exact dvd_mul_left _ _)]

end HighBits

/-! # Expanding the complete row energy -/

namespace HighBits
open ShortShifts DyadicRows Finset BinaryCube
open scoped BigOperators
variable {Q : ℕ} [NeZero Q]

omit [NeZero Q] in
lemma odds_range (hQ : 2 ∣ Q) : odds Q = (range Q).filter Odd := by
  ext x
  simp only [odds, mem_filter, mem_Icc, mem_range, Nat.odd_iff]
  omega

lemma A_val (h : ℕ) (m n : ZMod Q) : A ↑h m n = low Q h m.val n.val := by
  have e₁ : m*n = ↑(m.val*n.val:ℕ) := by simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have e₂ : m*(n+↑h) = ↑(m.val*(n.val+h):ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
  unfold A low
  rw [e₁, e₂, ZMod.val_natCast, ZMod.val_natCast, mul_comm]

def MeanBound (Q h : ℕ) [NeZero Q] (R : ℝ) : Prop :=
  ∀ g j : ZMod Q → ℝ, (∀ a, |g a| ≤ 1) → (∀ a, |j a| ≤ 1) →
    (∀ a, ¬Odd a.val → g a = 0) → (𝔼 m, 𝔼 n, A (↑h:ZMod Q) m n * j n * g m) ≤ R

lemma sum_bound {h : ℕ} {R : ℝ} (he : 2 ∣ Q) (H : MeanBound Q h R)
    (g j : ℕ → ℝ) (hg : ∀ a, |g a| ≤ 1) (hj : ∀ a, |j a| ≤ 1) :
    (∑ m ∈ odds Q, ∑ n ∈ range Q, low Q h m n * j n * g m) ≤ (Q:ℝ)^2 * R := by
  let g' := fun a : ZMod Q => if Odd a.val then g a.val else 0
  have hg' (a : ZMod Q) : |g' a| ≤ 1 := by
    unfold g'
    split
    · exact hg _
    · norm_num
  have b := H g' (fun a => j a.val) hg' (fun a => hj _) (fun a ha => if_neg ha)
  let F := fun m n : ℕ => low Q h m n * j n * (if Odd m then g m else 0)
  simp only [A_val, g'] at b
  change (𝔼 m : ZMod Q, 𝔼 n : ZMod Q, F m.val n.val) ≤ R at b
  rw [avg_val (fun m => 𝔼 n : ZMod Q, F m n.val)] at b
  have inner (m : ℕ) : (𝔼 n : ZMod Q, F m n.val) = 𝔼 n ∈ range Q, F m n := avg_val _
  simp only [inner, expect_eq_sum_div_card, card_range, ← sum_div] at b
  have hq : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  rw [div_le_iff₀ hq, div_le_iff₀ hq] at b
  rw [odds_range he, sum_filter, show (Q:ℝ)^2*R = R*Q*Q by ring]
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun m _ => ?_
  by_cases ho : Odd m <;> simp [ho,F]

lemma energy_expand (Q h : ℕ) :
    complete Q h = ∑ r ∈ odds Q, ∑ p ∈ range Q, ∑ m ∈ odds Q, ∑ n ∈ range Q,
      low Q h m n * low Q h r n * (low Q h m p * low Q h r p) := by
  unfold complete energy pairSum
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := range Q)]
  refine sum_congr rfl fun m _ => ?_
  simp only [sq, sum_mul_sum]
  rw [sum_comm]

lemma energy_bound {h : ℕ} {R : ℝ} (he : 2 ∣ Q) (hR : 0 ≤ R) (H : MeanBound Q h R) :
    complete Q h ≤ (Q:ℝ)^4 * R := by
  have hc : (odds Q).card ≤ Q := by
    rw [odds_range he]
    exact (card_filter_le _ _).trans (card_range Q).le
  rw [energy_expand]
  calc
    _ ≤ ∑ _r ∈ odds Q, ∑ _p ∈ range Q, (Q:ℝ)^2 * R := by
      refine sum_le_sum fun r _ => sum_le_sum fun p _ => ?_
      exact sum_bound he H (fun m => low Q h m p * low Q h r p) (low Q h r)
        (fun m => by simp [abs_mul]) (fun n => (abs_low _ _ _ _).le)
    _ = ((odds Q).card:ℝ) * (Q * ((Q:ℝ)^2 * R)) := by simp [nsmul_eq_mul]
    _ ≤ (Q:ℝ) * (Q * ((Q:ℝ)^2 * R)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

end HighBits



/-! # Choosing a common exponent for the shift and the saving -/

namespace HighBits

lemma small_shift {ε : ℝ} (he : ε ≤ 1/4) {k j : ℕ}
    (h : ((2^j:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^ε) : j ≤ k/4 := by
  have hQ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ))
  have b : (((2^j:ℕ):ℝ))^4 ≤ ((2^k:ℕ):ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) h 4).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ ((2^k:ℕ):ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num; linarith)
      _ = _ := Real.rpow_one _
  have t : 2^(j*4) ≤ (2:ℕ)^k := by rw [pow_mul]; exact_mod_cast b
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp t
  omega

lemma shift_scale (k : ℕ) :
    ((2^k:ℕ):ℝ) ≤ 16 * ((2^(k/4):ℕ):ℝ)^4 := by
  have t : 2^k ≤ 16 * ((2:ℕ)^(k/4))^4 := by
    rw [← pow_mul, show (16:ℕ) = 2^4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast t

lemma take_eighth {K B γ ε : ℝ} (hk : 1 ≤ K) (hb : 0 < B)
    (he : 32*ε ≤ γ) : B*K^(-γ) ≤ ((B+1)*K^(-(4*ε)))^8 := by
  rw [mul_pow, ← Real.rpow_mul_natCast (by linarith)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · calc
      B ≤ (B+1)^1 := by rw [pow_one]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  · apply Real.rpow_le_rpow_of_exponent_le hk
    norm_num
    linarith

lemma transfer_power {Q K B ε : ℝ} (hq : 0 < Q) (hk : 1 ≤ K) (hb : 0 < B)
    (he : 0 < ε) (he' : ε ≤ 1/4) (h : Q ≤ 16 * K^4) :
    Q^4 * ((B+1)*K^(-(4*ε)) + K⁻¹) ≤ (B+2) * (16:ℝ)^ε * Q^(4-ε) := by
  have hk' : 0 < K := by linarith
  have a : K⁻¹ ≤ K^(-(4*ε)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have b : K^(-(4*ε)) ≤ (16:ℝ)^ε * Q^(-ε) := by
    have t := Real.rpow_le_rpow_of_nonpos hq h (neg_nonpos.mpr he.le)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hk'.le] at t
    norm_num only [Nat.cast_ofNat] at t
    rw [show (4:ℝ) * -ε = -(4*ε) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16),
      inv_mul_le_iff₀ (by positivity)] at t
    exact t
  calc
    _ ≤ Q^4 * ((B+1)*K^(-(4*ε)) + K^(-(4*ε))) := by gcongr
    _ = Q^4 * (B+2) * K^(-(4*ε)) := by ring
    _ ≤ Q^4 * (B+2) * ((16:ℝ)^ε * Q^(-ε)) := by gcongr
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hq, show (4:ℝ) = ↑(4:ℕ) by norm_num,
        Real.rpow_natCast]
      ring

open ShortShifts DyadicRows BinaryCube

lemma mean_of_cube {k j : ℕ} (hk : k ≠ 0) (hj : j ≤ k/4) {R : ℝ} (hR : 0 ≤ R)
    (hm : moment (2^(k/4)) 0 ≤ R^8) :
    MeanBound (2^k) (2^j) (R + ((2^(k/4):ℕ):ℝ)⁻¹) := by
  let s := k/4
  let w := k-s
  let L := 2^(k-2*s)
  have hq : (2:ℕ)^k = 2^w*2^s := by
    rw [← pow_add, show w+s = k by unfold w s; omega]
  have hd : L*2^s = 2^w := by
    unfold L
    rw [← pow_add, show k-2*s+s = w by unfold w s; omega]
  have hl : 2^k ∣ L^2 := by
    unfold L
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by unfold s; omega)
  have hh : ∃ c : ZMod (2^k), ↑(2^j:ℕ)*c = ↑(2^s:ℕ) := by
    obtain ⟨c,hc⟩ := pow_dvd_pow (2:ℕ) hj
    refine ⟨↑c, ?_⟩
    rw [← Nat.cast_mul, ← hc]
  intro g f hg hf hg0
  exact global_mean hq rfl (dvd_pow_self _ hk)
    (dvd_pow_self _ (by unfold s; omega : k - 2*s ≠ 0)) hl hd _ hh g f hg hf hg0 hR hm

theorem dyadic : DyadicRows.dyadicEstimate := by
  obtain ⟨γ,hγ,B,hB,hd⟩ := BinaryCube.decay
  let ε := min (1/4) (γ/32)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/4 := min_le_left _ _
  have hγ' : 32*ε ≤ γ := by linarith [show ε ≤ γ/32 from min_le_right _ _]
  refine ⟨ε,he,(B+2) * (16:ℝ)^ε, by positivity, ?_⟩
  intro k j hj
  by_cases hk : k = 0
  · subst k
    have ho : odds 1 = {1} := by simp [odds]
    have h1 : (1:ℝ) ≤ 16^ε := Real.one_le_rpow (by norm_num) he.le
    simp only [pow_zero, ho, complete, energy, Finset.sum_singleton,
      pairSum, Finset.sum_range_one, low, Nat.mod_one, t, Nat.digits_zero, List.sum_nil,
      one_pow, Nat.cast_one, Real.one_rpow, mul_one]
    nlinarith
  let K := (↑(2^(k/4):ℕ) : ℝ)
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ))
  let R := (B+1)*K^(-(4*ε))
  have hR : 0 ≤ R := by unfold R; positivity
  have hm : moment (2^(k/4)) 0 ≤ R^8 := by
    refine (le_abs_self _).trans ((hd _ 0 ?_).trans (take_eighth hK hB hγ'))
    intro i
    change (0:ℕ) < 4
    decide
  have h := mean_of_cube hk (small_shift he' hj) hR hm
  exact (energy_bound (dvd_pow_self _ hk) (by positivity) h).trans
    (transfer_power (by positivity) hK hB he he' (shift_scale k))

end HighBits

theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R1_H1_R1.H2 :=
  Hyperbola.typeII_of_four_signs
    (ShortShifts.sufficient (DyadicRows.to_short (DyadicRows.to_full HighBits.dyadic)))
