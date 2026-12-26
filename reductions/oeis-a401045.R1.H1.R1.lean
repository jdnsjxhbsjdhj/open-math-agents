import OMAReductions.R_oeis_a401045_R1

-- Reduction oeis-a401045.R1.H1.R1 of step oeis-a401045.R1.H1
-- Credit: @MonMothma1ABY

/-!
For B = t⁴ write each von Mangoldt function using divisors with weight
μ(d)(log t - log d). The full product detects exactly the required pairs.
For d,e ≤ t the contribution can be evaluated using complete periods de,
with a total endpoint error at most t⁶ on an interval of size about t¹².
The two unproved inputs are a lower bound for the local sum and a one-sided
cancellation estimate for the complementary pairs, including mixed pairs.
Only the second input involves large divisors of actual quadratic values.
-/

namespace OMA.R_oeis_a401045_R1_H1_R1

open Finset ArithmeticFunction

/-- Eventual lower bound involving only small moduli and complete periods. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let w := fun d : ℕ => (moebius d : ℝ) * (Real.log t - Real.log d)
    let f := fun (p : ℕ × ℕ) (i : ℕ) =>
      if Nat.ModEq p.1 3 (50*i^2) ∧ p.2 ∣ 50*i^2+3 then (1:ℝ) else 0
    1 ≤ ∑ p ∈ Icc 1 t ×ˢ Icc 1 t, w p.1 * w p.2 *
      ((∑ j ∈ range (p.1*p.2), f p j) / (↑(p.1*p.2) : ℝ))

/-- The signed contribution from pairs with a large divisor is at least
minus half the interval length for arbitrarily large cutoffs. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ t : ℕ, L < t ∧
    let w := fun d : ℕ => (moebius d : ℝ) * (Real.log t - Real.log d)
    let I := Icc (t^4) ((t^4)^3)
    (-(I.card : ℝ) / 2) ≤
      ∑ u ∈ I, ∑ p ∈ (50*u^2-3).divisors ×ˢ (50*u^2+3).divisors
        with ¬(p.1 ≤ t ∧ p.2 ≤ t), w p.1 * w p.2


/-- The free constant log t disappears in the complete divisor sum. -/
lemma complete_weight (t n : ℕ) (hn : 1 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * (Real.log t - Real.log d)) =
      vonMangoldt n := by
  have zero : (∑ d ∈ n.divisors, (moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hn.ne']
    simp
  have h := sum_moebius_mul_log_eq (n := n)
  simp only [log_apply] at h
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, zero, h]
  ring

lemma short_weight (t d : ℕ) (hd : d ∈ Icc 1 t) :
    |(moebius d : ℝ) * (Real.log t - Real.log d)| ≤ t := by
  obtain ⟨hd1, hdt⟩ := mem_Icc.mp hd
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h2 : (d : ℝ) ≤ t := by exact_mod_cast hdt
  have hμ : |(moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n := d))
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < d) h2
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)]
  calc
    _ ≤ 1 * (Real.log t - Real.log d) :=
      mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hlog)
    _ ≤ t := by linarith [Real.log_nonneg h1, Real.log_le_self (Nat.cast_nonneg t)]

/-- Work modulo d even at residue zero, where natural subtraction would truncate. -/
lemma roots_period (d e i : ℕ) :
    (Nat.ModEq d 3 (50*(i+d*e)^2) ∧ e ∣ 50*(i+d*e)^2+3) ↔
    (Nat.ModEq d 3 (50*i^2) ∧ e ∣ 50*i^2+3) := by
  have hd : Nat.ModEq d i (i+d*e) :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have he : Nat.ModEq e i (i+d*e) :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have h := (hd.pow 2).mul_left 50
  have k := ((he.pow 2).mul_left 50).add_right 3
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨a,b⟩ => ⟨a.trans h.symm, k.trans b⟩,
    fun ⟨a,b⟩ => ⟨a.trans h, k.symm.trans b⟩⟩


/-- A clean split on pairs of divisors. Long pairs include both mixed ranges. -/
lemma split_weights (w : ℕ → ℝ) (t u : ℕ) (hu : 1 ≤ u) :
    (∑ p ∈ Icc 1 t ×ˢ Icc 1 t, w p.1 * w p.2 *
      (if Nat.ModEq p.1 3 (50*u^2) ∧ p.2 ∣ 50*u^2+3 then (1:ℝ) else 0)) +
    (∑ p ∈ (50*u^2-3).divisors ×ˢ (50*u^2+3).divisors
        with ¬(p.1 ≤ t ∧ p.2 ≤ t), w p.1 * w p.2) =
    (∑ d ∈ (50*u^2-3).divisors, w d) * (∑ e ∈ (50*u^2+3).divisors, w e) := by
  have h : 3 < 50*u^2 := by nlinarith
  have heq :
      ((Icc 1 t ×ˢ Icc 1 t).filter fun p : ℕ × ℕ =>
        Nat.ModEq p.1 3 (50*u^2) ∧ p.2 ∣ 50*u^2+3) =
      (((50*u^2-3).divisors ×ˢ (50*u^2+3).divisors).filter fun p =>
        p.1 ≤ t ∧ p.2 ≤ t) := by
    ext ⟨d,e⟩
    simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisors, Nat.modEq_iff_dvd' h.le]
    constructor
    · rintro ⟨⟨⟨_, hd⟩, ⟨_, he⟩⟩, hd', he'⟩
      exact ⟨⟨⟨hd', by omega⟩, ⟨he', by omega⟩⟩, hd, he⟩
    · rintro ⟨⟨⟨hd', hn⟩, ⟨he', hm⟩⟩, hd, he⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd' (by omega), hd⟩,
        ⟨Nat.pos_of_dvd_of_pos he' (by omega), he⟩⟩, hd', he'⟩
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, heq, sum_filter_add_sum_filter_not, sum_product, sum_mul_sum]

/-- Removing a full period preserves the error from the periodic mean. -/
lemma period_error (f : ℕ → ℝ) (q B : ℕ) (hq : 0 < q)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hp : ∀ i, f (i + q) = f i) :
    |(∑ i ∈ Icc B (B^3), f i) - ((Icc B (B^3)).card : ℝ) *
      ((∑ i ∈ range q, f i) / (q : ℝ))| ≤ (q : ℝ) := by
  have block (s : ℕ) : ∑ i ∈ range q, f (s + i) = ∑ i ∈ range q, f i := by
    have h := sum_range_add f s q
    rw [Nat.add_comm s q, sum_range_add f q s] at h
    simp_rw [show ∀ i : ℕ, f (q + i) = f i from fun i => (congrArg f (Nat.add_comm q i)).trans (hp i)] at h
    linarith
  have bounds (s m : ℕ) : 0 ≤ ∑ i ∈ range m, f (s + i) ∧
      ∑ i ∈ range m, f (s + i) ≤ (m : ℝ) := by
    refine ⟨sum_nonneg fun i _ => (hf _).1, ?_⟩
    calc
      _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => (hf _).2
      _ = (m : ℝ) := by simp
  let μ := (∑ i ∈ range q, f i) / (q : ℝ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hμ : (q : ℝ) * μ = ∑ i ∈ range q, f i := by
    unfold μ
    field_simp
  have hmub : 0 ≤ μ ∧ μ ≤ 1 := by
    have h := bounds 0 q
    rw [block 0] at h
    exact ⟨div_nonneg h.1 hq'.le, (div_le_one hq').mpr h.2⟩
  have err (m : ℕ) : |(∑ i ∈ range m, f (B + i)) - (m : ℝ) * μ| ≤ (q : ℝ) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < q
      · have h := bounds B m
        have hmq : (m : ℝ) < (q : ℝ) := by exact_mod_cast hm
        have h0 := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hmub.1
        have h1 := mul_le_mul_of_nonneg_left hmub.2 (Nat.cast_nonneg m)
        rw [abs_le]
        constructor <;> linarith
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hm)
        have h := ih r (by omega)
        rw [hr, sum_range_add, Nat.cast_add]
        simp_rw [← add_assoc B r]
        rw [block, add_mul, hμ, add_sub_add_right_eq_sub]
        exact h
  have hI : Icc B (B^3) = Ico B (B^3 + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [Nat.card_Icc, hI, sum_Ico_eq_sum_range]
  exact err _



/-- Summing the discrepancy over the t² pairs costs at most t⁶. -/
lemma short_error (t B : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Icc 1 t, |w d| ≤ (t:ℝ))
    (f : ℕ × ℕ → ℕ → ℝ) (hf : ∀ p i, 0 ≤ f p i ∧ f p i ≤ 1)
    (hp : ∀ p i, f p (i + p.1*p.2) = f p i) :
    let s := Icc 1 t ×ˢ Icc 1 t
    let I := Icc B (B^3)
    |(∑ i ∈ I, ∑ p ∈ s, w p.1 * w p.2 * f p i) -
      (I.card : ℝ) * (∑ p ∈ s, w p.1 * w p.2 *
        ((∑ j ∈ range (p.1*p.2), f p j) / (↑(p.1*p.2) : ℝ)))| ≤ (t:ℝ)^6 := by
  intro s I
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, (t:ℝ)^4 := by
      refine sum_le_sum fun p hmem => ?_
      obtain ⟨hd,he⟩ := mem_product.mp hmem
      have hq := Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
      have hde : (↑(p.1*p.2) : ℝ) ≤ (t:ℝ)*t := by
        exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hd).2 (mem_Icc.mp he).2
      rw [← mul_sum, mul_left_comm (I.card : ℝ), ← mul_sub, abs_mul, abs_mul]
      have h1 := mul_le_mul (hw _ hd) (hw _ he) (abs_nonneg _) (Nat.cast_nonneg _)
      have h2 := (period_error (f p) (p.1*p.2) B hq (hf p) (hp p)).trans hde
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [s, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
      ring

/-- The interval has length comparable to t^12, so the endpoint loss is harmless. -/
lemma absorb (t : ℕ) (ht : 100000 ≤ t) :
    (t:ℝ)^12 / 1000 + (t:ℝ)^6 ≤ ((Icc (t^4) ((t^4)^3)).card : ℝ) / 2 := by
  have ht1 : (100000 : ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have h64 : (t:ℝ)^4 ≤ (t:ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have h6 : (10:ℝ) ≤ (t:ℝ)^6 := by
    have : (2:ℝ)^6 ≤ (t:ℝ)^6 := by gcongr; linarith
    linarith
  have hN : (t:ℝ)^12 + 1 ≤ ((Icc (t^4) ((t^4)^3)).card : ℝ) + (t:ℝ)^4 := by
    rw [Nat.card_Icc]
    exact_mod_cast (by rw [show t^12 = (t^4)^3 by ring]; omega :
      t^12 + 1 ≤ (t^4)^3 + 1 - t^4 + t^4)
  linarith only [h64, hN, mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ (t:ℝ)^6 by positivity)]

lemma transfer (t : ℕ) (ht : 100000 ≤ t)
    (h : (t : ℝ)^12 / 1000 ≤ ∑ u ∈ Icc (t^4) ((t^4)^3),
      vonMangoldt (50*u^2-3) * vonMangoldt (50*u^2+3)) :
    24*(t^4)^2 < ((Icc (t^4) ((t^4)^3)).filter fun u ↦
      IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)).card := by
  have ht' : (100000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpos : 0 < t := by omega
  have hr : 0 < (t : ℝ) := by positivity
  have bound {n : ℕ} (hp : IsPrimePow n) (hn : n ≤ 53*t^24) :
      vonMangoldt n ≤ 77*(t : ℝ) := by
    calc
      _ ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      _ ≤ Real.log (53*(t : ℝ)^24) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
      _ ≤ 77*(t : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hr.ne'), Real.log_pow]
        norm_num
        linarith only [ht', Real.log_le_self hr.le, Real.log_le_self (show (0 : ℝ) ≤ 53 by norm_num)]
  let I := Icc (t^4) ((t^4)^3)
  let P := fun u : ℕ ↦ IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)
  let f := fun u : ℕ ↦ vonMangoldt (50*u^2-3) * vonMangoldt (50*u^2+3)
  by_contra! hc
  apply lt_irrefl ((t : ℝ)^12 / 1000)
  calc
    _ ≤ ∑ u ∈ I, f u := h
    _ = ∑ u ∈ I.filter P, f u := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro u hu hnu
      have hn : ¬ P u := fun hp ↦ hnu (mem_filter.mpr ⟨hu, hp⟩)
      simp only [f, mul_eq_zero, vonMangoldt_eq_zero_iff]
      exact not_and_or.mp hn
    _ ≤ ∑ _u ∈ I.filter P, (77*(t : ℝ))^2 := by
      refine sum_le_sum fun u hu ↦ ?_
      obtain ⟨hi, hp⟩ := mem_filter.mp hu
      have hu2 : u^2 ≤ t^24 := by
        calc
          _ ≤ ((t^4)^3)^2 := Nat.pow_le_pow_left (mem_Icc.mp hi).2 _
          _ = _ := by ring
      have ht24 : 0 < t^24 := pow_pos hpos _
      rw [sq]
      exact mul_le_mul (bound hp.1 (by omega)) (bound hp.2 (by omega))
        vonMangoldt_nonneg (by positivity)
    _ = ((I.filter P).card : ℝ) * (77*(t : ℝ))^2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ 24*((t : ℝ)^4)^2 * (77*(t : ℝ))^2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ < (t : ℝ)^12 / 1000 := by
      have ht2 : (100000 : ℝ)^2 ≤ (t : ℝ)^2 := by gcongr
      have hbig : (24 : ℝ)*77^2 < (t : ℝ)^2 / 1000 := by linarith only [ht2]
      calc
        _ = (24 : ℝ)*77^2 * (t : ℝ)^10 := by ring
        _ < (t : ℝ)^2 / 1000 * (t : ℝ)^10 :=
          mul_lt_mul_of_pos_right hbig (pow_pos hr 10)
        _ = _ := by ring


theorem main : H1 → H2 → OMA.R_oeis_a401045_R1.H1 := by
  rintro ⟨T, hlocal⟩ htail M
  obtain ⟨t, ht, hlong⟩ := htail (max 100000 (max T M))
  have ht' : 100000 ≤ t := by omega
  have htpos : 0 < t := by omega
  have ht4 : t ≤ t^4 := Nat.le_self_pow (by decide) t
  refine ⟨t^4, by omega, transfer t ht' ?_⟩
  let w := fun d : ℕ => (moebius d : ℝ) * (Real.log t - Real.log d)
  let f := fun (p : ℕ × ℕ) (i : ℕ) =>
    if Nat.ModEq p.1 3 (50*i^2) ∧ p.2 ∣ 50*i^2+3 then (1:ℝ) else 0
  let I := Icc (t^4) ((t^4)^3)
  let S := Icc 1 t ×ˢ Icc 1 t
  let A := ∑ p ∈ S, w p.1 * w p.2 *
    ((∑ j ∈ range (p.1*p.2), f p j) / (↑(p.1*p.2) : ℝ))
  let small := fun u : ℕ => ∑ p ∈ S, w p.1 * w p.2 * f p u
  let large := fun u : ℕ =>
    ∑ p ∈ (50*u^2-3).divisors ×ˢ (50*u^2+3).divisors
      with ¬(p.1 ≤ t ∧ p.2 ≤ t), w p.1 * w p.2
  have hA : 1 ≤ A := hlocal t (by omega)
  have hm : (I.card : ℝ) * 1 ≤ (I.card : ℝ) * A :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have he : |(∑ u ∈ I, small u) - (I.card : ℝ) * A| ≤ (t:ℝ)^6 := by
    apply short_error t (t^4) w (short_weight t) f
    · intro p i
      unfold f
      split <;> norm_num
    · intro p i
      simp only [f, roots_period]
  change -(I.card : ℝ) / 2 ≤ ∑ u ∈ I, large u at hlong
  calc
    _ ≤ (∑ u ∈ I, small u) + ∑ u ∈ I, large u := by
      linarith only [hm, (abs_le.mp he).1, hlong,
        show (t:ℝ)^12 / 1000 + (t:ℝ)^6 ≤ (I.card : ℝ) / 2 from absorb t ht']
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u hu => ?_
      have hlow := (mem_Icc.mp hu).1
      have hu1 : 1 ≤ u := by omega
      have hsq : 4 < 50*u^2 := by nlinarith
      exact (split_weights w t u hu1).trans
        (congrArg₂ (· * ·) (complete_weight t _ (by omega : 1 < 50*u^2-3))
          (complete_weight t _ (by omega : 1 < 50*u^2+3)))


end OMA.R_oeis_a401045_R1_H1_R1

