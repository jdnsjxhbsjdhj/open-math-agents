import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1_H2_R1

/-- A first moment estimate for the greedy sequence. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, A 0 = 1 → StrictMono A →
    (∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) → ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i) →
    ∀ D : ℕ, 1 ≤ D → ∃ N : ℕ, ∀ n ≥ N,
      |2 * (∑ i ∈ Finset.range n, (A i : ℝ)) -
        (n : ℝ)^2 * (Real.log n / Real.log (Real.log n))| * D ≤
        (n : ℝ)^2 * (Real.log n / Real.log (Real.log n))

/-- Uniform slow variation of log / log-log over a factor of two. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ N : ℕ, ∀ k ≥ N, 0 < Real.log (Real.log k) ∧
    ∀ n : ℕ, k ≤ 2*n → n ≤ 2*k →
      |Real.log n / Real.log (Real.log n) * Real.log (Real.log k) - Real.log k| * D ≤
        Real.log k

lemma transfer (s x l t y d : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hs : |s - x*l| * d ≤ x*l) (hl : |l*t-y| * d ≤ y) :
    |s*t - x*y| * d ≤ 3*x*y := by
  have hlt : l*t ≤ 2*y := by
    linarith [le_abs_self (l*t-y), mul_le_mul_of_nonneg_left hd (abs_nonneg (l*t-y))]
  rw [show s*t-x*y = (s-x*l)*t + x*(l*t-y) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by linarith : 0 ≤ d))
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hx]
  linarith only [mul_le_mul_of_nonneg_right hs ht, mul_le_mul_of_nonneg_left hl hx,
    mul_le_mul_of_nonneg_left hlt hx]

lemma block (A : ℕ → ℕ) (a d : ℕ) :
    (∑ i ∈ Finset.range (a+d), (A i : ℝ)) =
    (∑ i ∈ Finset.range a, (A i : ℝ)) + ∑ i ∈ Finset.range d, (A (a+i) : ℝ) :=
  Finset.sum_range_add _ _ _

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H2 := by
  intro h1 h2 A ha hm hg M hM
  let D := 128*M^2
  have hd : 1 ≤ D := by unfold D; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨N, hN⟩ := h1 A ha hm hg D hd
  obtain ⟨B, hB⟩ := h2 D hd
  refine ⟨2*N+B+4*M, ?_⟩
  intro k hk
  obtain ⟨ht, hl⟩ := hB k (by omega)
  let d := k / (2*M)
  have he : d*(2*M) ≤ k := Nat.div_mul_le_self _ _
  have hf : k < (d+1)*(2*M) := Nat.lt_mul_div_succ k (by omega : 0 < 2*M) |>.trans_le (by unfold d; exact le_of_eq (Nat.mul_comm _ _))
  have hw : 2*d ≤ k := by nlinarith
  have hp : 0 < d := by nlinarith
  let S := fun n : ℕ => ∑ i ∈ Finset.range n, (A i : ℝ)
  let t := Real.log (Real.log k)
  let y := Real.log k
  have hy : 0 ≤ y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have est (n : ℕ) (hn : k ≤ 2*n) (hn' : n ≤ 2*k) :
      |2*S n*t - (n : ℝ)^2*y| * D ≤ 12*(k : ℝ)^2*y := by
    have h := transfer _ _ _ _ _ _ (by exact_mod_cast hd : (1:ℝ) ≤ D) ht.le
      (sq_nonneg (n : ℝ)) (hN n (by omega)) (hl n hn hn')
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hy
    have hn'' : (n : ℝ) ≤ 2*k := by exact_mod_cast hn'
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ n) (by positivity : (0:ℝ) ≤ 2*k) |>.mpr hn'']
  have up : (d : ℝ)*A k ≤ S (k+d) - S k := by
    unfold S
    rw [block, add_sub_cancel_left]
    calc
      _ = ∑ _i ∈ Finset.range d, (A k : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by exact_mod_cast hm.monotone (Nat.le_add_right k i)
  have lo : S k - S (k-d) ≤ (d : ℝ)*A k := by
    have hb := block A (k-d) d
    rw [Nat.sub_add_cancel (by omega : d ≤ k)] at hb
    change S k = S (k-d) + _ at hb
    rw [hb, add_sub_cancel_left]
    calc
      _ ≤ ∑ _i ∈ Finset.range d, (A k : ℝ) := Finset.sum_le_sum fun i hi => by
        have hi' := Finset.mem_range.mp hi
        exact_mod_cast hm.monotone (show k-d+i ≤ k by omega)
      _ = _ := by simp
  have bounds (n : ℕ) (hn : k ≤ 2*n) (hn' : n ≤ 2*k) :=
    abs_le.mp (show |(2*S n*t - (n : ℝ)^2*y) * D| ≤ 12*(k : ℝ)^2*y by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
      exact est n hn hn')
  have b := bounds k (by omega) (by omega)
  have u := bounds (k+d) (by omega) (by omega)
  have v := bounds (k-d) (by omega) (by omega)
  simp only [Nat.cast_add] at u
  simp only [Nat.cast_sub (by omega : d ≤ k)] at v
  have htD : 0 ≤ t * D := mul_nonneg ht.le (by positivity)
  have err : |(A k : ℝ)*t - k*y| * (2*d*D) ≤
      ((D : ℝ)*d^2 + 24*(k : ℝ)^2)*y := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*d*D), ← abs_mul]
    apply abs_le.mpr
    constructor
    · linarith only [b.1, v.2, mul_le_mul_of_nonneg_right lo htD]
    · linarith only [b.1, u.2, mul_le_mul_of_nonneg_right up htD]
  have e : (d : ℝ)*(2*M) ≤ k := by exact_mod_cast he
  have g : (k : ℝ) ≤ 4*d*M := by
    exact_mod_cast (show k ≤ 4*d*M by nlinarith)
  have size : ((D : ℝ)*d^2 + 24*(k : ℝ)^2)*M ≤ k*(2*d*(D : ℝ)) := by
    unfold D
    push_cast
    linarith only [(by positivity : (0:ℝ) ≤ (k:ℝ)*d*M^2), mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ (d:ℝ)*M^2),
      mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (k:ℝ)*M)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2*d*D)
  change |(A k : ℝ)*t - k*y| * M * _ ≤ (k : ℝ)*y * _
  linarith only [mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right size hy]

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1_H2_R1
