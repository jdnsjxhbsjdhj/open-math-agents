import OMAReductions.R_oeis_a020735_R2_H2_R1_H2_R1

-- Reduction oeis-a020735.R2.H2.R1.H2.R1.H2.R1 of step oeis-a020735.R2.H2.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a020735_R2_H2_R1_H2_R1_H2_R1

/-
A finite cutoff via the split primes below 2^12. For p at least 4096,
(e+1) ≤ p^(e/12). For p at least 13, the ratio (e+1)/p^(e/12)
decreases after e=5. The prime 5 never divides 4(n+b²)+1 in this branch.
The local loss factors are averaged over b instead of using their product.
-/

/-- Jacobi's two-square formula bounds twice this count by one plus
the product of (e+1) at split primes. The one covers the axis. -/
def H1 : Prop :=
  let W := fun q : ℕ => ∏ p ∈ (Finset.range 4096).filter
      (fun p => 13 ≤ p ∧ p % 4 = 1 ∧ p.Prime ∧ p ∣ q),
      (⨆ e : Fin 6, ((e.val : ℝ) + 1) / (p : ℝ) ^ ((e.val : ℝ) / 12))
  ∀ x L : ℕ, ¬ 5 ∣ 4*x+1 → ∀ z : ℝ, 0 ≤ z → (4:ℝ)*x+1 ≤ z^12 →
    2 * ({m : ℕ | m ≤ L ∧ ∃ a : ℕ, m^2 + m + a^2 = x}.ncard : ℝ) ≤
      z * W (4*x+1) + 1

/-- Expand the weights into squarefree divisors. There are at most two
roots per prime, so the slope and intercept are bounded by the products
of 1+2(C_p−1)/p and 2C_p−1 respectively. -/
def H2 : Prop :=
  let W := fun q : ℕ => ∏ p ∈ (Finset.range 4096).filter
      (fun p => 13 ≤ p ∧ p % 4 = 1 ∧ p.Prime ∧ p ∣ q),
      (⨆ e : Fin 6, ((e.val : ℝ) + 1) / (p : ℝ) ^ ((e.val : ℝ) / 12))
  ∀ n w : ℕ, (∑ b ∈ Finset.range w, W (4*(n+b^2)+1)) ≤ 7/4 * (w:ℝ) + 4*10^21

/-- The outstanding bounded region. -/
def H3 : Prop :=
  ∀ n : ℕ, 10004 < n → n % 2 = 1 → 2 < n % 5 → n < 10^90 →
    let s := {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < n.sqrt.sqrt / 6 ∧
      m^2 + m + a^2 = n + b^2}
    (4 * s.ncard)^3 ≤ n

lemma project (n w : ℕ) :
    {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < w ∧ m^2 + m + a^2 = n + b^2}.ncard ≤
    ∑ b ∈ Finset.range w, {m : ℕ | m ≤ n ∧ ∃ a : ℕ, m^2 + m + a^2 = n + b^2}.ncard := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ]
    have eq : {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < w+1 ∧ m^2 + m + a^2 = n + b^2} =
        {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < w ∧ m^2 + m + a^2 = n + b^2} ∪
        {m : ℕ | m ≤ n ∧ ∃ a : ℕ, m^2 + m + a^2 = n + w^2} := by
      ext m
      simp only [Set.mem_ofPred_eq,Set.mem_union]
      constructor
      · rintro ⟨hm,a,b,hb,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb'|rfl
        · exact Or.inl ⟨hm,a,b,hb',h⟩
        · exact Or.inr ⟨hm,a,h⟩
      · rintro (⟨hm,a,b,hb,h⟩|⟨hm,a,h⟩)
        · exact ⟨hm,a,b,by omega,h⟩
        · exact ⟨hm,a,w,by omega,h⟩
    rw [eq]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ih _)

lemma five (n b : ℕ) (h : 2 < n % 5) : ¬ 5 ∣ 4*(n+b^2)+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.add_mod n,Nat.pow_mod b]
  have hb := Nat.mod_lt b (by decide : 0 < 5)
  have hn := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases n % 5 <;> interval_cases b % 5 <;> decide

lemma scale (n : ℕ) (hn : 10^90 ≤ n) (y : ℝ) (hy : 0 ≤ y) (he : y^12 = n) :
    6 * (↑(n.sqrt.sqrt / 6) : ℝ) ≤ y^3 ∧ 3*10^22 ≤ y^3 := by
  have bound : (6 * (n.sqrt.sqrt / 6))^4 ≤ n := by
    have h : 6 * (n.sqrt.sqrt / 6) ≤ n.sqrt.sqrt := by omega
    refine (Nat.pow_le_pow_left h 4).trans ?_
    rw [show 4 = 2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)
  constructor
  · by_contra! h
    have q := pow_lt_pow_left₀ h (by positivity) (show (4:ℕ) ≠ 0 by decide)
    rw [← pow_mul,show 3*4=12 by decide,he] at q
    exact (not_lt.mpr (by exact_mod_cast bound)) q
  · by_contra! h
    have q := pow_lt_pow_left₀ h (by positivity) (show (4:ℕ) ≠ 0 by decide)
    rw [← pow_mul,show 3*4=12 by decide,he] at q
    have big : (10:ℝ)^90 ≤ n := by exact_mod_cast hn
    norm_num at q big
    linarith

lemma circle_scale (n b : ℕ) (hn : 10004 < n) (hb : b < n.sqrt.sqrt / 6)
    (y : ℝ) (he : y^12 = n) : (4:ℝ)*↑(n+b^2)+1 ≤ (23/20*y)^12 := by
  have hs : (6*b)^2 ≤ n :=
    (Nat.pow_le_pow_left (by omega : 6*b ≤ n.sqrt.sqrt) 2).trans
      ((Nat.sqrt_le' n.sqrt).trans (Nat.sqrt_le_self n))
  have small : 4*(n+b^2)+1 ≤ 5*n := by nlinarith
  have small' : (4:ℝ)*↑(n+b^2)+1 ≤ 5*n := by exact_mod_cast small
  rw [mul_pow,he]
  linarith [show (0:ℝ) ≤ n by positivity]

lemma combine (u y w : ℝ) (hy : 0 ≤ y) (hw : 6*w ≤ y^3) (hl : 3*10^22 ≤ y^3)
    (hu : 2*u ≤ 23/20*y*(7/4*w+4*10^21)+w) : 4*u ≤ y^4 := by
  have high : 100 ≤ y := by
    by_contra! h
    have := pow_lt_pow_left₀ h hy (show (3:ℕ) ≠ 0 by decide)
    linarith
  linarith [mul_le_mul_of_nonneg_left hw hy,mul_le_mul_of_nonneg_left hl hy,
    mul_le_mul_of_nonneg_right high (show 0 ≤ y^3 by positivity)]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a020735_R2_H2_R1_H2_R1.H2 := by
  intro single avg small n hn ho h5
  by_cases hn' : n < 10^90
  · exact small n hn ho h5 hn'
  let w := n.sqrt.sqrt / 6
  let s := {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < w ∧ m^2 + m + a^2 = n + b^2}
  let C := fun b : ℕ => {m : ℕ | m ≤ n ∧ ∃ a : ℕ, m^2 + m + a^2 = n + b^2}.ncard
  let W := fun q : ℕ => ∏ p ∈ (Finset.range 4096).filter
      (fun p => 13 ≤ p ∧ p % 4 = 1 ∧ p.Prime ∧ p ∣ q),
      (⨆ e : Fin 6, ((e.val : ℝ) + 1) / (p : ℝ) ^ ((e.val : ℝ) / 12))
  let y := (n:ℝ) ^ ((12:ℝ)⁻¹)
  have hy : 0 ≤ y := by unfold y; positivity
  have he : y^12 = n := by
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have so := scale n (le_of_not_gt hn') y hy he
  have bound : 2*(s.ncard:ℝ) ≤ 23/20*y*(7/4*(w:ℝ)+4*10^21)+w := by
    have h₀ : (s.ncard:ℝ) ≤ ∑ b ∈ Finset.range w, (C b:ℝ) := by
      exact_mod_cast (show s.ncard ≤ ∑ b ∈ Finset.range w, C b from project n w)
    have h₁ : ∀ b ∈ Finset.range w, 2*(C b:ℝ) ≤ 23/20*y*W (4*(n+b^2)+1)+1 := by
      intro b hb
      exact single (n+b^2) n (five n b h5) _ (by positivity)
        (circle_scale n b hn (Finset.mem_range.mp hb) y he)
    have h₂ := Finset.sum_le_sum h₁
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one] at h₂
    have h₃ : (∑ b ∈ Finset.range w, W (4*(n+b^2)+1)) ≤ 7/4*(w:ℝ)+4*10^21 :=
      avg n w
    exact (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)).trans
      (h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) _))
  have final := pow_le_pow_left₀ (by positivity)
    (combine s.ncard y w hy so.1 so.2 bound) 3
  rw [← pow_mul,show 4*3=12 by decide,he] at final
  change (4*s.ncard)^3 ≤ n
  exact_mod_cast final

end OMA.R_oeis_a020735_R2_H2_R1_H2_R1_H2_R1
