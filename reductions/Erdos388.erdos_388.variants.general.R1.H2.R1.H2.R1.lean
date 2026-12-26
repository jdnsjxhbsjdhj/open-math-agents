import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

/-!
The lower block contains a multiple of each residue period in the sense that
its product is divisible by the factorial of its length. Cancelling the upper
length factorial leaves the gap factorial dividing a scaled binomial coefficient.
Kummer's bound then restricts the gap to a logarithmic interval.
-/

namespace OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1_H2_R1

open Finset

/-- A valuation obstruction for a factorial dividing a scaled binomial coefficient. -/
def H1 : Prop :=
  ∀ b n k d p : ℕ, 0 < b → k ≤ n → Nat.Prime p →
    d.factorial ∣ b * n.choose k →
    d / p ≤ b.factorization p + Nat.log p n

/-- It remains to bound the upper start when the lengths differ by at most
a logarithmic error. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ B : ℕ, ∀ m k n l : ℕ,
    2 < l → l ≤ k → m + k ≤ n → a ≤ n → l < n →
    k ≤ l + 2 * (b.factorization 2 + Nat.log 2 (n + l)) + 1 →
    (∀ p ∈ (∏ j ∈ Icc 1 l, (n + j)).primeFactors, p ≤ n) →
    a * (∏ i ∈ Icc 1 k, (m + i)) = b * (∏ j ∈ Icc 1 l, (n + j)) → n ≤ B

theorem valuation_bound : H1 := by
  intro b n k d p hb hkn hp hd
  have hdiv := (Nat.factorial_dvd_factorial (Nat.mul_div_le d p)).trans hd
  have hchoose := Nat.choose_ne_zero hkn
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (mul_ne_zero hb.ne' hchoose)).mpr hdiv p
  rw [Nat.factorization_factorial_mul hp, Nat.factorization_mul hb.ne' hchoose,
    Finsupp.add_apply] at h
  exact (Nat.le_add_left _ _).trans (h.trans (Nat.add_le_add_left
    Nat.factorization_choose_le_log _))

lemma block (m k : ℕ) :
    (∏ i ∈ Icc 1 k, (m + i)) = k.factorial * (m + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H2 := by
  intro h₁ h₂ a b ha hb
  obtain ⟨B, hB⟩ := h₂ a b ha hb
  apply ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod
    ((Set.finite_Iic B).prod (Set.finite_Iic B)))).subset
  rintro ⟨m, k, n, l⟩ ⟨hk, hl, hlk, hm, han, hln, hp, he⟩
  have hd : l.factorial * (k - l).factorial ∣ b * (∏ j ∈ Icc 1 l, (n + j)) := by
    rw [← he, block]
    exact (Nat.factorial_mul_factorial_dvd_factorial hlk).trans
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [block, mul_left_comm b] at hd
  have hgap := h₁ b (n + l) l (k - l) 2 hb (by omega) Nat.prime_two
    (Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos l) hd)
  have hn := hB m k n l hl hlk hm han hln (by omega) hp he
  change m ≤ B ∧ k ≤ B ∧ n ≤ B ∧ l ≤ B
  omega

end OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1_H2_R1
