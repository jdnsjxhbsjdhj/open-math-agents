import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1_H2_R1

open Finset


/-- A common multiple pays for the maximum valuation at each prime.
The other two valuations can be charged to pairwise differences. -/
def H1 : Prop :=
  ∀ M a b c : ℕ, c < b → b < a → a ∣ M → b ∣ M → c ∣ M →
    a * b * c ∣ M * (a - b) * (a - c) * (b - c)

/-- Sieve the short clusters of divisors of L(k) using only moduli up to k.
The product bound restricts the smallest divisor to at most k times
the cube root of L(k). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → 2 * k ≤ n →
    (∀ p e : ℕ, p.Prime → p ^ e ≤ k → k % (p ^ e) ≤ n % (p ^ e)) →
    ∀ a b c : ℕ, n - k < c → c < b → b < a → a ≤ n →
      a ∣ ((Icc 1 k).lcm id) → b ∣ ((Icc 1 k).lcm id) → c ∣ ((Icc 1 k).lcm id) →
      ((Icc 1 k).lcm id) * (a - b) * (a - c) * (b - c) < a * b * c

lemma residue {n k p e : ℕ} (hn : k ≤ n) (hp : p.Prime)
    (h : ¬ p ∣ n.choose k) : k % (p ^ e) ≤ n % (p ^ e) := by
  by_cases he : e = 0
  · simp [he, Nat.mod_one]
  have hz := Nat.factorization_eq_zero_of_not_dvd h
  rw [Nat.factorization_choose hp hn (show Nat.log p n < Nat.log p n + e + 1 by omega),
    card_eq_zero, filter_eq_empty_iff] at hz
  have ht := hz (show e ∈ Ico 1 (Nat.log p n + e + 1) from mem_Ico.mpr (by omega))
  have eq : n % (p ^ e) = k % (p ^ e) + (n - k) % (p ^ e) := by
    conv => lhs; arg 1; rw [← Nat.add_sub_of_le hn]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (lt_of_not_ge ht)]
  rw [eq]
  exact Nat.le_add_right _ _

lemma term {n k i : ℕ} (hn : 2 * k ≤ n) (hi : i < k)
    (hr : ∀ p e : ℕ, p.Prime → p ≤ k → k % (p ^ e) ≤ n % (p ^ e))
    (hs : ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ k) : n - i ∣ ((Icc 1 k).lcm id) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have hk := hs p hp ((dvd_pow_self p he).trans hd)
  have hb : p ^ e ≤ k := by
    by_contra! h
    have ht := hr p e hp hk
    have eq : n % (p ^ e) = i := by
      conv => lhs; arg 1; rw [← Nat.sub_add_cancel (show i ≤ n by omega)]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (show i < p ^ e by omega)]
    rw [Nat.mod_eq_of_lt h, eq] at ht
    omega
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hb⟩)

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H2 := by
  rintro hgap ⟨K, sieve⟩
  refine ⟨K, ?_⟩
  intro k hK n hn _ rough i j l hij hjl hl
  rintro ⟨hi, hj, ht⟩
  have hr : ∀ p e : ℕ, p.Prime → p ≤ k → k % (p ^ e) ≤ n % (p ^ e) :=
    fun p _ hp hk => residue (by omega) hp (fun hd => (rough p hp hd).not_ge hk)
  have ha := term hn (show i < k by omega) hr hi
  have hb := term hn (show j < k by omega) hr hj
  have hc := term hn hl hr ht
  have small := sieve k n hK hn (fun p e hp he => by
    by_cases hz : e = 0
    · simp [hz, Nat.mod_one]
    exact hr p e hp ((Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p hz)).trans he))
    (n-i) (n-j) (n-l) (by omega) (by omega) (by omega) (by omega) ha hb hc
  have hd := hgap (((Icc 1 k).lcm id)) (n-i) (n-j) (n-l) (by omega) (by omega) ha hb hc
  have hL : 0 < ((Icc 1 k).lcm id) := by
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx =>
      Nat.ne_of_gt (mem_Icc.mp hx).1)
  exact small.not_ge (Nat.le_of_dvd (by
    have : 0 < n-i-(n-j) := by omega
    have : 0 < n-i-(n-l) := by omega
    have : 0 < n-j-(n-l) := by omega
    positivity) hd)

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1_H2_R1
