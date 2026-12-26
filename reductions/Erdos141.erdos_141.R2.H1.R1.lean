import OMAReductions.R_Erdos141_erdos_141_R2

/-!
Sieve the factorial shifts at the cube root of the cutoff. Each surviving
entry is a prime or a product of two primes, so the negative Liouville
function records which of the two cases holds. Expanding the product of
the prime indicators separates the unsigned sieve count from the signed
correlations. Only one-sided estimates on the latter are needed.
-/

namespace OMA.R_Erdos141_erdos_141_R2_H1_R1

open Finset ArithmeticFunction Classical

/-- A Mertens product lower bound in dimension k. Beyond the finitely many
small primes the local factor divided by (1 - 1/p)^k is 1 + O_k(1/p²). -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
    c / (Real.log (↑(z^3 : ℕ) : ℝ))^k ≤
      ∏ p ∈ (range z).filter Nat.Prime, (1 - (↑(if p ≤ k then 1 else k) : ℝ) / p)

/-- At arbitrarily large scales the number of rough tuples is at least a
fixed fraction of the prediction from counting forbidden residues modulo
each prime. This sieve count allows semiprimes in every position. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, ∃ z : ℕ, N ≤ z ∧
    b * (↑(z^3 : ℕ) : ℝ) *
      (∏ p ∈ (range z).filter Nat.Prime,
        (1 - (((range k).image (fun i => i * k.factorial % p)).card : ℝ) / p)) ≤
    (((range (z^3)).filter fun a => 2 ≤ a ∧ ∀ i < k,
      a + i * k.factorial < z^3 ∧ z ≤ (a + i * k.factorial).minFac).card : ℝ)

/-- On the rough tuples no nonempty product of negative Liouville signs
has a large negative bias. The allowance is relative to the actual number
of survivors, with no lower bound required on that number. -/
def H3 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z →
  let S := (range (z^3)).filter fun a => 2 ≤ a ∧ ∀ i < k,
    a + i * k.factorial < z^3 ∧ z ≤ (a + i * k.factorial).minFac
  ∀ T : Finset ℕ, T ⊆ range k → T.Nonempty →
    -(S.card : ℝ) / (2^k * 2) ≤
      ∑ a ∈ S, ∏ i ∈ T, -(liouville (a + i * k.factorial) : ℝ)

/-- The small primes see just one residue because they divide the step. -/
lemma local_factors (k z : ℕ) :
    (∏ p ∈ (range z).filter Nat.Prime, (1 - (↑(if p ≤ k then 1 else k) : ℝ) / p)) ≤
    ∏ p ∈ (range z).filter Nat.Prime,
      (1 - (((range k).image (fun i => i * k.factorial % p)).card : ℝ) / p) := by
  apply prod_le_prod
  · intro p hp
    have hprime := (mem_filter.mp hp).2
    have h : (if p ≤ k then 1 else k) ≤ p := by
      split <;> have := hprime.two_le <;> omega
    apply sub_nonneg.mpr
    exact (div_le_one (by exact_mod_cast hprime.pos : 0 < (p : ℝ))).mpr (by exact_mod_cast h)
  · intro p hp
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    split
    · rename_i hpk
      have hd := Nat.dvd_factorial (mem_filter.mp hp).2.pos hpk
      have hsub : (range k).image (fun i => i * k.factorial % p) ⊆ {0} := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact mem_singleton.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd i))
      simpa using card_le_card hsub
    · exact card_image_le.trans (card_range k).le

/-- A composite survivor factors into its least prime factor and a prime
cofactor. A composite cofactor would make the number at least z³. -/
lemma rough_sign {n z : ℕ} (hn : 2 ≤ n) (hsize : n < z^3) (hrough : z ≤ n.minFac) :
    -(liouville n : ℝ) = if n.Prime then 1 else -1 := by
  have sign (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_eq_one_iff_prime.mpr hp, pow_one]
  split
  · rename_i hp
    rw [sign n hp]
    norm_num
  · rename_i hc
    let q := n / n.minFac
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hq : 2 ≤ q := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
    have he : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hprime : q.Prime := by
      by_contra h
      have hd : q.minFac ∣ n :=
        (Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      have hzq : z ≤ q.minFac :=
        hrough.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd)
      have hsq : z^2 ≤ q :=
        (Nat.pow_le_pow_left hzq 2).trans (Nat.minFac_sq_le_self (by omega) h)
      apply hsize.not_ge
      rw [pow_succ', ← he]
      exact Nat.mul_le_mul hrough hsq
    rw [← he, liouville_apply_mul, sign _ hp, sign _ hprime]
    norm_num

/-- The empty subset contributes the full cardinality. The losses from
all other subsets together cost at most half of it. -/
lemma moment_bound (k : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ T : Finset ℕ, T ⊆ range k → T.Nonempty →
      -(S.card : ℝ) / (2^k * 2) ≤ ∑ a ∈ S, ∏ i ∈ T, f a i) :
    (S.card : ℝ) / 2 ≤ ∑ a ∈ S, ∏ i ∈ range k, (1 + f a i) := by
  let e := (S.card : ℝ) / (2^k * 2)
  have he : 0 ≤ e := by unfold e; positivity
  have step (T : Finset ℕ) (hT : T ∈ (range k).powerset) :
      (if T = ∅ then (S.card : ℝ) else 0) ≤ (∑ a ∈ S, ∏ i ∈ T, f a i) + e := by
    by_cases ht : T = ∅
    · subst T
      simpa using he
    · rw [if_neg ht]
      apply neg_le_iff_add_nonneg.mp
      simpa only [e, neg_div] using h T (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr ht)
  have total := sum_le_sum step
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powerset, card_range] at total
  have err : ((2^k : ℕ) : ℝ) * e = (S.card : ℝ) / 2 := by
    unfold e
    push_cast
    field_simp
  rw [err] at total
  simp only [sum_ite_eq', empty_mem_powerset, if_true] at total
  simp_rw [prod_one_add]
  rw [sum_comm]
  linarith

/-- On the sifted set the expanded weight is exactly 2^k at an all-prime
tuple and zero otherwise. Dropping the sifting restriction can only add
prime tuples. -/
lemma count_bound (k z : ℕ) (S : Finset ℕ) (hsub : S ⊆ range (z^3))
    (hs : ∀ a ∈ S, 2 ≤ a ∧ ∀ i < k,
      a + i * k.factorial < z^3 ∧ z ≤ (a + i * k.factorial).minFac) :
    (∑ a ∈ S, ∏ i ∈ range k, (1 + -(liouville (a + i * k.factorial) : ℝ))) ≤
    (((range (z^3)).filter fun a => ∀ i < k, (a + i * k.factorial).Prime).card : ℝ) *
      2^k := by
  let P := fun a : ℕ => ∀ i < k, (a + i * k.factorial).Prime
  calc
    _ = ∑ a ∈ S, if P a then (2 : ℝ)^k else 0 := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨ha2, hi⟩ := hs a ha
      have sign (i : ℕ) (hik : i < k) :=
        rough_sign (show 2 ≤ a + i * k.factorial by omega) (hi i hik).1 (hi i hik).2
      split
      · rename_i hp
        calc
          _ = ∏ _i ∈ range k, (2 : ℝ) := by
            apply prod_congr rfl
            intro i h
            rw [sign i (mem_range.mp h), if_pos (hp i (mem_range.mp h))]
            norm_num
          _ = _ := by rw [prod_const, card_range]
      · rename_i h
        unfold P at h
        push Not at h
        obtain ⟨i, hik, hn⟩ := h
        apply prod_eq_zero (mem_range.mpr hik)
        rw [sign i hik, if_neg hn]
        norm_num
    _ = ((S.filter P).card : ℝ) * 2^k := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter P hsub))

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_R2.H1 := by
  intro mertens sieve parity k hk
  obtain ⟨c, hc, Z, hZ⟩ := mertens k hk
  obtain ⟨b, hb, scales⟩ := sieve k hk
  obtain ⟨W, hW⟩ := parity k hk
  refine ⟨b * c / (2 * 2^k), by positivity, ?_⟩
  intro N
  obtain ⟨z, hz, hcount⟩ := scales (max N (max Z W))
  obtain ⟨hzN, hzZW⟩ := max_le_iff.mp hz
  obtain ⟨hzZ, hzW⟩ := max_le_iff.mp hzZW
  refine ⟨z^3, hzN.trans (Nat.le_self_pow (by decide) z), ?_⟩
  let S := (range (z^3)).filter fun a => 2 ≤ a ∧ ∀ i < k,
    a + i * k.factorial < z^3 ∧ z ≤ (a + i * k.factorial).minFac
  have lower : b * (↑(z^3 : ℕ) : ℝ) * (c / (Real.log (↑(z^3 : ℕ) : ℝ))^k) ≤
      (S.card : ℝ) :=
    (mul_le_mul_of_nonneg_left ((hZ z hzZ).trans (local_factors k z))
      (by positivity : 0 ≤ b * (↑(z^3 : ℕ) : ℝ))).trans hcount
  have weight := moment_bound k S (fun a i => -(liouville (a + i * k.factorial) : ℝ))
    (hW z hzW)
  have upper := count_bound k z S (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  calc
    _ = (b * (↑(z^3 : ℕ) : ℝ) * (c / (Real.log (↑(z^3 : ℕ) : ℝ))^k) / 2) / 2^k := by
      ring
    _ ≤ ((S.card : ℝ) / 2) / 2^k :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right lower (by norm_num)) (by positivity)
    _ ≤ _ := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^k)).mpr (weight.trans upper)

end OMA.R_Erdos141_erdos_141_R2_H1_R1
