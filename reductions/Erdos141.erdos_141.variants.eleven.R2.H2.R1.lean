import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R2

/-!
Sieve the eleven forms up to z, with all values below z³. On the resulting
set each form has one or two prime factors with multiplicity. Assign sign
+1 to odd counts and -1 to even counts. Expanding the product of one plus
each sign isolates the all-odd pattern. The empty subset contributes the
size of the sifted set, so each of the other 2047 correlations can afford
a loss of up to 1/2048 of that size.
-/

namespace OMA.R_Erdos141_erdos_141_variants_eleven_R2_H2_R1

open Finset

private theorem prime_of_rough_odd {n z : ℕ} (hn : 1 < n) (hu : n < z ^ 3)
    (hs : ∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ n)
    (ho : n.primeFactorsList.length % 2 = 1) : n.Prime := by
  have hp := Nat.prod_primeFactorsList (n := n) (by omega)
  have hf : ∀ p ∈ n.primeFactorsList, p.Prime ∧ z ≤ p := by
    intro p h
    have hprime := Nat.prime_of_mem_primeFactorsList h
    exact ⟨hprime, le_of_not_gt fun hlt =>
      hs p hprime hlt.le (Nat.dvd_of_mem_primeFactorsList h)⟩
  have hl : z ^ n.primeFactorsList.length ≤ n := by
    suffices ∀ l : List ℕ, (∀ p ∈ l, z ≤ p) → z ^ l.length ≤ l.prod by
      exact (this _ fun p h => (hf p h).2).trans_eq hp
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)) (ih fun p h' => h p (by simp [h']))
  have hlen : n.primeFactorsList.length < 3 := by
    by_contra! h
    have hz : z ≠ 0 := by rintro rfl; simp at hu
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < z) h).trans hl)) hu
  have hone : n.primeFactorsList.length = 1 := by omega
  obtain ⟨p, he⟩ := List.length_eq_one_iff.mp hone
  have hprime := (hf p (by simp [he])).1
  simp [he] at hp
  exact hp ▸ hprime

private theorem all_positive {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℕ → ℤ)
    (hsign : ∀ t ∈ S, ∀ i < 11, f t i = 1 ∨ f t i = -1)
    (hcorr : ∀ A : Finset ℕ, A ⊆ range 11 → A.Nonempty →
      -(S.card : ℤ) ≤ 2048 * ∑ t ∈ S, ∏ i ∈ A, f t i) :
    ∃ t ∈ S, ∀ i < 11, f t i = 1 := by
  let P := (range 11).powerset
  let c := fun A : Finset ℕ => ∑ t ∈ S, ∏ i ∈ A, f t i
  have he : ∅ ∈ P := mem_powerset.mpr (empty_subset _)
  have hn : (P.erase ∅).card = 2047 := by
    rw [card_erase_of_mem he, show P = (range 11).powerset from rfl, card_powerset, card_range]
    decide
  have hbound : (∑ _A ∈ P.erase ∅, -(S.card : ℤ)) ≤
      ∑ A ∈ P.erase ∅, 2048 * c A := by
    apply sum_le_sum
    intro A hA
    obtain ⟨hne, hmem⟩ := mem_erase.mp hA
    exact hcorr A (mem_powerset.mp hmem) (nonempty_iff_ne_empty.mpr hne)
  rw [sum_const, hn, nsmul_eq_mul, ← mul_sum] at hbound
  have hempty : c ∅ = S.card := by simp [c]
  have htotal : 0 < ∑ A ∈ P, c A := by
    rw [← sum_erase_add _ _ he, hempty]
    have hpos : 0 < S.card := card_pos.mpr hS
    omega
  by_contra! hbad
  have hzero : ∑ A ∈ P, c A = 0 := by
    unfold c
    rw [sum_comm]
    apply sum_eq_zero
    intro t ht
    obtain ⟨i, hi, hne⟩ := hbad t ht
    change ∑ A ∈ (range 11).powerset, ∏ j ∈ A, f t j = 0
    rw [← prod_one_add]
    exact prod_eq_zero (mem_range.mpr hi) (by simp [(hsign t ht i hi).resolve_left hne])
  exact htotal.ne' hzero

/-- Finite simultaneous avoidance of small prime divisors. -/
def H1 : Prop :=
  ∀ m r : ℕ, (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < 11, ¬ q ∣ m * t + r + i * 2310) →
    ∀ z : ℕ, ∃ t : ℕ, ∀ q : ℕ, q.Prime → q ≤ z → ∀ i < 11, ¬ q ∣ m * t + r + i * 2310

/-- Find a simultaneous survivor below the cubic bound for arbitrarily large
cutoffs. Products of two large primes are allowed at every offset. -/
def H2 : Prop :=
  ∀ m r : ℕ, 0 < m → 2310 ∣ m → r < m →
    (∀ z : ℕ, ∃ t : ℕ, ∀ q : ℕ, q.Prime → q ≤ z → ∀ i < 11, ¬ q ∣ m * t + r + i * 2310) →
    ∀ B : ℕ, ∃ z ≥ B, ∃ t : ℕ, 2 ≤ t ∧ m * t + r + 10 * 2310 < z ^ 3 ∧
      ∀ q : ℕ, q.Prime → q ≤ z → ∀ i < 11, ¬ q ∣ m * t + r + i * 2310

/-- One-sided parity correlation bounds on the same unconditioned sifted set
for every nonempty subset of offsets. These allow the sifted set to be empty. -/
def H3 : Prop :=
  ∀ m r : ℕ, 0 < m → 2310 ∣ m → r < m →
    ∃ B : ℕ, ∀ z ≥ B, ∀ S : Finset ℕ,
      (∀ t : ℕ, t ∈ S ↔ 2 ≤ t ∧ m * t + r + 10 * 2310 < z ^ 3 ∧
        ∀ q : ℕ, q.Prime → q ≤ z → ∀ i < 11, ¬ q ∣ m * t + r + i * 2310) →
      ∀ A : Finset ℕ, A ⊆ range 11 → A.Nonempty →
        -(S.card : ℤ) ≤ 2048 * ∑ t ∈ S, ∏ i ∈ A,
          if (m * t + r + i * 2310).primeFactorsList.length % 2 = 1 then (1 : ℤ) else -1

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_variants_eleven_R2.H2 := by
  classical
  intro hcrt hsieve hpar m r hm hd hr ha
  obtain ⟨B, hb⟩ := hpar m r hm hd hr
  obtain ⟨z, hz, t₀, ht₀⟩ := hsieve m r hm hd hr (hcrt m r ha) B
  let good := fun t : ℕ => 2 ≤ t ∧ m * t + r + 10 * 2310 < z ^ 3 ∧
    ∀ q : ℕ, q.Prime → q ≤ z → ∀ i < 11, ¬ q ∣ m * t + r + i * 2310
  let S := (range (z ^ 3)).filter good
  have hmt (t : ℕ) : t ≤ m * t := by
    simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ m from hm)
  have hS : ∀ t : ℕ, t ∈ S ↔ good t := by
    intro t
    rw [show S = (range (z ^ 3)).filter good from rfl, mem_filter]
    refine and_iff_right_of_imp fun h => mem_range.mpr ?_
    exact lt_of_le_of_lt ((hmt t).trans ((Nat.le_add_right _ r).trans
      (Nat.le_add_right _ _))) h.2.1
  let f := fun t i : ℕ =>
    if (m * t + r + i * 2310).primeFactorsList.length % 2 = 1 then (1 : ℤ) else -1
  have hsign : ∀ t ∈ S, ∀ i < 11, f t i = 1 ∨ f t i = -1 := by
    intro t _ i _
    unfold f
    split <;> simp
  obtain ⟨t, ht, hf⟩ := all_positive ⟨t₀, (hS t₀).mpr ht₀⟩ f hsign (hb z hz S hS)
  obtain ⟨ht2, hu, hs⟩ := (hS t).mp ht
  refine ⟨t, ht2, ?_⟩
  intro i hi
  have hl : 2 ≤ m * t + r + i * 2310 :=
    (ht2.trans (hmt t)).trans ((Nat.le_add_right _ r).trans (Nat.le_add_right _ _))
  have hup : m * t + r + i * 2310 < z ^ 3 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 2310 (Nat.le_of_lt_succ hi)) _) hu
  apply prime_of_rough_odd hl hup (fun q hq hle => hs q hq hle i hi)
  by_contra h
  have he := hf i hi
  simp only [f, if_neg h] at he
  exact (by decide : (-1 : ℤ) ≠ 1) he

/-- The finite avoidance step follows from the Chinese remainder theorem. -/
theorem finite_avoidance : H1 := by
  classical
  intro m r ha z
  let Q := (range (z + 1)).filter Nat.Prime
  have hp : ∀ q ∈ Q, q.Prime := fun q h => (mem_filter.mp h).2
  choose! a hgood using ha
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset a (fun q : ℕ => q) Q
    (fun q h => (hp q h).ne_zero)
    (fun p h₁ q h₂ hne => (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hne)
  refine ⟨t, ?_⟩
  intro q hq hle i hi hdiv
  have hmem : q ∈ Q := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hq⟩
  have he := (((ht q hmem).mul_left m).add_right r).add_right (i * 2310)
  exact hgood q hq i hi ((he.dvd_iff (dvd_refl q)).mp hdiv)

end OMA.R_Erdos141_erdos_141_variants_eleven_R2_H2_R1
