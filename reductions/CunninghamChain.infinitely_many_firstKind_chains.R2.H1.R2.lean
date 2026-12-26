import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R2 of step CunninghamChain.infinitely_many_firstKind_chains.R2.H1
-- Credit: @erubboli

/-!
Separate roughness and parity for the Fermat-modulus tuples. In a dyadic
window retain parameters for which each value y is below minFac(y)^3.
This forces one or two prime factors, counted with multiplicity. We allow
a small *negative* correlation for each nonempty subset of the positions:
a finite expansion still guarantees a proportion at least 2^(-L-1) of
all-prime tuples among the survivors. Neither simultaneous roughness nor
the parity correlation estimates are asserted unconditionally.
-/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2

open CunninghamChain Finset
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2 (firstKindTerm_add_one)

/-- Simultaneous rough values at arbitrarily large scales. -/
def H1 : Prop := ∀ R : ℕ, ∃ r ≥ R,
    let L := 2^r
    let f (t i : ℕ) := firstKindTerm ((2^L+1)*(t+1)-2) i
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L, ¬ q ∣ f t i) →
    ∀ B : ℕ, ∃ X ≥ B, ∃ t ∈ Ioc X (2*X), ∀ i ∈ range L, f t i < (f t i).minFac^3

/-- One-sided mixed parity estimates. The threshold may depend on r. -/
def H2 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ X ≥ B,
    let L := 2^r
    let f (t i : ℕ) := firstKindTerm ((2^L+1)*(t+1)-2) i
    let T := (Ioc X (2*X)).filter fun t => ∀ i ∈ range L, f t i < (f t i).minFac^3
    ∀ J ∈ (range L).powerset, J ≠ ∅ →
      -(T.card : ℤ) ≤ 2^(L+1) * ∑ t ∈ T, ∏ i ∈ J, (-1:ℤ)^((f t i).primeFactorsList.length + 1)

lemma rough (n : ℕ) (hn : 1 < n) (h : n < n.minFac^3) :
    n.Prime ∨ n.primeFactorsList.length = 2 := by
  by_cases prime : n.Prime
  · exact Or.inl prime
  right
  have hp := Nat.minFac_prime hn.ne'
  let q := n / n.minFac
  have he : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq : 1 < q := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) prime)
  have hqp : q.Prime := by
    by_contra hno
    have hd : q.minFac ∣ n := (Nat.minFac_dvd q).trans ⟨n.minFac,by rw [mul_comm,he]⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le hd
    have hs : n.minFac^2 ≤ q := (Nat.pow_le_pow_left hle 2).trans
      (Nat.minFac_sq_le_self (by omega) hno)
    exact h.not_ge (by rw [pow_succ']; exact (Nat.mul_le_mul_left _ hs).trans_eq he)
  have len := (Nat.perm_primeFactorsList_mul hp.ne_zero hqp.ne_zero).length_eq
  rwa [he,Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hqp] at len

lemma parity_indicator (n : ℕ) (hn : 1 < n) (h : n < n.minFac^3) :
    1 + (-1:ℤ)^(n.primeFactorsList.length+1) = if n.Prime then 2 else 0 := by
  by_cases hp : n.Prime
  · rw [if_pos hp,Nat.primeFactorsList_prime hp]; norm_num
  · rw [if_neg hp,(rough n hn h).resolve_left hp]; decide

/-- The quantitative estimate holds for arbitrary finite samples and any
number of coordinates. No independence assumption is needed. -/
lemma many_prime (T : Finset ℕ) (L : ℕ) (f : ℕ → ℕ → ℕ)
    (hl : ∀ t ∈ T, ∀ i ∈ range L, 1 < f t i)
    (hr : ∀ t ∈ T, ∀ i ∈ range L, f t i < (f t i).minFac^3)
    (hc : ∀ J ∈ (range L).powerset, J ≠ ∅ →
      -(T.card : ℤ) ≤ 2^(L+1) * ∑ t ∈ T, ∏ i ∈ J, (-1:ℤ)^((f t i).primeFactorsList.length+1)) :
    (T.card : ℤ) ≤ 2^(L+1) * ((T.filter fun t => ∀ i ∈ range L, (f t i).Prime).card : ℤ) := by
  let b (t i : ℕ) := (-1:ℤ)^((f t i).primeFactorsList.length+1)
  let M (J : Finset ℕ) := ∑ t ∈ T, ∏ i ∈ J, b t i
  let S := (range L).powerset
  let A := T.filter fun t => ∀ i ∈ range L, (f t i).Prime
  have point (t : ℕ) (ht : t ∈ T) : (∏ i ∈ range L, (1+b t i)) =
      (2:ℤ)^L * (if ∀ i ∈ range L, (f t i).Prime then 1 else 0) := by
    by_cases good : ∀ i ∈ range L, (f t i).Prime
    · rw [if_pos good,mul_one]
      calc
        _ = ∏ _i ∈ range L, (2:ℤ) := prod_congr rfl fun i hi =>
          (parity_indicator _ (hl t ht i hi) (hr t ht i hi)).trans (if_pos (good i hi))
        _ = _ := by simp
    · rw [if_neg good,mul_zero]
      push Not at good
      obtain ⟨i,hi,hbad⟩ := good
      exact prod_eq_zero hi ((parity_indicator _ (hl t ht i hi) (hr t ht i hi)).trans (if_neg hbad))
  have total : ∑ J ∈ S, M J = 2^L * (A.card:ℤ) := by
    unfold M S
    rw [sum_comm]
    simp_rw [← prod_one_add]
    rw [sum_congr rfl point,← mul_sum,sum_boole]
  have hem : (∅ : Finset ℕ) ∈ S := mem_powerset.mpr (empty_subset _)
  have each (J : Finset ℕ) (hJ : J ∈ S) :
      2^(L+1) * (if J = ∅ then (T.card:ℤ) else 0) - T.card ≤ 2^(L+1) * M J := by
    by_cases hj : J = ∅
    · subst J
      simp [M]
    · rw [if_neg hj,mul_zero,zero_sub]
      exact hc J hJ hj
  have hsum := sum_le_sum each
  rw [sum_sub_distrib,← mul_sum,← mul_sum,total,sum_const,nsmul_eq_mul] at hsum
  have hs : S.card = 2^L := by simp [S]
  rw [hs, sum_ite_eq' _ ∅, if_pos hem] at hsum
  push_cast at hsum
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^L)
  change 2^L * (T.card:ℤ) ≤ 2^L * (2^(L+1) * (A.card:ℤ))
  rw [pow_succ] at hsum ⊢
  linarith only [hsum]

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H1 := by
  intro h₁ h₂ R
  obtain ⟨r,hr,hrough⟩ := h₁ R
  refine ⟨r,hr,?_⟩
  intro hadm
  obtain ⟨B,hm⟩ := h₂ r
  obtain ⟨X,hX,t,ht,hgood⟩ := hrough hadm B
  let L := 2^r
  let f (t i : ℕ) := firstKindTerm ((2^L+1)*(t+1)-2) i
  let T := (Ioc X (2*X)).filter fun t => ∀ i ∈ range L, f t i < (f t i).minFac^3
  have lower (s : ℕ) (hs : s ∈ T) (i : ℕ) (_hi : i ∈ range L) : 1 < f s i := by
    have hs0 := (mem_Ioc.mp (mem_filter.mp hs).1).1
    have ht2 : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
    have hb : 4 ≤ (2^L+1)*(s+1) := Nat.mul_le_mul (by omega : 2 ≤ 2^L+1) (by omega : 2 ≤ s+1)
    have he := firstKindTerm_add_one ((2^L+1)*(s+1)-2) i
    have hm' := Nat.le_mul_of_pos_left ((2^L+1)*(s+1)-2+1) (show 0 < 2^i by positivity)
    unfold f
    omega
  have many := many_prime T L f lower (fun _ h => (mem_filter.mp h).2) (hm X hX)
  have pos : (0:ℤ) < T.card := by
    exact_mod_cast (card_pos.mpr (show T.Nonempty from ⟨t,mem_filter.mpr ⟨ht,hgood⟩⟩))
  have he : (T.filter fun s => ∀ i ∈ range L, (f s i).Prime).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at many
    exact pos.not_ge many
  obtain ⟨s,hs⟩ := he
  obtain ⟨hmem,hprime⟩ := mem_filter.mp hs
  exact ⟨s,lt_of_le_of_lt (Nat.zero_le X) (mem_Ioc.mp (mem_filter.mp hmem).1).1,
    fun i hi => hprime i (mem_range.mpr hi)⟩

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2
