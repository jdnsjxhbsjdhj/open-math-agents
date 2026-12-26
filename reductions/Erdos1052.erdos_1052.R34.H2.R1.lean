import OMAReductions.R_Erdos1052_erdos_1052_R34

namespace OMA.R_Erdos1052_erdos_1052_R34_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R34

/-- Products of at most k reciprocal increments have a uniform gap below two.
One can induct on k with a variable rational target, branching on the least
denominator, which is bounded whenever the product approaches the target. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (∀ i ∈ s, 0 < f i) →
    (∏ i ∈ s, (1 + f i)) < 2 * ∏ i ∈ s, f i →
    D * (∏ i ∈ s, (1 + f i)) + 2 * (∏ i ∈ s, f i) ≤
      D * (2 * ∏ i ∈ s, f i)

/-- Only count prime powers strictly below the square of the dyadic valuation.
This excludes the dyadic block itself and allows arbitrarily many large blocks. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    (n.primeFactors.filter fun p => p ^ n.factorization p < (padicValNat 2 n)^2).card ≤ k

lemma tail_bound (s : Finset ℕ) (f : ℕ → ℕ) (M : ℕ)
    (h : ∀ i ∈ s, M ≤ f i) :
    M * (∏ i ∈ s, (1 + f i)) ≤
      M * (∏ i ∈ s, f i) + s.card * (∏ i ∈ s, (1 + f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := ih (fun j hj => h j (mem_insert_of_mem hj))
    have b := h i (mem_insert_self _ _)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    nlinarith only [Nat.mul_le_mul_left (f i) a,
      Nat.mul_le_mul_right (∏ j ∈ s, (1 + f j)) (show M ≤ 1 + f i + s.card by omega)]

lemma combine (x y u v D M c : ℕ) (hx : 0 < x) (hv : u < v)
    (he : y * v = 2 * (x * u))
    (gap : y < 2 * x → D*y + 2*x ≤ D*(2*x))
    (tail : M*v ≤ M*u + c*v) : M ≤ D*c := by
  have hlt : y < 2*x := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right v h, Nat.mul_lt_mul_of_pos_left hv hx]
  have g : v + D*u ≤ D*v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
    nlinarith only [Nat.mul_le_mul_right v (gap hlt), congrArg (D * ·) he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < v by omega)
  nlinarith only [Nat.mul_le_mul_left M g, Nat.mul_le_mul_left D tail]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R34.H2 := by
  intro hgap hsmall
  obtain ⟨k, hk⟩ := hsmall
  obtain ⟨D, hD⟩ := hgap k
  refine ⟨2*D, ?_⟩
  intro n hn ha he _ _ _
  let a := padicValNat 2 n
  change 4 ≤ a at ha
  let f := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.filter fun p => f p < a^2
  let t := n.primeFactors.filter fun p => ¬ f p < a^2
  have hpow : ∀ b : ℕ, 4 ≤ b → b^2 ≤ 2^b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih => rw [pow_succ 2 b]; nlinarith [Nat.mul_le_mul_left b hb]
  have ht : 2 ∈ t := by
    have hf : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, hf]
      omega
    · simp only [f, hf]
      exact not_lt.mpr (hpow a ha)
  have pos : ∀ p ∈ n.primeFactors, 0 < f p :=
    fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have ps : ∀ p ∈ s, 0 < f p := fun p hp => pos p (mem_filter.mp hp).1
  have pt : ∀ p ∈ t, 0 < f p := fun p hp => pos p (mem_filter.mp hp).1
  have eq : (∏ p ∈ s, (1 + f p)) * (∏ p ∈ t, (1 + f p)) =
      2 * ((∏ p ∈ s, f p) * (∏ p ∈ t, f p)) := by
    unfold s t
    rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not]
    unfold f
    rw [prod_primeFactors_pow_self hn.2.ne']
    exact he
  have strict : (∏ p ∈ t, f p) < ∏ p ∈ t, (1 + f p) := by
    exact Finset.prod_lt_prod pt (fun p _ => Nat.le_add_left _ _) ⟨2, ht, by omega⟩
  have bound := combine _ _ _ _ D (a^2) t.card (prod_pos ps) strict eq
    (hD s f (hk n hn ha) ps) (tail_bound t f _ fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  have hc : t.card ≤ a + 2 :=
    (card_le_card (filter_subset _ _)).trans (card_primeFactors_le_any hn)
  change a ≤ 2*D
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
  nlinarith [Nat.mul_le_mul_left D (show t.card ≤ 2*a by omega)]

end OMA.R_Erdos1052_erdos_1052_R34_H2_R1
