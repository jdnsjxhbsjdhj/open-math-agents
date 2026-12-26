import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Chains of prime powers for a simple largest prime and at least five prime factors
(the family 3, 5, 17, 233 with a large last prime is also excluded).

If the sums of distinct proper divisors of `n` fill `[L, P(n) - L]`, then the same `L` works for
`n * p ^ k` as long as the new prime `p` does not jump past `P(n)`. Starting from a finite table
of certified cofactors (each valid for every larger power of 3), every reachable cofactor `b`
satisfies the interval hypothesis of the target with `L ≤ 70`, so the excess is below 70.
What remains is the near-perfect case (excess below 70) and the cofactors with no usable chain.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R2

open Finset ArithmeticFunction

/-- Near-perfect case: the excess of `n = b * q` is below 70. -/
def H1 : Prop :=
  ∀ b q : ℕ, 1 < b → q.Prime → 3 ≤ q → b.Coprime q → (∀ p ∈ b.primeFactors, p < q) →
    b*q < 10^21 → Odd (b*q) → (b*q).Abundant → (∀ d ∈ (b*q).properDivisors, d.Deficient) →
    3 ∣ b*q → ¬ ((b*q).primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x)) →
    sigma 1 (b*q) < 2*(b*q) + 70 →
    (b*q).Pseudoperfect

/-- Excess at least 70, `5 ∣ b`, and `b` has no usable chain. A chain starts at `m * 3 ^ (a + i)`
for a row `(m, a, L, g)` and multiplies by prime powers whose prime does not jump past the
sum of the proper divisors so far. The clause on `L g` says that every chain reaching `b` has
too small a divisor sum, or that `b` has deficiency at most one. -/
def H2 : Prop :=
  ∀ b q : ℕ, 1 < b → q.Prime → 3 ≤ q → b.Coprime q → (∀ p ∈ b.primeFactors, p < q) →
    b*q < 10^21 → Odd (b*q) → (b*q).Abundant → (∀ d ∈ (b*q).properDivisors, d.Deficient) →
    3 ∣ b*q → ¬ ((b*q).primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x)) →
    2*(b*q) + 70 ≤ sigma 1 (b*q) → 5 ∣ b →
    (∀ L g : ℕ, (∀ C : ℕ → Prop,
      (∀ m a, (m,a,L,g) ∈ ([(35,1,18,2),(35,2,3,2),(55,2,23,2),(65,2,36,2),(65,3,12,2),(85,3,12,2),(95,2,57,2),(95,3,27,2),(115,3,35,2),(145,3,68,2)] ++ [(155,3,39,2),(175,1,18,2),(175,2,3,2),(275,1,23,2),(325,2,12,2),(425,2,12,2),(475,2,12,2),(575,2,23,2),(605,2,23,2),(725,2,37,2)] ++ [(775,2,68,2),(845,2,36,2),(935,1,14,2),(935,2,8,2),(715,1,11,2),(715,2,8,2),(1045,1,14,2),(1045,2,8,2),(1105,1,28,4),(1105,2,12,2)] ++ [(1235,1,50,4),(1235,2,12,2),(1265,1,26,2),(1265,2,23,2),(1495,1,65,4),(1495,2,12,2),(1595,1,29,2),(1595,2,23,2),(1225,1,18,2),(1225,2,3,2)] ++ [(245,2,3,2),(1015,1,18,2),(1015,2,3,2),(1085,1,18,2),(1085,2,3,2),(1295,2,3,2),(1435,1,18,2),(1435,2,3,2),(1505,1,18,2),(1505,2,3,2)] ++ [(1645,1,18,2),(1645,2,3,2),(1885,1,65,4),(2405,1,65,4),(1625,1,52,4),(1625,2,12,2),(1375,1,23,2)] : List (ℕ×ℕ×ℕ×ℕ)) → ∀ i, C (m*3^(a+i))) →
      (∀ n p k, C n → p.Prime → ¬ p ∣ n → p*g + 2*L ≤ (∑ d ∈ n.properDivisors, d) + 1 →
        n + 2*L ≤ (p+1) * (∑ d ∈ n.properDivisors, d) + 1 → C (n*p^(k+1))) → C b) →
      ∑ d ∈ b.properDivisors, d < (2*g+1)*(2*L+8*g+8) ∨ b < (∑ d ∈ b.properDivisors, d) + 2) →
    (b*q).Pseudoperfect

/-- The same with `5` not dividing `b`. -/
def H3 : Prop :=
  ∀ b q : ℕ, 1 < b → q.Prime → 3 ≤ q → b.Coprime q → (∀ p ∈ b.primeFactors, p < q) →
    b*q < 10^21 → Odd (b*q) → (b*q).Abundant → (∀ d ∈ (b*q).properDivisors, d.Deficient) →
    3 ∣ b*q → ¬ ((b*q).primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x)) →
    2*(b*q) + 70 ≤ sigma 1 (b*q) → ¬ 5 ∣ b →
    (∀ L g : ℕ, (∀ C : ℕ → Prop,
      (∀ m a, (m,a,L,g) ∈ ([(77,2,60,3),(77,3,27,3),(91,3,19,3),(119,3,24,3),(133,3,46,3),(161,3,19,3),(203,3,27,3),(143,4,69,5),(539,2,27,3),(637,2,37,3)] ++ [(833,2,45,3),(847,2,60,3),(931,2,56,3),(1127,2,47,3),(1001,1,31,3),(1001,2,7,3),(1309,1,68,3),(1309,2,7,3),(1463,1,50,3),(1463,2,7,3)] ++ [(1547,1,37,3),(1547,2,16,3),(1729,1,19,3),(1421,2,56,3)] : List (ℕ×ℕ×ℕ×ℕ)) → ∀ i, C (m*3^(a+i))) →
      (∀ n p k, C n → p.Prime → ¬ p ∣ n → p*g + 2*L ≤ (∑ d ∈ n.properDivisors, d) + 1 →
        n + 2*L ≤ (p+1) * (∑ d ∈ n.properDivisors, d) + 1 → C (n*p^(k+1))) → C b) →
      ∑ d ∈ b.properDivisors, d < (2*g+1)*(2*L+8*g+8) ∨ b < (∑ d ∈ b.properDivisors, d) + 2) →
    (b*q).Pseudoperfect

/-! Divisor layers -/

lemma pd_succ {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) (m0 : 0 < m) :
    (m*r^(a+1)).properDivisors =
      (m*r^a).divisors ∪ m.properDivisors.image (fun d => r^(a+1)*d) := by
  have rp : 0 < r := hr.pos
  have np : 0 < m*r^a := by positivity
  have np' : 0 < m*r^(a+1) := by positivity
  ext d
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, lt⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).1 hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hr).1 hy
    rcases Nat.lt_or_ge j (a+1) with h | h
    · left
      exact ⟨Nat.mul_dvd_mul hx (pow_dvd_pow r (by omega)), np.ne'⟩
    · right
      obtain rfl : j = a+1 := by omega
      refine ⟨x, ⟨hx, ?_⟩, by ring⟩
      exact lt_of_mul_lt_mul_right lt (Nat.zero_le _)
  · rintro (⟨hd, _⟩ | ⟨x, ⟨hx, lt⟩, rfl⟩)
    · refine ⟨hd.trans (Nat.mul_dvd_mul_left m (pow_dvd_pow r (by omega))), ?_⟩
      refine lt_of_le_of_lt (Nat.le_of_dvd np hd) ?_
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hr.one_lt (by omega)) m0
    · refine ⟨?_, ?_⟩
      · rw [mul_comm m]; exact Nat.mul_dvd_mul_left _ hx
      · rw [mul_comm m]; exact Nat.mul_lt_mul_of_pos_left lt (by positivity)

lemma pd_disj {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) :
    Disjoint (m*r^a).divisors (m.properDivisors.image (fun d => r^(a+1)*d)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hy
  have h := (dvd_mul_right (r^(a+1)) d).trans (Nat.dvd_of_mem_divisors hx)
  apply hm
  rw [pow_succ, mul_comm (r^a) r] at h
  exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hr.pos a) h

lemma sum_img {r a : ℕ} (hr : r.Prime) (t : Finset ℕ) :
    (∑ d ∈ t.image (fun d => r^(a+1)*d), (d : ℤ)) = (r:ℤ)^(a+1) * ∑ d ∈ t, (d : ℤ) := by
  rw [Finset.sum_image, Finset.mul_sum]
  · push_cast; rfl
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos (a+1)) h

lemma sum_divs {n : ℕ} (n0 : 0 < n) : (∑ d ∈ n.divisors, (d : ℤ)) = (∑ d ∈ (n).properDivisors, (d:ℤ)) + n := by
  rw [← Nat.insert_self_properDivisors n0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

lemma P_succ {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) (m0 : 0 < m) :
    (∑ d ∈ (m*r^(a+1)).properDivisors, (d:ℤ)) = ((m*r^a : ℕ) : ℤ) + (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) + (r:ℤ)^(a+1) * (∑ d ∈ (m).properDivisors, (d:ℤ)) := by
  have np : 0 < m*r^a := Nat.mul_pos m0 (pow_pos hr.pos a)
  rw [pd_succ hr hm m0, Finset.sum_union (pd_disj hr hm), sum_img hr, sum_divs np]
  ring

lemma layers {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) (m0 : 0 < m) {i y : ℤ}
    (hi : (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i)) (hy : (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = y)) :
    (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = y + (r:ℤ)^(a+1)*i) ∧
      (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = ((m*r^a : ℕ) : ℤ) + y + (r:ℤ)^(a+1)*i) := by
  have np : 0 < m*r^a := Nat.mul_pos m0 (pow_pos hr.pos a)
  obtain ⟨t, ht, rfl⟩ := hi
  obtain ⟨s, hs, rfl⟩ := hy
  have key : ∀ u ⊆ (m*r^a).divisors,
      (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = (∑ d ∈ u, (d:ℤ)) + (r:ℤ)^(a+1) * ∑ d ∈ t, (d:ℤ)) := by
    intro u hu
    refine ⟨u ∪ t.image (fun d => r^(a+1)*d), ?_, ?_⟩
    · rw [pd_succ hr hm m0]
      exact Finset.union_subset_union hu (Finset.image_subset_image ht)
    · rw [Finset.sum_union, sum_img hr]
      exact Finset.disjoint_of_subset_left hu
        (Finset.disjoint_of_subset_right (Finset.image_subset_image ht) (pd_disj hr hm))
  refine ⟨key s (hs.trans Nat.properDivisors_subset_divisors), ?_⟩
  have h := key (insert (m*r^a) s) (by
    rw [← Nat.insert_self_properDivisors np.ne']
    exact Finset.insert_subset_insert _ hs)
  rwa [Finset.sum_insert (fun h => Nat.self_notMem_properDivisors (hs h))] at h

lemma R_symm {n : ℕ} {x : ℤ} (h : (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = x)) : (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = (∑ d ∈ (n).properDivisors, (d:ℤ)) - x) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have := Finset.sum_sdiff hs (f := fun d : ℕ => (d:ℤ))
  linarith

lemma P_nonneg (n : ℕ) : 0 ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

lemma good_gap {L g : ℤ} {n : ℕ} (H : (1 ≤ L ∧ 1 ≤ g ∧ 0 < n ∧ (∀ yy : ℤ, L ≤ yy → yy ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) - L → (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - g < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + g))) :
    ∀ k : ℤ, 0 ≤ k → k < (∑ d ∈ (n).properDivisors, (d:ℤ)) → ∃ i : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i) ∧ k - g < i ∧ i ≤ k := by
  intro k k0 k1
  obtain ⟨_, _, _, Hmid, Hlo, Hhi⟩ := H
  by_cases h : k < L
  · exact Hlo k k0 h
  by_cases h' : k ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) - L
  · exact ⟨k, Hmid k (by omega) h', by omega, le_rfl⟩
  · obtain ⟨i, hi, a, b⟩ := Hhi ((∑ d ∈ (n).properDivisors, (d:ℤ)) - k) (by omega) (by omega)
    exact ⟨_, R_symm hi, by omega, by omega⟩

/-- Multiplying by one more factor `r` keeps the certificate and its side conditions. -/
lemma good_succ {L g h : ℤ} {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) (m0 : 0 < m)
    (H : (1 ≤ L ∧ 1 ≤ g ∧ 0 < m*r^a ∧ (∀ yy : ℤ, L ≤ yy → yy ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) - L → (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - g < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + g)))
    (gap : ∀ k : ℤ, 0 ≤ k → k < (∑ d ∈ (m).properDivisors, (d:ℤ)) → ∃ i : ℤ, (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i) ∧ k - h < i ∧ i ≤ k)
    (w : (r:ℤ)^(a+1)*h + 2*L ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) + 1)
    (o : ((m*r^a : ℕ):ℤ) + 2*L ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) + (r:ℤ)^(a+1)*(∑ d ∈ (m).properDivisors, (d:ℤ)) + 1) :
    (1 ≤ L ∧ 1 ≤ g ∧ 0 < m*r^(a+1) ∧ (∀ yy : ℤ, L ≤ yy → yy ≤ (∑ d ∈ (m*r^(a+1)).properDivisors, (d:ℤ)) - L → (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - g < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + g)) ∧
    (r:ℤ)^(a+1+1)*h + 2*L ≤ (∑ d ∈ (m*r^(a+1)).properDivisors, (d:ℤ)) + 1 ∧
    ((m*r^(a+1) : ℕ):ℤ) + 2*L ≤ (∑ d ∈ (m*r^(a+1)).properDivisors, (d:ℤ)) + (r:ℤ)^(a+1+1)*(∑ d ∈ (m).properDivisors, (d:ℤ)) + 1 := by
  obtain ⟨L1, Hg1, _, Hmid, Hlo, Hhi⟩ := H
  have r2 : (2:ℤ) ≤ r := by exact_mod_cast hr.two_le
  have rpos : (0:ℤ) < (r:ℤ)^(a+1) := by positivity
  have PS := P_succ (a := a) hr hm m0
  have Pn := P_nonneg (m*r^a)
  have Pm := P_nonneg m
  have full : (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = (∑ d ∈ (m).properDivisors, (d:ℤ))) := ⟨_, Finset.Subset.refl _, rfl⟩
  have zero : (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = 0) := ⟨∅, by simp, by simp⟩
  have big : (r:ℤ) * (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) ≤ (∑ d ∈ (m*r^(a+1)).properDivisors, (d:ℤ)) := by
    rw [Finset.mul_sum]
    have e : (∑ d ∈ (m*r^a).properDivisors, (r:ℤ)*(d:ℤ))
        = ∑ d ∈ (m*r^a).properDivisors.image (fun d => r*d), (d:ℤ) := by
      rw [Finset.sum_image]
      · push_cast; rfl
      · intro x _ y _ h
        exact Nat.eq_of_mul_eq_mul_left hr.pos h
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨dv, lt⟩ := Nat.mem_properDivisors.1 hd
      have eq : m*r^(a+1) = r*(m*r^a) := by ring
      rw [eq]
      exact Nat.mem_properDivisors.2
        ⟨Nat.mul_dvd_mul_left r dv, Nat.mul_lt_mul_of_pos_left lt hr.pos⟩
    · intro _ _ _; exact Int.natCast_nonneg _
  refine ⟨⟨L1, Hg1, Nat.mul_pos m0 (pow_pos hr.pos _), ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y y0 y1
    rw [PS] at y1
    exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1.OddWeirdPowerLayers.middle_next (A := {x | (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = x)}) (B := {x | (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = x)})
      (C := {x | (∃ ss ⊆ (m*r^(a+1)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = x)}) (T := (∑ d ∈ (m).properDivisors, (d:ℤ))) (P := (∑ d ∈ (m*r^a).properDivisors, (d:ℤ))) (b := ((m*r^a : ℕ):ℤ))
      (L := L) (g := h) rpos (by omega) (by omega) full gap Hmid
      (fun i hi y hy => layers hr hm m0 hi hy) y y0 (by omega)
  · intro k k0 k1
    obtain ⟨i, hi, x⟩ := Hlo k k0 k1
    exact ⟨i, by simpa using (layers hr hm m0 zero hi).1, x⟩
  · intro k k0 k1
    obtain ⟨i, hi, x⟩ := Hhi k k0 k1
    exact ⟨i, by simpa using (layers hr hm m0 zero hi).1, x⟩
  · have t := mul_le_mul_of_nonneg_left w (show (0:ℤ) ≤ r by omega)
    have u := mul_nonneg (show (0:ℤ) ≤ r - 1 by omega) (show (0:ℤ) ≤ 2*L-1 by omega)
    rw [pow_succ (r:ℤ) (a+1)]
    nlinarith only [t, u, big]
  · have t := mul_le_mul_of_nonneg_left o (show (0:ℤ) ≤ r by omega)
    have u := mul_nonneg (show (0:ℤ) ≤ r - 1 by omega) (show (0:ℤ) ≤ 2*L-1 by omega)
    have c : ((m*r^(a+1) : ℕ):ℤ) = r * ((m*r^a : ℕ):ℤ) := by push_cast; ring
    rw [pow_succ (r:ℤ) (a+1), c]
    nlinarith only [t, u, big]

lemma good_pow {L g h : ℤ} {m r a : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m) (m0 : 0 < m)
    (H : (1 ≤ L ∧ 1 ≤ g ∧ 0 < m*r^a ∧ (∀ yy : ℤ, L ≤ yy → yy ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) - L → (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - g < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + g)))
    (gap : ∀ k : ℤ, 0 ≤ k → k < (∑ d ∈ (m).properDivisors, (d:ℤ)) → ∃ i : ℤ, (∃ ss ⊆ (m).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i) ∧ k - h < i ∧ i ≤ k)
    (w : (r:ℤ)^(a+1)*h + 2*L ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) + 1)
    (o : ((m*r^a : ℕ):ℤ) + 2*L ≤ (∑ d ∈ (m*r^a).properDivisors, (d:ℤ)) + (r:ℤ)^(a+1)*(∑ d ∈ (m).properDivisors, (d:ℤ)) + 1) (i : ℕ) :
    (1 ≤ L ∧ 1 ≤ g ∧ 0 < m*r^(a+i) ∧ (∀ yy : ℤ, L ≤ yy → yy ≤ (∑ d ∈ (m*r^(a+i)).properDivisors, (d:ℤ)) - L → (∃ ss ⊆ (m*r^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - g < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < L → ∃ zz : ℤ, (∃ ss ⊆ (m*r^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + g)) ∧
    (r:ℤ)^(a+i+1)*h + 2*L ≤ (∑ d ∈ (m*r^(a+i)).properDivisors, (d:ℤ)) + 1 ∧
    ((m*r^(a+i) : ℕ):ℤ) + 2*L ≤ (∑ d ∈ (m*r^(a+i)).properDivisors, (d:ℤ)) + (r:ℤ)^(a+i+1)*(∑ d ∈ (m).properDivisors, (d:ℤ)) + 1 := by
  induction i with
  | zero => exact ⟨H, w, o⟩
  | succ i ih => exact good_succ hr hm m0 ih.1 gap ih.2.1 ih.2.2

/- Kernel check of the table -/

lemma dv_nodup (n : ℕ) : (((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup).Nodup := List.nodup_dedup _

lemma mem_dv {n : ℕ} (n0 : 0 < n) (small : n < 16900) (x : ℕ) :
    x ∈ ((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup ↔ x ∈ n.properDivisors := by
  simp only [List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    Nat.mem_properDivisors]
  constructor
  · rintro ⟨⟨d, ⟨_, hd⟩, hx⟩, ne⟩
    have dd : d ∣ n := Nat.dvd_of_mod_eq_zero hd
    have xd : x ∣ n := by
      rcases hx with rfl | rfl
      · exact dd
      · exact Nat.div_dvd_of_dvd dd
    exact ⟨xd, lt_of_le_of_ne (Nat.le_of_dvd n0 xd) ne⟩
  · rintro ⟨xd, lt⟩
    refine ⟨?_, lt.ne⟩
    by_cases h : x < 130
    · exact ⟨x, ⟨h, Nat.mod_eq_zero_of_dvd xd⟩, Or.inl rfl⟩
    · obtain ⟨y, rfl⟩ := xd
      have x0 : 0 < x := by omega
      refine ⟨y, ⟨?_, Nat.mul_mod_left _ _⟩, Or.inr ?_⟩
      · by_contra hy
        have := Nat.mul_le_mul (show 130 ≤ x by omega) (show 130 ≤ y by omega)
        omega
      · have y0 : 0 < y := Nat.pos_of_mul_pos_left n0
        rw [Nat.mul_div_cancel _ y0]

lemma mask_sound : ∀ (l : List ℕ) (k : ℕ), ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (l))).testBit k = true →
    ∃ s : List ℕ, s.Sublist l ∧ s.sum = k
  | [], k, h => by
    refine ⟨[], List.Sublist.refl _, ?_⟩
    rw [List.foldr_nil, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    simp [h]
  | d :: l, k, h => by
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨a, h⟩
    · obtain ⟨s, hs, e⟩ := mask_sound l k h
      exact ⟨s, hs.cons d, e⟩
    · obtain ⟨s, hs, e⟩ := mask_sound l (k-d) h
      exact ⟨d :: s, hs.cons_cons d, by rw [List.sum_cons, e]; omega⟩

lemma R_of_mask {n k : ℕ} (n0 : 0 < n) (small : n < 16900)
    (h : ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup))).testBit k = true) : (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = (k:ℤ)) := by
  obtain ⟨s, hs, rfl⟩ := mask_sound _ _ h
  have nd : s.Nodup := (dv_nodup n).sublist hs
  refine ⟨s.toFinset, ?_, ?_⟩
  · intro x hx
    exact (mem_dv n0 small x).1 (hs.subset (List.mem_toFinset.1 hx))
  · rw [← Nat.cast_sum, List.sum_toFinset _ nd, List.map_id']

lemma P_dv {n : ℕ} (n0 : 0 < n) (small : n < 16900) : (∑ d ∈ (n).properDivisors, (d:ℤ)) = ((((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup).sum : ℕ) := by
  have e : n.properDivisors = (((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup).toFinset := by
    ext x; rw [List.mem_toFinset, mem_dv n0 small]
  rw [e, ← Nat.cast_sum, List.sum_toFinset _ (dv_nodup n), List.map_id']


lemma below_sound {n g k : ℕ} (n0 : 0 < n) (small : n < 16900)
    (h : ((List.range (g)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup))) (k - j)) = true) : ∃ i : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i) ∧ (k:ℤ) - g < i ∧ i ≤ k := by
  obtain ⟨j, hj, e⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, decide_eq_true_eq] at e
  have := List.mem_range.1 hj
  exact ⟨_, R_of_mask n0 small e.2, by omega, by omega⟩

lemma above_sound {n g k : ℕ} (n0 : 0 < n) (small : n < 16900)
    (h : ((List.range (g)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (n) % d == 0)).flatMap (fun d => [d, (n) / d])).filter (fun d => !(d == (n)))).dedup))) (k + j)) = true) : ∃ i : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = i) ∧ (k:ℤ) ≤ i ∧ i < (k:ℤ) + g := by
  obtain ⟨j, hj, e⟩ := List.any_eq_true.1 h
  have := List.mem_range.1 hj
  exact ⟨_, R_of_mask n0 small e, by omega, by omega⟩

lemma good_row {m a L g h : ℕ} (H : (decide (0 < m ∧ m * 3^a < 16900 ∧ m % 3 ≠ 0 ∧ 1 ≤ L ∧ L ≤ 70 ∧ 1 ≤ g ∧ 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup)) >>> L) % 2^((((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 - 2*L) = 2^((((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 - 2*L) - 1 ∧ 3^(a+1)*h + 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 ∧ m*3^a + 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 3^(a+1)*(((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup).sum + 1) && ((List.range L).all fun k => ((List.range (g)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup))) (k - j)) && ((List.range (g)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup).sum).all fun k => ((List.range (h)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup))) (k - j)))) = true) (i : ℕ) :
    (1 ≤ (L:ℤ) ∧ 1 ≤ (g:ℤ) ∧ 0 < m*3^(a+i) ∧ (∀ yy : ℤ, (L:ℤ) ≤ yy → yy ≤ (∑ d ∈ (m*3^(a+i)).properDivisors, (d:ℤ)) - (L:ℤ) → (∃ ss ⊆ (m*3^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (m*3^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - (g:ℤ) < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (m*3^(a+i)).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + (g:ℤ))) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨m0, small, m3, L1, _, g1, PL, central, w, o⟩, ends⟩, gapm⟩ := H
  have p0 : 0 < 3^a := by positivity
  have n0 : 0 < m*3^a := Nat.mul_pos m0 p0
  have msmall : m < 16900 := lt_of_le_of_lt (Nat.le_mul_of_pos_right m p0) small
  have e := P_dv n0 small
  have em := P_dv m0 msmall
  have G : (1 ≤ (L:ℤ) ∧ 1 ≤ (g:ℤ) ∧ 0 < m*3^a ∧ (∀ yy : ℤ, (L:ℤ) ≤ yy → yy ≤ (∑ d ∈ (m*3^a).properDivisors, (d:ℤ)) - (L:ℤ) → (∃ ss ⊆ (m*3^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (m*3^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - (g:ℤ) < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (m*3^a).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + (g:ℤ))) := by
    refine ⟨by omega, by omega, n0, ?_, ?_, ?_⟩
    · intro y y0 y1
      rw [e] at y1
      lift y to ℕ using (by omega)
      apply R_of_mask n0 small
      have t := congrArg (fun z => Nat.testBit z (y - L)) central
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at t
      have lt : y - L < (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 - 2*L := by omega
      rw [show L + (y - L) = y by omega] at t
      simpa [lt] using t
    · intro k k0 k1
      lift k to ℕ using k0
      have t := List.all_eq_true.1 ends k (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at t
      exact below_sound n0 small t.1
    · intro k k0 k1
      lift k to ℕ using k0
      have t := List.all_eq_true.1 ends k (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at t
      exact above_sound n0 small t.2
  refine (good_pow (h := (h:ℤ)) Nat.prime_three (fun d => m3 (Nat.mod_eq_zero_of_dvd d)) m0 G
    ?_ ?_ ?_ i).1
  · intro k k0 k1
    rw [em] at k1
    lift k to ℕ using k0
    exact below_sound m0 msmall (List.all_eq_true.1 gapm k (List.mem_range.2 (by omega)))
  · rw [e]; exact_mod_cast w
  · rw [e, em]; exact_mod_cast o

lemma row_le {m a L g h : ℕ} (H : (decide (0 < m ∧ m * 3^a < 16900 ∧ m % 3 ≠ 0 ∧ 1 ≤ L ∧ L ≤ 70 ∧ 1 ≤ g ∧ 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup)) >>> L) % 2^((((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 - 2*L) = 2^((((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 - 2*L) - 1 ∧ 3^(a+1)*h + 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 1 ∧ m*3^a + 2*L ≤ (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup).sum + 3^(a+1)*(((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup).sum + 1) && ((List.range L).all fun k => ((List.range (g)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup))) (k - j)) && ((List.range (g)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m*3^a) % d == 0)).flatMap (fun d => [d, (m*3^a) / d])).filter (fun d => !(d == (m*3^a)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup).sum).all fun k => ((List.range (h)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (m) % d == 0)).flatMap (fun d => [d, (m) / d])).filter (fun d => !(d == (m)))).dedup))) (k - j)))) = true) : L ≤ 70 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  exact H.1.1.2.2.2.2.1

/-- Every chain certifies its cofactor. -/
lemma chain_good {T : List (ℕ×ℕ×ℕ×ℕ)}
    (hT : ∀ t ∈ T, (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true) {L g b : ℕ}
    (c : ∀ C : ℕ → Prop, (∀ m a, (m,a,L,g) ∈ T → ∀ i, C (m*3^(a+i))) →
      (∀ n p k, C n → p.Prime → ¬ p ∣ n → p*g + 2*L ≤ (∑ d ∈ n.properDivisors, d) + 1 →
        n + 2*L ≤ (p+1) * (∑ d ∈ n.properDivisors, d) + 1 → C (n*p^(k+1))) → C b) :
    (1 ≤ (L:ℤ) ∧ 1 ≤ (g:ℤ) ∧ 0 < b ∧ (∀ yy : ℤ, (L:ℤ) ≤ yy → yy ≤ (∑ d ∈ (b).properDivisors, (d:ℤ)) - (L:ℤ) → (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - (g:ℤ) < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + (g:ℤ))) ∧ L ≤ 70 := by
  refine c (fun n => (1 ≤ (L:ℤ) ∧ 1 ≤ (g:ℤ) ∧ 0 < n ∧ (∀ yy : ℤ, (L:ℤ) ≤ yy → yy ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) - (L:ℤ) → (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - (g:ℤ) < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (n).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + (g:ℤ))) ∧ L ≤ 70) ?_ ?_
  · intro m a mem i
    have ok := hT _ mem
    exact ⟨good_row ok i, row_le ok⟩
  · rintro n p k ⟨G, le⟩ hp hn w o
    refine ⟨?_, le⟩
    have w' : (p:ℤ)*g + 2*L ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) + 1 := by
      have t := (Nat.cast_le (α := ℤ)).2 w
      push_cast at t; linarith only [t]
    have o' : (n:ℤ) + 2*L ≤ (∑ d ∈ (n).properDivisors, (d:ℤ)) + p*(∑ d ∈ (n).properDivisors, (d:ℤ)) + 1 := by
      have t := (Nat.cast_le (α := ℤ)).2 o
      push_cast at t; linarith only [t]
    have t := good_pow (a := 0) (h := (g:ℤ)) hp hn G.2.2.1
      (by simpa only [pow_zero, mul_one] using G) (good_gap G)
      (by simpa only [pow_zero, mul_one, zero_add, pow_one] using w')
      (by simpa only [pow_zero, mul_one, zero_add, pow_one] using o') (k+1)
    simpa only [zero_add] using t.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_0 : ∀ t ∈ ([(35,1,18,2),(35,2,3,2),(55,2,23,2),(65,2,36,2),(65,3,12,2),(85,3,12,2),(95,2,57,2),(95,3,27,2),(115,3,35,2),(145,3,68,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(35,1,18,2),(35,2,3,2),(55,2,23,2),(65,2,36,2),(65,3,12,2),(85,3,12,2),(95,2,57,2),(95,3,27,2),(115,3,35,2),(145,3,68,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_1 : ∀ t ∈ ([(155,3,39,2),(175,1,18,2),(175,2,3,2),(275,1,23,2),(325,2,12,2),(425,2,12,2),(475,2,12,2),(575,2,23,2),(605,2,23,2),(725,2,37,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(155,3,39,2),(175,1,18,2),(175,2,3,2),(275,1,23,2),(325,2,12,2),(425,2,12,2),(475,2,12,2),(575,2,23,2),(605,2,23,2),(725,2,37,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_2 : ∀ t ∈ ([(775,2,68,2),(845,2,36,2),(935,1,14,2),(935,2,8,2),(715,1,11,2),(715,2,8,2),(1045,1,14,2),(1045,2,8,2),(1105,1,28,4),(1105,2,12,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(775,2,68,2),(845,2,36,2),(935,1,14,2),(935,2,8,2),(715,1,11,2),(715,2,8,2),(1045,1,14,2),(1045,2,8,2),(1105,1,28,4),(1105,2,12,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_3 : ∀ t ∈ ([(1235,1,50,4),(1235,2,12,2),(1265,1,26,2),(1265,2,23,2),(1495,1,65,4),(1495,2,12,2),(1595,1,29,2),(1595,2,23,2),(1225,1,18,2),(1225,2,3,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(1235,1,50,4),(1235,2,12,2),(1265,1,26,2),(1265,2,23,2),(1495,1,65,4),(1495,2,12,2),(1595,1,29,2),(1595,2,23,2),(1225,1,18,2),(1225,2,3,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_4 : ∀ t ∈ ([(245,2,3,2),(1015,1,18,2),(1015,2,3,2),(1085,1,18,2),(1085,2,3,2),(1295,2,3,2),(1435,1,18,2),(1435,2,3,2),(1505,1,18,2),(1505,2,3,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(245,2,3,2),(1015,1,18,2),(1015,2,3,2),(1085,1,18,2),(1085,2,3,2),(1295,2,3,2),(1435,1,18,2),(1435,2,3,2),(1505,1,18,2),(1505,2,3,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows5_5 : ∀ t ∈ ([(1645,1,18,2),(1645,2,3,2),(1885,1,65,4),(2405,1,65,4),(1625,1,52,4),(1625,2,12,2),(1375,1,23,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(1645,1,18,2),(1645,2,3,2),(1885,1,65,4),(2405,1,65,4),(1625,1,52,4),(1625,2,12,2),(1375,1,23,2)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

lemma rows5 : ∀ t ∈ ([(35,1,18,2),(35,2,3,2),(55,2,23,2),(65,2,36,2),(65,3,12,2),(85,3,12,2),(95,2,57,2),(95,3,27,2),(115,3,35,2),(145,3,68,2)] ++ [(155,3,39,2),(175,1,18,2),(175,2,3,2),(275,1,23,2),(325,2,12,2),(425,2,12,2),(475,2,12,2),(575,2,23,2),(605,2,23,2),(725,2,37,2)] ++ [(775,2,68,2),(845,2,36,2),(935,1,14,2),(935,2,8,2),(715,1,11,2),(715,2,8,2),(1045,1,14,2),(1045,2,8,2),(1105,1,28,4),(1105,2,12,2)] ++ [(1235,1,50,4),(1235,2,12,2),(1265,1,26,2),(1265,2,23,2),(1495,1,65,4),(1495,2,12,2),(1595,1,29,2),(1595,2,23,2),(1225,1,18,2),(1225,2,3,2)] ++ [(245,2,3,2),(1015,1,18,2),(1015,2,3,2),(1085,1,18,2),(1085,2,3,2),(1295,2,3,2),(1435,1,18,2),(1435,2,3,2),(1505,1,18,2),(1505,2,3,2)] ++ [(1645,1,18,2),(1645,2,3,2),(1885,1,65,4),(2405,1,65,4),(1625,1,52,4),(1625,2,12,2),(1375,1,23,2)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_append.1 ht with ht | ht
        · rcases List.mem_append.1 ht with ht | ht
          · exact rows5_0 t ht
          · exact rows5_1 t ht
        · exact rows5_2 t ht
      · exact rows5_3 t ht
    · exact rows5_4 t ht
  · exact rows5_5 t ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows0_0 : ∀ t ∈ ([(77,2,60,3),(77,3,27,3),(91,3,19,3),(119,3,24,3),(133,3,46,3),(161,3,19,3),(203,3,27,3),(143,4,69,5),(539,2,27,3),(637,2,37,3)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(77,2,60,3),(77,3,27,3),(91,3,19,3),(119,3,24,3),(133,3,46,3),(161,3,19,3),(203,3,27,3),(143,4,69,5),(539,2,27,3),(637,2,37,3)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows0_1 : ∀ t ∈ ([(833,2,45,3),(847,2,60,3),(931,2,56,3),(1127,2,47,3),(1001,1,31,3),(1001,2,7,3),(1309,1,68,3),(1309,2,7,3),(1463,1,50,3),(1463,2,7,3)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(833,2,45,3),(847,2,60,3),(931,2,56,3),(1127,2,47,3),(1001,1,31,3),(1001,2,7,3),(1309,1,68,3),(1309,2,7,3),(1463,1,50,3),(1463,2,7,3)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rows0_2 : ∀ t ∈ ([(1547,1,37,3),(1547,2,16,3),(1729,1,19,3),(1421,2,56,3)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  have h : ([(1547,1,37,3),(1547,2,16,3),(1729,1,19,3),(1421,2,56,3)] : List (ℕ×ℕ×ℕ×ℕ)).all (fun t =>
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j))))) = true := by decide +kernel
  exact List.all_eq_true.1 h

lemma rows0 : ∀ t ∈ ([(77,2,60,3),(77,3,27,3),(91,3,19,3),(119,3,24,3),(133,3,46,3),(161,3,19,3),(203,3,27,3),(143,4,69,5),(539,2,27,3),(637,2,37,3)] ++ [(833,2,45,3),(847,2,60,3),(931,2,56,3),(1127,2,47,3),(1001,1,31,3),(1001,2,7,3),(1309,1,68,3),(1309,2,7,3),(1463,1,50,3),(1463,2,7,3)] ++ [(1547,1,37,3),(1547,2,16,3),(1729,1,19,3),(1421,2,56,3)] : List (ℕ×ℕ×ℕ×ℕ)),
    (decide (0 < t.1 ∧ t.1 * 3^t.2.1 < 16900 ∧ t.1 % 3 ≠ 0 ∧ 1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 70 ∧ 1 ≤ t.2.2.2 ∧ 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup)) >>> t.2.2.1) % 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) = 2^((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) - 1 ∧ 3^(t.2.1+1)*(((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)) + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 ∧ t.1*3^t.2.1 + 2*t.2.2.1 ≤ (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 3^(t.2.1+1)*(((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum + 1) && ((List.range t.2.2.1).all fun k => ((List.range (t.2.2.2)).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k - j)) && ((List.range (t.2.2.2)).any fun j => Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup))) (k + j))) && ((List.range (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup).sum).all fun k => ((List.range ((((((((List.range 130).filter (fun d => (t.1*3^t.2.1) % d == 0)).flatMap (fun d => [d, (t.1*3^t.2.1) / d])).filter (fun d => !(d == (t.1*3^t.2.1)))).dedup).sum + 1 - 2*t.2.2.1) / 3^(t.2.1+1)))).any fun j => decide (j ≤ k) && Nat.testBit ((List.foldr (fun d m : ℕ => m ||| (m <<< d)) 1 (((((List.range 130).filter (fun d => (t.1) % d == 0)).flatMap (fun d => [d, (t.1) / d])).filter (fun d => !(d == (t.1)))).dedup))) (k - j)))) = true := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · rcases List.mem_append.1 ht with ht | ht
    · exact rows0_0 t ht
    · exact rows0_1 t ht
  · exact rows0_2 t ht

/-- A pseudoperfect certificate, complemented, represents the excess. -/
lemma excess_of_pp {n : ℕ} (certificate : n.Pseudoperfect) :
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ (sigma 1 n : ℤ) - 2 * (n : ℤ)),
      (∑ d ∈ s, (d : ℤ)) = (sigma 1 n : ℤ) - 2 * (n : ℤ) := by
  obtain ⟨n0, chosen, sub, amount⟩ := certificate
  have amount' : (∑ d ∈ chosen, (d : ℤ)) = n := by
    have t := congrArg (Nat.cast : ℕ → ℤ) amount
    push_cast at t; exact t
  have total : (sigma 1 n : ℤ) = (∑ d ∈ (n).properDivisors, (d:ℤ)) + n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]; exact sum_divs n0
  have split := Finset.sum_sdiff sub (f := fun d : ℕ => (d : ℤ))
  have rest : (∑ d ∈ n.properDivisors \ chosen, (d : ℤ)) = (sigma 1 n : ℤ) - 2 * (n : ℤ) := by
    linarith only [amount', total, split]
  refine ⟨_, ?_, rest⟩
  intro d hd
  refine Finset.mem_filter.mpr ⟨Finset.sdiff_subset hd, ?_⟩
  rw [← rest]
  exact Finset.single_le_sum (f := fun x : ℕ => (x : ℤ)) (fun x _ => Int.natCast_nonneg x) hd

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 b q bp hq q3 cop largest
  dsimp only
  intro size odd ab prim three uncovered missing divides positive bad
  apply excess_of_pp
  by_cases small : sigma 1 (b*q) < 2*(b*q) + 70
  · exact h1 b q bp hq q3 cop largest size odd ab prim three uncovered small
  have large : 2*(b*q) + 70 ≤ sigma 1 (b*q) := by omega
  have large' : (2:ℤ)*((b*q : ℕ):ℤ) + 70 ≤ (sigma 1 (b*q) : ℤ) := by exact_mod_cast large
  have no : ∀ L g : ℕ, (1 ≤ (L:ℤ) ∧ 1 ≤ (g:ℤ) ∧ 0 < b ∧ (∀ yy : ℤ, (L:ℤ) ≤ yy → yy ≤ (∑ d ∈ (b).properDivisors, (d:ℤ)) - (L:ℤ) → (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = yy)) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk - (g:ℤ) < zz ∧ zz ≤ kk) ∧ (∀ kk : ℤ, 0 ≤ kk → kk < (L:ℤ) → ∃ zz : ℤ, (∃ ss ⊆ (b).properDivisors, (∑ dd ∈ ss, (dd:ℤ)) = zz) ∧ kk ≤ zz ∧ zz < kk + (g:ℤ))) ∧ L ≤ 70 →
      ∑ d ∈ b.properDivisors, d < (2*g+1)*(2*L+8*g+8) ∨
        b < (∑ d ∈ b.properDivisors, d) + 2 := by
    rintro L g ⟨G, le⟩
    by_contra! con
    have c1 : (2*(g:ℤ)+1)*(2*L+8*g+8) ≤ (∑ d ∈ (b).properDivisors, (d:ℤ)) := by
      have t := (Nat.cast_le (α := ℤ)).2 con.1
      push_cast at t; exact t
    have c2 : (∑ d ∈ (b).properDivisors, (d:ℤ)) + 2 ≤ (b:ℤ) := by
      have t := (Nat.cast_le (α := ℤ)).2 con.2
      push_cast at t; exact t
    have t := (bad L g G.1 G.2.1 c1 (by linarith only [c2]) G.2.2.2.1 (good_gap G)).1
    omega
  by_cases five : 5 ∣ b
  · exact h2 b q bp hq q3 cop largest size odd ab prim three uncovered large five
      fun L g c => no L g (chain_good rows5 c)
  · exact h3 b q bp hq q3 cop largest size odd ab prim three uncovered large five
      fun L g c => no L g (chain_good rows0 c)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R2
