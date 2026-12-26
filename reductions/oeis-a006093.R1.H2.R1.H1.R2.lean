import OMAReductions.R_oeis_a006093_R1_H2_R1

/-!
# Second-order tests for reciprocal collisions

The signed numerator polynomial F admits a nonzero constant term.
A positive integer root d forces both divisibility by d at zero and a
second-order congruence at each negative prime from the first block
through the second, including primes in the gap.
-/

open Finset Polynomial OMA.S_oeis_a006093

namespace OMA.R_oeis_a006093_R1_H2_R1_H1_R2

/-- The second-order congruence follows directly by differentiating the
linear factor at a root. -/
theorem root_test (F : ℤ[X]) (d : ℤ) (hd : F.eval d = 0) (z : ℤ) :
    (d-z)^2 ∣ F.eval z + (d-z) * F.derivative.eval z := by
  obtain ⟨G, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (show F.IsRoot d from hd)
  refine ⟨-G.derivative.eval z, ?_⟩
  simp only [derivative_mul, map_sub, derivative_X, derivative_C, sub_zero, eval_add,
    eval_mul, eval_one, eval_sub, eval_X, eval_C]
  ring

/-- At zero, the same identity gives the complementary divisor and the
congruence of its negative with the derivative. -/
theorem complementary_divisor (F : ℤ[X]) (d : ℤ) (hd : F.eval d = 0) :
    ∃ c : ℤ, F.eval 0 = d * c ∧ d ∣ c + F.derivative.eval 0 := by
  obtain ⟨G,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (show F.IsRoot d from hd)
  refine ⟨-G.eval 0, ?_, -G.derivative.eval 0, ?_⟩ <;>
    simp only [derivative_mul, map_sub, derivative_X, derivative_C, sub_zero, eval_add,
      eval_mul, eval_one, eval_sub, eval_X, eval_C] <;> ring

/-- Clear denominators without choosing an order on the index set. -/
theorem clear_eval (A U : Finset ℕ) (h : A ⊆ U) (p : ℕ → ℕ) (d : ℕ)
    (hp : ∀ k : ℕ, 0 < p k) :
    let T (k : ℕ) : ℤ[X] := ∏ l ∈ U.erase k, (X + C (p l : ℤ))
    (((∑ k ∈ A, T k).eval d : ℤ) : ℚ) =
      (∏ l ∈ U, ((p l : ℚ) + d)) * ∑ k ∈ A, (1 : ℚ) / ((p k : ℚ) + d) := by
  dsimp only
  rw [eval_finsetSum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h0 : (p k : ℚ) + d ≠ 0 := by have := hp k; positivity
  rw [← Finset.prod_erase_mul U (fun l => (p l : ℚ) + d) (h hk), mul_assoc,
    mul_one_div_cancel h0, mul_one]
  simp only [eval_prod, eval_add, eval_X, eval_C, Int.cast_prod, Int.cast_add, Int.cast_natCast]
  exact Finset.prod_congr rfl fun _ _ => add_comm _ _

/-- A prime in one block cannot divide the unshifted signed numerator.
All but one term vanish in the corresponding residue field. -/
theorem constant_avoids (A B : Finset ℕ) (p : ℕ → ℕ)
    (hp : ∀ k, (p k).Prime) (hinj : Set.InjOn p ↑(A ∪ B : Finset ℕ))
    (i : ℕ) (hi : i ∈ A) (hi' : i ∉ B) :
    let T (k : ℕ) : ℤ[X] := ∏ l ∈ (A ∪ B).erase k, (X + C (p l : ℤ))
    let F := (∑ k ∈ A, T k) - ∑ k ∈ B, T k
    ¬ (p i : ℤ) ∣ F.eval 0 := by
  let U := A ∪ B
  have hu : i ∈ U := mem_union_left _ hi
  have : Fact (p i).Prime := ⟨hp i⟩
  dsimp only
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simp only [eval_sub, eval_finsetSum, eval_prod, eval_add, eval_X, eval_C, zero_add,
    Int.cast_sub, Int.cast_sum, Int.cast_prod, Int.cast_natCast, sub_eq_zero] at hz
  have kill (k : ℕ) (hk : k ≠ i) : (∏ l ∈ U.erase k, (p l : ZMod (p i))) = 0 := by
    apply Finset.prod_eq_zero (i := i) (mem_erase.mpr ⟨hk.symm,hu⟩)
    simp
  have left : (∑ k ∈ A, ∏ l ∈ U.erase k, (p l : ZMod (p i))) =
      ∏ l ∈ U.erase i, (p l : ZMod (p i)) := by
    exact sum_eq_single_of_mem i hi fun k _ hk => kill k hk
  have right : (∑ k ∈ B, ∏ l ∈ U.erase k, (p l : ZMod (p i))) = 0 :=
    sum_eq_zero fun k hk => kill k (fun h => hi' (h ▸ hk))
  have wrong := left.symm.trans (hz.trans right)
  refine (Finset.prod_ne_zero_iff.mpr ?_) wrong
  intro l hl hzero
  have hdiv := (ZMod.natCast_eq_zero_iff (p l) (p i)).mp hzero
  have he := (Nat.dvd_prime_two_le (hp l) (hp i).two_le).mp hdiv
  exact (mem_erase.mp hl).1 (hinj (mem_of_mem_erase hl) hu he.symm)

/-- The candidate is a unitary divisor of the constant term. -/
def H1 : Prop :=
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  ∀ i j s t : ℕ, 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
    let A := Icc i j
    let B := Icc s t
    let U := A ∪ B
    let T (k : ℕ) : ℤ[X] := ∏ l ∈ U.erase k, (X + C (p l : ℤ))
    let F := (∑ k ∈ A, T k) - ∑ k ∈ B, T k
    ∀ d ∈ (F.eval 0).natAbs.divisors, ∀ c : ℤ,
      F.eval 0 = d * c → (d : ℤ) ∣ c + F.derivative.eval 0 →
      (∀ k ∈ Icc i t, ((d : ℤ) + p k)^2 ∣
        F.eval (-(p k : ℤ)) + (d + (p k : ℤ)) * F.derivative.eval (-(p k : ℤ))) →
      p s - p i ≤ (t-s) * (p i+d) →
      (∀ k ∈ U, p k + d ∣ (U.erase k).lcm (fun l => p l - p k + (p k - p l))) →
      d.Coprime c.natAbs → F.eval (d : ℤ) = 0 →
      d = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10

/-- A shared prime divisor forces a square in the constant term
and a zero of the derivative modulo that prime. -/
def H2 : Prop :=
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  ∀ i j s t : ℕ, 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
    let A := Icc i j
    let B := Icc s t
    let U := A ∪ B
    let T (k : ℕ) : ℤ[X] := ∏ l ∈ U.erase k, (X + C (p l : ℤ))
    let F := (∑ k ∈ A, T k) - ∑ k ∈ B, T k
    ∀ d ∈ (F.eval 0).natAbs.divisors, ∀ c : ℤ,
      F.eval 0 = d * c → (d : ℤ) ∣ c + F.derivative.eval 0 →
      (∀ k ∈ Icc i t, ((d : ℤ) + p k)^2 ∣
        F.eval (-(p k : ℤ)) + (d + (p k : ℤ)) * F.derivative.eval (-(p k : ℤ))) →
      p s - p i ≤ (t-s) * (p i+d) →
      (∀ k ∈ U, p k + d ∣ (U.erase k).lcm (fun l => p l - p k + (p k - p l))) →
      (∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q ∣ c.natAbs ∧
        (q : ℤ)^2 ∣ F.eval 0 ∧ (q : ℤ) ∣ F.derivative.eval 0) →
      F.eval (d : ℤ) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a006093_R1_H2_R1.H1 := by
  intro regular singular d i j s t hd hi hij hjs hst lengths gap gaps eqn
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  let A := Icc i j
  let B := Icc s t
  let U := A ∪ B
  let T (k : ℕ) : ℤ[X] := ∏ l ∈ U.erase k, (X + C (p l : ℤ))
  let F := (∑ k ∈ A, T k) - ∑ k ∈ B, T k
  have hp (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pos (k : ℕ) : 0 < p k := (hp k).pos
  have inj : Set.InjOn p (↑U : Set ℕ) := by
    have positive (k : ℕ) (h : k ∈ U) : 0 < k := by
      simp only [U,A,B,mem_union,mem_Icc] at h
      omega
    intro a ha b hb e
    have h := Nat.nth_injective Nat.infinite_setOfPred_prime e
    have := positive a ha
    have := positive b hb
    omega
  have ha : i ∈ A := left_mem_Icc.mpr hij
  have hb : i ∉ B := by simp only [B,mem_Icc]; omega
  have nonzero : F.eval 0 ≠ 0 := by
    intro hz
    have avoid : ¬(p i : ℤ) ∣ F.eval 0 := constant_avoids A B p hp inj i ha hb
    exact avoid (by rw [hz]; exact dvd_zero _)
  have root : F.eval (d : ℤ) = 0 := by
    have e : (∑ k ∈ A, (1 : ℚ) / ((p k : ℚ) + d)) =
        (∑ k ∈ B, (1 : ℚ) / ((p k : ℚ) + d)) := by
      simpa only [intervalSum,A,B,p,Int.cast_natCast,pow_one] using eqn
    have ca := clear_eval A U (subset_union_left) p d pos
    have cb := clear_eval B U (subset_union_right) p d pos
    dsimp only at ca cb
    rw [e] at ca
    change ((∑ k ∈ A, T k) - ∑ k ∈ B, T k).eval (d : ℤ) = 0
    rw [eval_sub,sub_eq_zero]
    exact_mod_cast ca.trans cb.symm
  obtain ⟨c, prod, rem⟩ := complementary_divisor F d root
  have md : d ∈ (F.eval 0).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ⟨c,prod⟩, Int.natAbs_ne_zero.mpr nonzero⟩
  have anchors (k : ℕ) (_ : k ∈ Icc i t) : ((d : ℤ) + p k)^2 ∣
      F.eval (-(p k : ℤ)) + (d + (p k : ℤ)) * F.derivative.eval (-(p k : ℤ)) := by
    simpa only [sub_neg_eq_add] using root_test F d root (-(p k : ℤ))
  by_cases cop : d.Coprime c.natAbs
  · exact regular i j s t hi hij hjs hst lengths d md c prod rem anchors gap gaps cop root
  obtain ⟨q,hq,qd,qc⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
  have qd' : (q : ℤ) ∣ d := Int.natCast_dvd_natCast.mpr qd
  have qc' : (q : ℤ) ∣ c := Int.natCast_dvd.mpr qc
  have sq : (q : ℤ)^2 ∣ F.eval 0 := by
    rw [prod,pow_two]
    exact mul_dvd_mul qd' qc'
  have der : (q : ℤ) ∣ F.derivative.eval 0 :=
    (dvd_add_right qc').mp (qd'.trans rem)
  exact (singular i j s t hi hij hjs hst lengths d md c prod rem anchors gap gaps
    ⟨q,hq,qd,qc,sq,der⟩ root).elim

end OMA.R_oeis_a006093_R1_H2_R1_H1_R2
