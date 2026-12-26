import OMAStatements.S_oeis_a367182

-- Reduction oeis-a367182.R1 of OEIS A367182.
-- Credit: @bing2572770813-cell
-- Count cube-root rough values and subtract the off-diagonal bilinear contribution.
-- The diagonal is empty by the local obstruction below.

namespace OMA.R_oeis_a367182_R1

open OMA.S_oeis_a367182

def H1 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B, N < ((Finset.Ioc N (2 ^ N)).filter fun k =>
    let m := OMA.S_oeis_a367182.primorial k - Nat.nth Nat.Prime k
    1 < m ∧ m < m.minFac ^ 3).card

def H2 : Prop := by
  classical
  exact ∃ B : ℕ, ∀ N ≥ B, ((Finset.Ioc N (2 ^ N)).filter fun k =>
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ r < p ^ 2 ∧
      OMA.S_oeis_a367182.primorial k - Nat.nth Nat.Prime k = p * r).card ≤ N

lemma smaller_dvd {p k : ℕ} (hp : p.Prime) (hlt : p < Nat.nth Nat.Prime k) :
    p ∣ OMA.S_oeis_a367182.primorial k := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime p < k :=
    (Nat.nth_lt_nth hi).mp (by rw [Nat.nth_count hp]; exact hlt)
  unfold OMA.S_oeis_a367182.primorial
  simpa only [Nat.nth_count hp] using
    (Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hc))

lemma jacobi_witness {q : ℕ} (hq : Odd q) (hlarge : 8 < q) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ jacobiSym (-(d : ℤ)) (q - d) = -1 := by
  have hodd := Nat.odd_iff.mp hq
  have sq (n : ℕ) (hn : Odd n) : jacobiSym ((2 : ℤ) ^ 2) n = 1 :=
    jacobiSym.sq_one' (show Int.gcd 2 n = 1 from hn.coprime_two_left)
  have negTwo (n : ℕ) (hn : Odd n) (h : n % 8 = 5 ∨ n % 8 = 7) :
      jacobiSym (-2) n = -1 := by
    rw [jacobiSym.at_neg_two hn, ZMod.χ₈'_nat_eq_if_mod_eight,
        if_neg (by omega), if_neg (by omega)]
  by_cases h : q % 4 = 3
  · refine ⟨4, by decide, by omega, ?_⟩
    have ho : Odd (q - 4) := Nat.odd_iff.mpr (by omega)
    rw [show -((4 : ℕ) : ℤ) = -1 * 2 ^ 2 by norm_num, jacobiSym.mul_left,
        sq _ ho, mul_one, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four (by omega)]
  by_cases h' : q % 8 = 1
  · refine ⟨2, by decide, by omega, ?_⟩
    exact negTwo _ (Nat.odd_iff.mpr (by omega)) (by omega)
  · refine ⟨8, by decide, by omega, ?_⟩
    have ho : Odd (q - 8) := Nat.odd_iff.mpr (by omega)
    rw [show -((8 : ℕ) : ℤ) = -2 * 2 ^ 2 by norm_num, jacobiSym.mul_left,
        sq _ ho, mul_one]
    exact negTwo _ ho (by omega)

lemma nonsquare {k : ℕ} (hk : 8 < k) (hlt : Nat.nth Nat.Prime k < OMA.S_oeis_a367182.primorial k) :
    ¬ IsSquare (OMA.S_oeis_a367182.primorial k - Nat.nth Nat.Prime k) := by
  let q := Nat.nth Nat.Prime k
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hq : 8 < q := hk.trans_le ((Nat.nth_strictMono hi).id_le k)
  have hprime : Nat.Prime q := Nat.nth_mem_of_infinite hi k
  obtain ⟨d, hd, hdq, hj⟩ := jacobi_witness (hprime.odd_iff.mpr (by omega)) hq
  obtain ⟨p, hp, hpdiv, hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hpq : p < q := (Nat.le_of_dvd (by omega) hpdiv).trans_lt (by omega)
  have hP := (ZMod.natCast_eq_zero_iff _ p).mpr (smaller_dvd (k := k) hp hpq)
  have heq := (ZMod.natCast_eq_zero_iff _ p).mpr hpdiv
  rw [Nat.cast_sub hdq.le, sub_eq_zero] at heq
  rintro ⟨x, hx⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg
  refine ⟨(x : ZMod p), ?_⟩
  change OMA.S_oeis_a367182.primorial k - q = x * x at hx
  rw [Int.cast_neg, Int.cast_natCast, ← Nat.cast_mul, ← hx, Nat.cast_sub hlt.le, hP, heq, zero_sub]

-- Adapted to retain the ordered factors and exclude the diagonal.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b0a107d3c3d308c312739ffd0c118a0a462617c/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)
theorem semiprime_below_cube {m p : ℕ} (hm : 1 < m) (composite : ¬m.Prime)
    (lower : p ≤ m.minFac) (upper : m < p ^ 3) (hne : ¬ IsSquare m) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ b < a ^ 2 ∧ m = a * b := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨d, eq⟩ := Nat.minFac_dvd m
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := by omega
    rw [zero, Nat.mul_zero] at eq
    omega
  have nonunit : d ≠ 1 := by
    intro hd
    have same : m = m.minFac := by simpa only [hd, Nat.mul_one] using eq
    exact composite (same.symm ▸ prime)
  have dprime : d.Prime := by
    by_contra bad
    have dq := Nat.minFac_prime nonunit
    have divides : d ∣ m := ⟨m.minFac, eq.trans (Nat.mul_comm _ _)⟩
    have factor := Nat.minFac_le_of_dvd dq.two_le ((Nat.minFac_dvd d).trans divides)
    have square := Nat.minFac_sq_le_self positive bad
    have product : p * p^2 ≤ m.minFac * d :=
      Nat.mul_le_mul lower ((Nat.pow_le_pow_left (lower.trans factor) 2).trans square)
    have cubed : p^3 ≤ m := by
      calc
        p^3 = p * p^2 := by ring
        _ ≤ m.minFac * d := product
        _ = m := eq.symm
    exact (not_lt_of_ge cubed) upper

  have dvd : d ∣ m := ⟨m.minFac, eq.trans (Nat.mul_comm _ _)⟩
  have hd := Nat.minFac_le_of_dvd dprime.two_le dvd
  have hne' : m.minFac ≠ d := by
    intro h
    exact hne ⟨d, eq.trans (congrArg (fun z => z * d) h)⟩
  refine ⟨m.minFac, d, prime, dprime, lt_of_le_of_ne hd hne', ?_, eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a := m.minFac)
  rw [← eq, ← pow_succ']
  exact upper.trans_le (Nat.pow_le_pow_left lower 3)

lemma large_value {k : ℕ} (h : (OMA.S_oeis_a367182.primorial k - Nat.nth Nat.Prime k).Prime) :
    k < OMA.S_oeis_a367182.primorial k - Nat.nth Nat.Prime k := by
  let q := Nat.nth Nat.Prime k
  let m := OMA.S_oeis_a367182.primorial k - q
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hq : q.Prime := Nat.nth_mem_of_infinite hi k
  have hpos : 0 < m := h.pos
  have hlt : q < OMA.S_oeis_a367182.primorial k := Nat.sub_pos_iff_lt.mp hpos
  by_contra! hn
  have idx : ∀ i : ℕ, i < Nat.nth Nat.Prime i := by
    intro i
    induction i with
    | zero => rw [Nat.nth_prime_zero_eq_two]; decide
    | succ i ih => exact lt_of_le_of_lt ih ((Nat.nth_strictMono hi) i.lt_succ_self)
  have hmq' : m < q := lt_of_le_of_lt hn (idx k)
  have hdiv : m ∣ OMA.S_oeis_a367182.primorial k := smaller_dvd (k := k) h hmq'
  have hmq : m ∣ q := by
    rw [show OMA.S_oeis_a367182.primorial k = m + q from (Nat.sub_add_cancel hlt.le).symm] at hdiv
    exact Nat.dvd_add_self_left.mp hdiv
  exact hmq'.ne ((Nat.prime_dvd_prime_iff_eq h hq).mp hmq)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367182.main := by
  classical
  intro h1 h2
  obtain ⟨B, bound⟩ := h2
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨N, hN, hcount⟩ := h1 (max B (max 8 L))
  have low : B ≤ N := by omega
  by_contra hnone
  apply (not_le_of_gt hcount)
  refine le_trans (Finset.card_le_card ?_) (bound N low)
  intro k hk
  obtain ⟨hmem, hm, hc⟩ := Finset.mem_filter.mp hk
  have hkN := (Finset.mem_Ioc.mp hmem).1
  have hlt : Nat.nth Nat.Prime k < OMA.S_oeis_a367182.primorial k :=
    Nat.sub_pos_iff_lt.mp (lt_trans Nat.zero_lt_one hm)
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  apply semiprime_below_cube hm _ le_rfl hc (nonsquare (by omega) hlt)
  intro hp
  exact hnone ⟨_, ⟨hp, k, by omega, hlt, rfl⟩, lt_trans (by omega : L < k) (large_value hp)⟩

end OMA.R_oeis_a367182_R1
