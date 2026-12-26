import OMAReductions.R_oeis_a302987_R1

-- Reduction oeis-a302987.R1.H2.R1 of step oeis-a302987.R1.H2
-- Credit: @Genbox

/-!
Write p+3 = 2 d m with d = q^e an exact prime power and e ≥ 2.
The base-3 Wieferich observation in desk note #1993855 extends to the
entire prime power. In particular 3^d = 3 modulo d. This replaces the
original exponent by 2m and bounds d, hence p, for each fixed m.

In the opposite direction Euler reduces m to m - φ(m) in the exponent
modulo m. When m is prime this leaves the symmetric pair of tests
d ∣ 3^(2m)+81 and m ∣ 3^(2d)+81.
-/

namespace OMA.R_oeis_a302987_R1_H2_R1

private lemma euler {d : ℕ} (h : Nat.Coprime 3 d) : (3 : ZMod d) ^ d.totient = 1 := by
  obtain ⟨x, hx⟩ := (ZMod.isUnit_iff_coprime 3 d).mpr h
  have ht := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) (ZMod.pow_totient x)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, hx] at ht
  push_cast at ht
  exact ht

private lemma shifted {p d : ℕ} (hd : d ∣ p + 3) (hit : p + 3 ∣ 3 ^ p + 3) :
    (3 : ZMod d) ^ (p + 3) = -((3 : ZMod d) ^ 4) := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hit)
  push_cast at h
  rw [pow_add, add_eq_zero_iff_eq_neg.mp h]
  ring

private lemma lift_power {p q e m : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (he : 2 ≤ e) (eq : p + 3 = 2 * q ^ e * m) (hit : p + 3 ∣ 3 ^ p + 3) :
    (3 : ZMod (q ^ e)) ^ (q - 1) = 1 ∧ q ^ e ∣ 3 ^ (2 * m) + 81 := by
  let d := q ^ e
  let x : ZMod d := 3
  have qbig : 3 < q := by have := hq.two_le; omega
  have cop : Nat.Coprime 3 q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) qbig)).symm
  have hd : d ∣ p + 3 := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hx : (x ^ (q - 1)) ^ d = 1 := by
    have hu := euler (cop.pow_right e)
    rw [Nat.totient_prime_pow hq (by omega : 0 < e)] at hu
    have deq : d = q ^ (e - 1) * q := by
      unfold d
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    rw [← pow_mul, show (q - 1) * d =
      q ^ (e - 1) * (q - 1) * q by rw [deq]; ring, pow_mul]
    change ((3 : ZMod (q ^ e)) ^ (q ^ (e - 1) * (q - 1))) ^ q = 1
    rw [hu, one_pow]
  have sh : x ^ (p + 3) = -(x ^ 4) := shifted hd hit
  have four : (x ^ (q - 1)) ^ 4 = 1 := by
    have even : Even (q - 1) := Nat.even_iff.mpr (by omega)
    calc
      _ = (-(x ^ 4)) ^ (q - 1) := by rw [even.neg_pow, ← pow_mul, ← pow_mul, mul_comm]
      _ = (x ^ (p + 3)) ^ (q - 1) := by rw [sh]
      _ = ((x ^ (q - 1)) ^ d) ^ (2 * m) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, eq]
        unfold d
        ring_nf
      _ = 1 := by rw [hx, one_pow]
  have d4 : d % 4 = 1 := by
    unfold d
    rw [Nat.pow_mod, hq4, one_pow]; decide
  have wie : x ^ (q - 1) = 1 := by
    calc
      _ = (x ^ (q - 1)) ^ d := by
        conv_rhs => arg 2; rw [show d = 4 * (d / 4) + 1 by omega]
        rw [pow_succ, pow_mul, four, one_pow, one_mul]
      _ = 1 := hx
  have frob : x ^ q = x := by
    calc
      _ = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = x := by rw [wie, one_mul]
  have fix : ∀ i : ℕ, x ^ (q ^ i) = x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, frob]
  have reduced : x ^ (2 * m) = -(x ^ 4) := by
    rw [← sh, eq, show 2 * q ^ e * m = q ^ e * (2 * m) by ring, pow_mul x (q ^ e), fix]
  refine ⟨wie, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  change x ^ (2 * m) + 81 = 0
  rw [reduced]
  unfold x
  norm_num

private lemma other_side {p d m : ℕ} (cop : Nat.Coprime 3 m)
    (eq : p + 3 = 2 * d * m) (hit : p + 3 ∣ 3 ^ p + 3) :
    m ∣ 3 ^ (2 * d * (m - m.totient)) + 81 := by
  have sh := shifted (show m ∣ p + 3 by rw [eq]; exact dvd_mul_left _ _) hit
  have split : p + 3 = 2 * d * (m - m.totient) + m.totient * (2 * d) := by
    rw [eq, mul_comm m.totient, ← mul_add, Nat.sub_add_cancel (Nat.totient_le _)]
  rw [split, pow_add, pow_mul (3 : ZMod m) m.totient, euler cop, one_pow, mul_one] at sh
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [sh]
  norm_num

/-- Prime cofactors passing the two short congruences. -/
def H1 : Prop :=
  {m : ℕ | m.Prime ∧ ∃ q e : ℕ, q.Prime ∧ q % 4 = 1 ∧ 2 ≤ e ∧ ¬q ∣ m ∧
    (2 * q ^ e * m - 3).Prime ∧ (3 : ZMod (q ^ e)) ^ (q - 1) = 1 ∧
    q ^ e ∣ 3 ^ (2 * m) + 81 ∧ m ∣ 3 ^ (2 * q ^ e) + 81}.Finite

/-- Remaining cofactors, using the totient defect in the second test. -/
def H2 : Prop :=
  {m : ℕ | ¬m.Prime ∧ ∃ q e : ℕ, q.Prime ∧ q % 4 = 1 ∧ 2 ≤ e ∧ ¬q ∣ m ∧
    (2 * q ^ e * m - 3).Prime ∧ (3 : ZMod (q ^ e)) ^ (q - 1) = 1 ∧
    q ^ e ∣ 3 ^ (2 * m) + 81 ∧ m ∣ 3 ^ (2 * q ^ e * (m - m.totient)) + 81}.Finite


theorem main : H1 → H2 → OMA.R_oeis_a302987_R1.H2 := by
  intro hp hc
  unfold H1 at hp
  unfold H2 at hc
  obtain ⟨B, bound⟩ := (hp.union hc).bddAbove
  refine (Set.finite_Iic (2 * (3 ^ (2 * B) + 81) * B)).subset ?_
  intro p h
  obtain ⟨necessary, nsq, hit⟩ := h
  change p.Prime ∧ 7 < p ∧ p % 8 = 7 ∧ 2 ≤ ((p + 3) / 2).primeFactors.card ∧
    ∀ q ∈ ((p + 3) / 2).primeFactors, q % 4 = 1 ∧ (3 : ZMod q) ^ (p - 1) = -1 at necessary
  obtain ⟨prime, big, rem, _, localData⟩ := necessary
  change ¬Squarefree ((p + 3) / 2) at nsq
  rw [Nat.squarefree_iff_prime_squarefree] at nsq
  push Not at nsq
  obtain ⟨q, hq, hd⟩ := nsq
  have div : q ∣ (p + 3) / 2 := (dvd_mul_right q q).trans hd
  have hq4 := (localData q (Nat.mem_primeFactors.mpr ⟨hq, div, by omega⟩)).1
  obtain ⟨r, hr⟩ := hd
  have rn : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; omega
  obtain ⟨a, m, hqm, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd rn q hq.ne_one
  let e := a + 2
  have eq : p + 3 = 2 * q ^ e * m := calc
    _ = 2 * ((p + 3) / 2) := by omega
    _ = _ := by rw [hr, hm]; unfold e; ring
  obtain ⟨wie, short⟩ := lift_power hq hq4 (by unfold e; omega) eq hit
  have cop : Nat.Coprime 3 m := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h3
    have d3 : 3 ∣ p + 3 := eq.symm ▸ (dvd_mul_of_dvd_right h3 (2 * q ^ e))
    rcases prime.eq_one_or_self_of_dvd 3 (by omega) with bad | bad <;> omega
  have other := other_side cop eq hit
  have pr : (2 * q ^ e * m - 3).Prime := by rw [← eq, Nat.add_sub_cancel]; exact prime
  have le : m ≤ B := by
    apply bound
    by_cases pm : m.Prime
    · rw [Nat.totient_prime pm, show m - (m - 1) = 1 by have := pm.two_le; omega, mul_one] at other
      exact Or.inl ⟨pm, q, e, hq, hq4, by unfold e; omega, hqm, pr, wie, short, other⟩
    · exact Or.inr ⟨pm, q, e, hq, hq4, by unfold e; omega, hqm, pr, wie, short, other⟩
  have powBound : q ^ e ≤ 3 ^ (2 * B) + 81 :=
    (Nat.le_of_dvd (by positivity) short).trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_le_mul_left 2 le)) 81)
  change p ≤ _
  calc
    p ≤ p + 3 := by omega
    _ = _ := eq
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 powBound) le

end OMA.R_oeis_a302987_R1_H2_R1
