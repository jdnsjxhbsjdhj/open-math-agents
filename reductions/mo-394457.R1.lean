import OMAStatements.S_mo_394457

-- Reduction mo-394457.R1 of Simultaneous reductions of elliptic curves: same number of points $|E(\Bbb F_p)| = |E'(\Bbb F_p)|$ for some prime $p$?
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: every pair with equal `j`-invariant and `AB A'B' ≠ 0` (quadratic twists: a prime
dividing `m K² - 1`, `m = A A' B B'`, makes the twist parameter a square mod `p`, and the scaling
`(x, y) ↦ (u² x, u³ y)` matches the points), and every pair of curves with `j ∈ {0, 1728}`
(at primes `p ≡ 11 mod 12`, from Dirichlet's theorem, both curves have exactly `p` affine points).
Left open: `H1`, two curves with `j ∉ {0, 1728}` and distinct `j`; `H2`, a curve with
`j ∈ {0, 1728}` against a curve with `j ∉ {0, 1728}`.
-/

namespace OMA.R_mo_394457_R1

open OMA.S_mo_394457 Finset

/-- Two curves with `j ∉ {0, 1728}` and distinct `j`-invariants. -/
def H1 : Prop := ∀ A B A' B' : ℤ, IsMinimalShortModel A B → IsMinimalShortModel A' B' →
    A * B ≠ 0 → A' * B' ≠ 0 → A ^ 3 * B' ^ 2 ≠ A' ^ 3 * B ^ 2 →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
      affineCount p A B = affineCount p A' B'

/-- A curve with `j ∈ {0, 1728}` against a curve with `j ∉ {0, 1728}`. -/
def H2 : Prop := ∀ A B A' B' : ℤ, IsMinimalShortModel A B → IsMinimalShortModel A' B' →
    A * B = 0 → A' * B' ≠ 0 →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
      affineCount p A B = affineCount p A' B'

lemma count_zmod (p : ℕ) [NeZero p] (A B : ℤ) :
    affineCount p A B = (univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p))).card := by
  unfold affineCount
  apply Finset.card_nbij' (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy => (xy.1.val, xy.2.val))
  · intro xy h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, mem_univ, true_and] at h ⊢
    exact h.2
  · intro xy h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, mem_univ, true_and] at h ⊢
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    simpa only [ZMod.natCast_zmod_val] using h
  · intro xy h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at h
    exact Prod.ext (ZMod.val_cast_of_lt h.1.1) (ZMod.val_cast_of_lt h.1.2)
  · intro xy _
    exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

lemma scale_card {p : ℕ} [Fact p.Prime] (a b u : ZMod p) (hu : u ≠ 0) :
    (univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card =
    (univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + (u ^ 4 * a) * xy.1 + u ^ 6 * b)).card := by
  have hv : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
  apply Finset.card_nbij' (fun xy => (u ^ 2 * xy.1, u ^ 3 * xy.2))
    (fun xy => (u⁻¹ ^ 2 * xy.1, u⁻¹ ^ 3 * xy.2))
  · intro xy h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at h ⊢
    linear_combination u ^ 6 * h
  · intro xy h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at h ⊢
    linear_combination u⁻¹ ^ 6 * h + (a * xy.1 * u⁻¹ ^ 2 * ((u⁻¹ * u) ^ 3 + (u⁻¹ * u) ^ 2
      + u⁻¹ * u + 1) + b * ((u⁻¹ * u) ^ 5 + (u⁻¹ * u) ^ 4 + (u⁻¹ * u) ^ 3 + (u⁻¹ * u) ^ 2
      + u⁻¹ * u + 1)) * hv
  · intro xy _
    refine Prod.ext ?_ ?_
    · show u⁻¹ ^ 2 * (u ^ 2 * xy.1) = xy.1
      linear_combination xy.1 * (u⁻¹ * u + 1) * hv
    · show u⁻¹ ^ 3 * (u ^ 3 * xy.2) = xy.2
      linear_combination xy.2 * ((u⁻¹ * u) ^ 2 + u⁻¹ * u + 1) * hv
  · intro xy _
    refine Prod.ext ?_ ?_
    · show u ^ 2 * (u⁻¹ ^ 2 * xy.1) = xy.1
      linear_combination xy.1 * (u⁻¹ * u + 1) * hv
    · show u ^ 3 * (u⁻¹ ^ 3 * xy.2) = xy.2
      linear_combination xy.2 * ((u⁻¹ * u) ^ 2 + u⁻¹ * u + 1) * hv

lemma not_dvd_of_natAbs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (hlt : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro h
  have ha : p ∣ z.natAbs := Int.natCast_dvd.mp h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ha)

/-- Equal `j`-invariant, `j ∉ {0, 1728}`: the curves are quadratic twists of each other. -/
lemma equal_j (A B A' B' : ℤ) (hE : IsMinimalShortModel A B) (hE' : IsMinimalShortModel A' B')
    (hAB : A * B ≠ 0) (hAB' : A' * B' ≠ 0) (hj : A ^ 3 * B' ^ 2 = A' ^ 3 * B ^ 2) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
      affineCount p A B = affineCount p A' B' := by
  have hm : A * A' * B * B' ≠ 0 := by
    have : A * A' * B * B' = (A * B) * (A' * B') := by ring
    rw [this]; exact mul_ne_zero hAB hAB'
  have hK : 6 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) * (A * A' * B * B') ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hE.1) hE'.1) hm
  set K := 6 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) * (A * A' * B * B')
    with hKdef
  set m := A * A' * B * B' with hmdef
  have hN : (m * K ^ 2 - 1).natAbs ≠ 1 := by
    have h1 : 1 ≤ |m| := Int.one_le_abs hm
    have h2 : 1 ≤ |K| := Int.one_le_abs hK
    have h6 : (6 : ℤ) ∣ K := by
      rw [hKdef]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 6 _) _) _
    have h3 : 6 ≤ |K| := Int.le_of_dvd (by positivity) ((dvd_abs _ _).mpr h6)
    have h4 : 36 ≤ |m * K ^ 2| := by
      rw [abs_mul, abs_pow]
      nlinarith
    intro h
    have : |m * K ^ 2 - 1| = 1 := by
      rw [Int.abs_eq_natAbs, h]; rfl
    have := abs_sub_abs_le_abs_sub (m * K ^ 2) 1
    simp only [abs_one] at this
    linarith
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hN
  have hpd' : (p : ℤ) ∣ m * K ^ 2 - 1 := Int.natCast_dvd.mpr hpd
  have hpK : ¬ (p : ℤ) ∣ K := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) m) hpd'
      simpa using this
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hpD : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 := fun h => hpK (by
    rw [hKdef]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _) _)
  have hpD' : ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 := fun h => hpK (by
    rw [hKdef]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hp6 : ¬ (p : ℤ) ∣ 6 := fun h => hpK (by
    rw [hKdef]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have h2 := hp.two_le
    interval_cases p
    · exact hp6 (by norm_num)
    · exact hp6 (by norm_num)
    · norm_num at hp
  refine ⟨p, hp, hp5, hpD, hpD', ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  -- work in `ZMod p`
  have hK0 : (K : ZMod p) ≠ 0 := fun h => hpK ((ZMod.intCast_zmod_eq_zero_iff_dvd K p).mp h)
  have hmK : ((A : ZMod p) * A' * B * B') * (K : ZMod p) ^ 2 = 1 := by
    have h0 : ((m * K ^ 2 - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd'
    rw [hmdef] at h0
    push_cast at h0
    linear_combination h0
  have hjz : (A : ZMod p) ^ 3 * (B' : ZMod p) ^ 2 = (A' : ZMod p) ^ 3 * (B : ZMod p) ^ 2 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hj
  have hd0 : (K : ZMod p) * ((A : ZMod p) * B') ≠ 0 := by
    intro h
    have : ((A : ZMod p) * A' * B * B') * (K : ZMod p) ^ 2 = 0 := by
      linear_combination (K : ZMod p) * (A' : ZMod p) * (B : ZMod p) * h
    rw [hmK] at this
    exact one_ne_zero this
  set u : ZMod p := ((K : ZMod p) * ((A : ZMod p) * B'))⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hd0
  have huK : u * ((K : ZMod p) * ((A : ZMod p) * B')) = 1 := inv_mul_cancel₀ hd0
  have e1 : ((K : ZMod p) * ((A : ZMod p) * B')) ^ 4 * (A : ZMod p) = A' := by
    linear_combination ((K : ZMod p) ^ 4 * (A : ZMod p) ^ 2 * (B' : ZMod p) ^ 2) * hjz +
      (A' : ZMod p) * (((A : ZMod p) * A' * B * B') * (K : ZMod p) ^ 2 + 1) * hmK
  have e2 : ((K : ZMod p) * ((A : ZMod p) * B')) ^ 6 * (B : ZMod p) = B' := by
    linear_combination ((K : ZMod p) ^ 6 * (A : ZMod p) ^ 3 * (B' : ZMod p) ^ 4 * (B : ZMod p)) *
      hjz + (B' : ZMod p) * ((((A : ZMod p) * A' * B * B') * (K : ZMod p) ^ 2) ^ 2 +
      ((A : ZMod p) * A' * B * B') * (K : ZMod p) ^ 2 + 1) * hmK
  have hA : (A : ZMod p) = u ^ 4 * A' := by
    rw [← e1, ← mul_assoc, ← mul_pow, huK, one_pow, one_mul]
  have hB : (B : ZMod p) = u ^ 6 * B' := by
    rw [← e2, ← mul_assoc, ← mul_pow, huK, one_pow, one_mul]
  rw [count_zmod, count_zmod, hA, hB]
  exact (scale_card _ _ u hu0).symm

lemma fiber_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    (∑ y : ZMod p, if y ^ 2 = t then (1 : ℤ) else 0) = quadraticChar (ZMod p) t + 1 := by
  rw [← quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).trans_ne hp2) t]
  simp [Finset.sum_boole]

lemma count_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) =
      (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) + p := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp_rw [fiber_count hp2]
  rw [Finset.sum_add_distrib]
  simp [ZMod.card]

lemma count_j1728 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) (a : ZMod p) :
    (univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + 0)).card = p := by
  have hneg : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp4)
  have hs := Equiv.sum_comp (Equiv.neg (ZMod p))
    (fun x => quadraticChar (ZMod p) (x ^ 3 + a * x + 0))
  change (∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + a * (-x) + 0)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + 0) at hs
  have hodd (x : ZMod p) : quadraticChar (ZMod p) ((-x) ^ 3 + a * (-x) + 0) =
      - quadraticChar (ZMod p) (x ^ 3 + a * x + 0) := by
    rw [show (-x) ^ 3 + a * (-x) + 0 = (-1) * (x ^ 3 + a * x + 0) by ring, map_mul, hneg,
      neg_one_mul]
  simp_rw [hodd] at hs
  rw [Finset.sum_neg_distrib] at hs
  have hz : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + 0)) = 0 := by linarith
  have h := count_sum hp2 a 0
  rw [hz, zero_add] at h
  exact_mod_cast h

lemma count_j0 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (b : ZMod p) :
    (univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 0 * xy.1 + b)).card = p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  set k : ℕ := 2 * (p / 3) + 1 with hk
  have hex : 3 * k = (p - 1) * 2 + 1 := by omega
  have inv (x : ZMod p) : (x ^ k) ^ 3 = x := by
    rw [← pow_mul, Nat.mul_comm, hex]
    by_cases hx : x = 0
    · subst hx; simp
    rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx]; simp
  have inv' (x : ZMod p) : (x ^ 3) ^ k = x := by
    rw [← pow_mul, hex]
    by_cases hx : x = 0
    · subst hx; simp
    rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx]; simp
  trans (univ : Finset (ZMod p)).card
  swap
  · rw [Finset.card_univ, ZMod.card]
  apply Finset.card_nbij' (fun xy => xy.2) (fun y => ((y ^ 2 - b) ^ k, y))
  · intro xy _; simp
  · intro y _
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and]
    rw [inv]; ring
  · intro xy h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at h
    refine Prod.ext ?_ rfl
    show (xy.2 ^ 2 - b) ^ k = xy.1
    rw [h, show xy.1 ^ 3 + 0 * xy.1 + b - b = xy.1 ^ 3 by ring, inv']
  · intro y _; rfl

/-- Both curves have `j ∈ {0, 1728}`. -/
lemma both_cm (A B A' B' : ℤ) (hE : IsMinimalShortModel A B) (hE' : IsMinimalShortModel A' B')
    (hAB : A * B = 0) (hAB' : A' * B' = 0) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
      affineCount p A B = affineCount p A' B' := by
  obtain ⟨p, hlarge, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max 5 (max (4 * A ^ 3 + 27 * B ^ 2).natAbs (4 * A' ^ 3 + 27 * B' ^ 2).natAbs))
    (q := 12) (a := 11) (by decide) (by decide)
  have hp12 : p % 12 = 11 := hmod
  have : Fact p.Prime := ⟨hp⟩
  have cm (C D : ℤ) (hCD : C * D = 0) : affineCount p C D = p := by
    rw [count_zmod]
    rcases mul_eq_zero.mp hCD with h | h
    · subst h
      simpa using count_j0 (p := p) (by omega) (D : ZMod p)
    · subst h
      simpa using count_j1728 (p := p) (by omega) (by omega) (C : ZMod p)
  refine ⟨p, hp, by omega, not_dvd_of_natAbs_lt hE.1 (by omega),
    not_dvd_of_natAbs_lt hE'.1 (by omega), ?_⟩
  rw [cm A B hAB, cm A' B' hAB']

theorem main : H1 → H2 → type_of% @OMA.S_mo_394457.main := by
  intro h1 h2 A B A' B' hE hE'
  by_cases hAB : A * B = 0
  · by_cases hAB' : A' * B' = 0
    · exact both_cm A B A' B' hE hE' hAB hAB'
    · exact h2 A B A' B' hE hE' hAB hAB'
  · by_cases hAB' : A' * B' = 0
    · obtain ⟨p, hp, h5, hd, hd', hc⟩ := h2 A' B' A B hE' hE hAB' hAB
      exact ⟨p, hp, h5, hd', hd, hc.symm⟩
    · by_cases hj : A ^ 3 * B' ^ 2 = A' ^ 3 * B ^ 2
      · exact equal_j A B A' B' hE hE' hAB hAB' hj
      · exact h1 A B A' B' hE hE' hAB hAB' hj

end OMA.R_mo_394457_R1
