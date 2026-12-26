import OMAReductions.R_mo_250801_R1

/-!
# A local test and doubled representations for Park's equation

Reduction mo-250801.R1.H1.R1 of the primitive unit case of KoaOkano (PR #115088).
Moussa El Najmi (@moussan), with Codex.
Source: Poo-Sung Park, https://mathoverflow.net/questions/250801

Theorem twice represents 2n by N_k + 2 N_k for all six k, where
N_k(x,y) = x² + k y². The proof is unconditional. It gives the ratio-two
family and proves the full universality statement in locopayjang's earlier
proposal (notes #1056047, #1056890, commit f769286d2cb79a3682d580073dc5e85fcb069e6f).
Their Gram construction with a unit coefficient motivated the comparison.
The final cyclic placements are adapted from that proposal.

Theorem lift_pairs allows two independent norms or twice-norms after
cancelling a shared factor. Binary reduction turns this into a congruence
test (root_pairs). At 8 an argument in the larger order of discriminant -8
instead gives a parity exception. The ratio three is treated separately.
Only the last theorem is conditional. The two remaining cases are stated
at the end of the file.

Sources for the classical forms and methods:
* bigdegenenergy, PR #294725, for (1,2,4,8) below. The (1,2,3,6) argument
  comes from our earlier fork commit 4b7dbbbfb0daa179a94bc32d0fb03fa6fab517b7.
* Liouville's (1,2,5,10), via norm-Euclidean methods of Deutsch and Fitzgerald.
  See R. W. Fitzgerald, Norm Euclidean Quaternionic Orders, Integers 11 (2011), A58,
  and Clark, Hicks, Thompson and Walters, Integers 12 (2012), A50, section 4.5.
* For background on the discriminant -7 form see P.-S. Park, Simple proofs
  for universal binary Hermitian lattices, https://arxiv.org/abs/0803.3695.
  We use a small-remainder argument with a parity adjustment.
* Prime descent and multiplication follow the approach of Mathlib's
  NumberTheory.SumFourSquares by Chris Hughes and contributors.
-/

namespace OMA.R_mo_250801_R1_H1_R1

-- The following six lemmas through universal_1248 are due to bigdegenenergy,
-- reductions/mo-250801.R3.lean (PR #294725), under the project license.

theorem sq_emod_two (z : ℤ) : z ^ 2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod z z 2]
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hz with h | h <;> rw [h] <;> norm_num

-- Pair two squares whose roots agree modulo 4, after a possible change of sign.
private theorem paired_squares (p q : ℤ)
    (h : (p - q) % 4 = 0 ∨ (p + q) % 4 = 0) :
    ∃ y w : ℤ, 2 * y ^ 2 + 8 * w ^ 2 = p ^ 2 + q ^ 2 := by
  have pairDiff (s t : ℤ) (hst : (s - t) % 4 = 0) :
      ∃ y w : ℤ, 2 * y ^ 2 + 8 * w ^ 2 = s ^ 2 + t ^ 2 := by
    have hy : 2 * ((s + t) / 2) = s + t := by omega
    have hw : 4 * ((s - t) / 4) = s - t := by omega
    refine ⟨(s + t) / 2, (s - t) / 4, ?_⟩
    nlinarith only [congrArg (fun j : ℤ => j ^ 2) hy, congrArg (fun j : ℤ => j ^ 2) hw]
  rcases h with h | h
  · exact pairDiff p q h
  · obtain ⟨y, w, hw⟩ := pairDiff p (-q) (by simpa [sub_neg_eq_add] using h)
    exact ⟨y, w, by simpa using hw⟩

private theorem combine_squares (m e p q : ℤ) (he : e % 2 = 0)
    (hpq : (p - q) % 4 = 0 ∨ (p + q) % 4 = 0) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      m ^ 2 + e ^ 2 + p ^ 2 + q ^ 2 := by
  obtain ⟨y, w, hw⟩ := paired_squares p q hpq
  have he' : 2 * (e / 2) = e := by omega
  refine ⟨m, y, e / 2, w, ?_⟩
  nlinarith only [hw, congrArg (fun j : ℤ => j ^ 2) he']

-- Among a majority triple of odd roots, any two can be paired after a sign change.
-- Among three even roots, two have the same residue modulo 4.
private theorem majority_squares (a b c d : ℤ) (hab : a % 2 ≠ b % 2)
    (hbc : b % 2 = c % 2) (hbd : b % 2 = d % 2) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  by_cases hb : b % 2 = 0
  · have hp : b % 4 = c % 4 ∨ b % 4 = d % 4 ∨ c % 4 = d % 4 := by omega
    rcases hp with h | h | h
    · have hpair := combine_squares a d b c (by omega) (Or.inl (by omega))
      simpa only [add_assoc, add_left_comm, add_comm] using hpair
    · have hpair := combine_squares a c b d (by omega) (Or.inl (by omega))
      simpa only [add_assoc, add_left_comm, add_comm] using hpair
    · exact combine_squares a b c d hb (Or.inl (by omega))
  · have hpair := combine_squares d a b c (by omega) (by omega)
    simpa only [add_assoc, add_left_comm, add_comm] using hpair

private theorem odd_four_squares (a b c d : ℤ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 1) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Int.add_emod (a ^ 2 + b ^ 2 + c ^ 2) (d ^ 2),
      Int.add_emod (a ^ 2 + b ^ 2) (c ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
      sq_emod_two a, sq_emod_two b, sq_emod_two c, sq_emod_two d] at h
  -- With odd sum, exactly one of the four roots has the minority parity.
  have hp : (a % 2 ≠ b % 2 ∧ b % 2 = c % 2 ∧ b % 2 = d % 2) ∨
      (b % 2 ≠ a % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2) ∨
      (c % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = d % 2) ∨
      (d % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = c % 2) := by omega
  rcases hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact majority_squares a b c d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares b a c d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares c a b d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares d a b c h₁ h₂ h₃

-- The represented numbers are closed under doubling, so four squares suffice on odd inputs.
private theorem universal_1248 (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, 0, 0, 0, by norm_num⟩
    by_cases he : n % 2 = 0
    · obtain ⟨x, y, z, w, hw⟩ := ih (n / 2) (by omega)
      have hn : 2 * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
      refine ⟨2 * y, x, 2 * w, z, ?_⟩
      linear_combination 2 * hw + hn
    · obtain ⟨a, b, c, d, hs⟩ := Nat.sum_four_squares n
      have hs' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast hs
      obtain ⟨x, y, z, w, hw⟩ := odd_four_squares a b c d (by rw [hs']; omega)
      exact ⟨x, y, z, w, hw.trans hs'⟩

-- Three roots with sum divisible by three can be replaced by a diagonal
-- form with weights 2, 3, 6. Put two roots of the same parity first.
lemma orthogonal (i j t : ℤ) (hp : i % 2 = j % 2) (hs : (i+j+t) % 3 = 0) :
    ∃ y z w : ℤ, 2*y^2 + 3*z^2 + 6*w^2 = i^2 + j^2 + t^2 := by
  let y := (i-j)/2
  let z := (i+j+t)/3
  let w := (i+j-2*t)/6
  have hy : 2*y = i-j := by dsimp [y]; omega
  have hz : 3*z = i+j+t := by dsimp [z]; omega
  have hw : 6*w = i+j-2*t := by dsimp [w]; omega
  refine ⟨y,z,w,?_⟩
  nlinarith only [congrArg (fun a : ℤ => a^2) hy, congrArg (fun a : ℤ => a^2) hz,
    congrArg (fun a : ℤ => a^2) hw]

lemma split_three (i j t : ℤ) (hs : (i+j+t) % 3 = 0) :
    ∃ y z w : ℤ, 2*y^2 + 3*z^2 + 6*w^2 = i^2 + j^2 + t^2 := by
  have hp : i % 2 = j % 2 ∨ i % 2 = t % 2 ∨ j % 2 = t % 2 := by omega
  rcases hp with h | h | h
  · exact orthogonal i j t h hs
  · obtain ⟨y,z,w,hw⟩ := orthogonal i t j h (by omega)
    exact ⟨y,z,w,by linear_combination hw⟩
  · obtain ⟨y,z,w,hw⟩ := orthogonal j t i h (by omega)
    exact ⟨y,z,w,by linear_combination hw⟩

-- The signed sums of two nonzero residues modulo 3 cover every residue.
lemma two_units (i j t : ℤ) (hi : i % 3 ≠ 0) (hj : j % 3 ≠ 0) :
    ∃ y z w : ℤ, 2*y^2 + 3*z^2 + 6*w^2 = i^2 + j^2 + t^2 := by
  have h : (i+j+t) % 3 = 0 ∨ (-i+j+t) % 3 = 0 ∨
      (i + -j + t) % 3 = 0 ∨ (-i + -j + t) % 3 = 0 := by
    have conv (n : ℤ) : n % 3 = 0 ↔ (n : ZMod 3) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
      norm_num
    have choice : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 →
        a+b+c = 0 ∨ -a+b+c = 0 ∨ a + -b + c = 0 ∨ -a + -b + c = 0 := by decide
    simp only [conv, Int.cast_add, Int.cast_neg]
    exact choice i j t (fun eq => hi ((conv i).mpr eq)) (fun eq => hj ((conv j).mpr eq))
  rcases h with h | h | h | h
  · exact split_three i j t h
  · simpa only [neg_sq] using split_three (-i) j t h
  · simpa only [neg_sq] using split_three i (-j) t h
  · simpa only [neg_sq] using split_three (-i) (-j) t h

-- Among four roots there are either three multiples of 3 or two nonmultiples.
set_option maxHeartbeats 800000 in
theorem universal1236 (n : ℕ) :
    ∃ x y z w : ℤ, x^2 + 2*y^2 + 3*z^2 + 6*w^2 = (n : ℤ) := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  have hs : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = (n : ℤ) := by
    exact_mod_cast h
  have cases3 (i j t u : ℤ) :
      (i%3 = 0 ∧ j%3 = 0 ∧ t%3 = 0) ∨ (i%3 = 0 ∧ j%3 = 0 ∧ u%3 = 0) ∨
      (i%3 = 0 ∧ t%3 = 0 ∧ u%3 = 0) ∨ (j%3 = 0 ∧ t%3 = 0 ∧ u%3 = 0) ∨
      (i%3 ≠ 0 ∧ j%3 ≠ 0) ∨ (i%3 ≠ 0 ∧ t%3 ≠ 0) ∨ (i%3 ≠ 0 ∧ u%3 ≠ 0) ∨
      (j%3 ≠ 0 ∧ t%3 ≠ 0) ∨ (j%3 ≠ 0 ∧ u%3 ≠ 0) ∨ (t%3 ≠ 0 ∧ u%3 ≠ 0) := by
    by_cases h₁ : i%3 = 0 <;> by_cases h₂ : j%3 = 0 <;>
      by_cases h₃ : t%3 = 0 <;> by_cases h₄ : u%3 = 0 <;> simp [h₁,h₂,h₃,h₄]
  rcases cases3 a b c d with h₁ | h₁ | h₁ | h₁ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ |
      ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · obtain ⟨y,z,w,hw⟩ := split_three a b c (by omega)
    exact ⟨d,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := split_three a b d (by omega)
    exact ⟨c,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := split_three a c d (by omega)
    exact ⟨b,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := split_three b c d (by omega)
    exact ⟨a,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units a b c hi hj
    exact ⟨d,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units a c b hi hj
    exact ⟨d,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units a d b hi hj
    exact ⟨c,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units b c a hi hj
    exact ⟨d,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units b d a hi hj
    exact ⟨c,y,z,w,by linear_combination hs + hw⟩
  · obtain ⟨y,z,w,hw⟩ := two_units c d a hi hj
    exact ⟨b,y,z,w,by linear_combination hs + hw⟩

private lemma hex_bound (p q m : ℤ) (hp : p^2 ≤ m^2) (hq : q^2 ≤ m^2)
    (hr : (p-q)^2 ≤ m^2) : p^2 - p*q + q^2 ≤ m^2 := by
  rcases le_total 0 p with h | h <;> rcases le_total 0 q with k | k
  · rcases le_total q p with l | l
    · linarith only [hp, mul_nonneg k (sub_nonneg.mpr l)]
    · linarith only [hq, mul_nonneg h (sub_nonneg.mpr l)]
  · linarith only [hr, mul_nonpos_of_nonneg_of_nonpos h k]
  · linarith only [hr, mul_nonpos_of_nonpos_of_nonneg h k]
  · rcases le_total q p with l | l
    · linarith only [hq, mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr l)]
    · linarith only [hp, mul_nonpos_of_nonpos_of_nonneg k (sub_nonneg.mpr l)]

-- Choose a closest lattice point and compare it with its six neighbours.
lemma round_hex (x y m : ℤ) (hm : 0 < m) :
    ∃ a b : ℤ, 3*((x-m*a)^2 + (x-m*a)*(y-m*b) + (y-m*b)^2) ≤ m^2 := by
  classical
  let H (s t : ℤ) := s^2 + s*t + t^2
  have hn (s t : ℤ) : 0 ≤ H s t := by
    dsimp [H]
    linarith only [sq_nonneg s, sq_nonneg t, sq_nonneg (s+t)]
  have ex : ∃ n : ℕ, ∃ a b : ℤ, H (x-m*a) (y-m*b) = n :=
    ⟨_, 0, 0, (Int.toNat_of_nonneg (hn _ _)).symm⟩
  obtain ⟨a,b,hab⟩ := Nat.find_spec ex
  refine ⟨a,b,?_⟩
  let u := x-m*a
  let v := y-m*b
  have minimal (i j : ℤ) : H u v ≤ H (u-m*i) (v-m*j) := by
    have hj : H (x-m*(a+i)) (y-m*(b+j)) = (H (u-m*i) (v-m*j)).toNat := by
      rw [Int.toNat_of_nonneg (hn _ _), mul_add m a, mul_add m b, ← sub_sub, ← sub_sub]
    have h := Int.ofNat_le.mpr (Nat.find_min' ex ⟨a+i,b+j,hj⟩)
    rw [Int.toNat_of_nonneg (hn _ _), ← hab] at h
    exact h
  dsimp only [H] at minimal
  have hu : (2*u+v)^2 ≤ m^2 := by
    apply sq_le_sq'
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal (-1) 0]
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal 1 0]
  have hv : (u+2*v)^2 ≤ m^2 := by
    apply sq_le_sq'
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal 0 (-1)]
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal 0 1]
  have hw : (2*u+v-(u+2*v))^2 ≤ m^2 := by
    apply sq_le_sq'
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal (-1) 1]
    · apply le_of_mul_le_mul_left _ hm
      linarith only [minimal 1 (-1)]
  change 3*(u^2 + u*v + v^2) ≤ m^2
  linarith only [hex_bound _ _ m hu hv hw]

open Polynomial FiniteField in
/-- A small positive multiple of every prime above five has a representation
with third coordinate one and fourth coordinate zero. -/
lemma prime_seed (p : ℕ) (hp : p.Prime) (h : 5 < p) :
    ∃ x y m : ℤ, 0 < m ∧ m < (p : ℤ) ∧ x^2 + 2*y^2 + 5 = m*(p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnd
  let f : (ZMod p)[X] := X^2 - C (-5)
  let g : (ZMod p)[X] := C 2 * X^2
  obtain ⟨a,b,hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
    @exists_root_sum_quadratic _ _ _ _ f g (degree_X_pow_sub_C (by decide) _)
      (degree_C_mul_X_pow 2 htwo) (by rw [ZMod.card, hodd])
  simp only [f, g, eval_sub, eval_pow, eval_X, eval_C, eval_mul, sub_neg_eq_add] at hab
  have hd : (p : ℤ) ∣ a.valMinAbs^2 + 2*b.valMinAbs^2 + 5 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_right_comm]
    exact hab
  obtain ⟨m,hm⟩ := hd
  rw [mul_comm (p : ℤ)] at hm
  have hp0 : (0 : ℤ) < p := by omega
  refine ⟨a.valMinAbs,b.valMinAbs,m,?_,?_,hm⟩
  · apply pos_of_mul_pos_left _ hp0.le
    rw [← hm]
    positivity
  · have bound (u : ZMod p) : (2*u.valMinAbs)^2 ≤ (p : ℤ)^2 := by
      have hu := u.natAbs_valMinAbs_le
      apply sq_le_sq' <;> omega
    apply lt_of_mul_lt_mul_right _ hp0.le
    nlinarith only [hm, bound a, bound b, show (6 : ℤ) ≤ p by omega]

set_option maxHeartbeats 6000000 in
private theorem times_sixteen (n : ℕ) :
    ∃ x y z w : ℤ, x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 16*(n : ℤ) := by
  -- Coordinates in the order with basis 1, ζ, i, ζi, where i² = -2,
  -- j² = -5, ij = -ji and ζ = (2 + i + ij)/4.
  let form (a b c d : ℤ) : ℤ :=
    a^2 + a*b + b^2 + 2*(c^2+c*d+d^2) - a*d + b*c

  have diagonal (a b c d : ℤ) :
      (4*a+2*b-2*d)^2 + 2*(b+4*c+2*d)^2 + 5*(2*d)^2 + 10*b^2 = 16*form a b c d := by
    unfold form
    ring

  -- The product of one element with the conjugate of the other has integral
  -- coordinates. Its first coordinate will also occur in the descent identity.
  have composition (a b c d x y z w : ℤ) :
      form (-a*w + a*x + a*y + b*y + 2*c*w + c*y + 2*c*z + 2*d*w)
           (-a*y - b*w + b*x - 2*c*w + d*y + 2*d*z)
           (-a*z + b*w + c*x - d*y)
           (-a*w - b*w - b*z + c*y + d*x + d*y)
        = form a b c d * form x y z w := by
    unfold form
    ring

  -- Two nearest-point computations in a hexagonal lattice suffice.
  -- After rounding c,d, multiply the other two inputs by three to keep them integral.
  have small_remainder (a b c d m : ℤ) (hm : 0 < m) :
      ∃ x y z w : ℤ, 9 * form (a-m*x) (b-m*y) (c-m*z) (d-m*w) ≤ 8*m^2 := by
    obtain ⟨z,w,hzw⟩ := round_hex c d m hm
    let C := c - m*z
    let D := d - m*w
    obtain ⟨x,y,hxy⟩ := round_hex (3*a-C-2*D) (3*b+2*C+D) (3*m) (by omega)
    refine ⟨x,y,z,w,?_⟩
    dsimp only [C,D] at hxy
    unfold form
    linarith only [hxy,hzw]

  have form_pos_or_divides (a b c d m p x y z w : ℤ)
      (hm : 0 < m) (he : form a b c d = m*p) (hd : ¬ m ∣ p) :
      0 < form (a-m*x) (b-m*y) (c-m*z) (d-m*w) := by
    by_contra! h
    have zero (a b c d : ℤ) (h : form a b c d ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      have hh := diagonal a b c d
      have hh' : (4*a+2*b-2*d)^2 = 0 ∧ (b+4*c+2*d)^2 = 0 ∧ (2*d)^2 = 0 ∧ b^2 = 0 := by
        refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h, hh, sq_nonneg (4*a+2*b-2*d),
          sq_nonneg (b+4*c+2*d), sq_nonneg (2*d), sq_nonneg b]
      simp only [sq_eq_zero_iff] at hh'
      omega
    obtain ⟨ha,hb,hc,hd'⟩ := zero _ _ _ _ h
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc, sub_eq_zero.mp hd'] at he
    apply hd
    refine ⟨form x y z w, ?_⟩
    apply mul_left_cancel₀ hm.ne'
    rw [← he]
    unfold form
    ring

  -- If N(α) = mp and the remainder α − mβ has norm mk, the element
  -- p − α conjugate(β) has norm pk. No division in the order is needed.
  have descent (a b c d m p : ℤ) (hm : 0 < m) (he : form a b c d = m*p) (hd : ¬ m ∣ p) :
      ∃ k : ℤ, 0 < k ∧ k < m ∧ ∃ i j r s : ℤ, form i j r s = k*p := by
    obtain ⟨x,y,z,w,hs⟩ := small_remainder a b c d m hm
    let i := -a*w + a*x + a*y + b*y + 2*c*w + c*y + 2*c*z + 2*d*w
    let j := -a*y - b*w + b*x - 2*c*w + d*y + 2*d*z
    let r := -a*z + b*w + c*x - d*y
    let s := -a*w - b*w - b*z + c*y + d*x + d*y
    let k := p - (2*i+j-s) + m * form x y z w
    have hrem : form (a-m*x) (b-m*y) (c-m*z) (d-m*w) = m*k := by
      dsimp only [k,i,j,s,form] at *
      linear_combination he
    have hp := form_pos_or_divides a b c d m p x y z w hm he hd
    rw [hrem] at hp hs
    refine ⟨k,pos_of_mul_pos_right hp hm.le,?_,i-p,j,r,s,?_⟩
    · apply lt_of_mul_lt_mul_left _ hm.le
      nlinarith only [hs, sq_pos_of_pos hm]
    · have hc : form i j r s = m*p * form x y z w := by
        rw [← he]
        exact composition a b c d x y z w
      dsimp only [k]
      unfold form at hc ⊢
      linear_combination hc

  have prime_order (p : ℕ) (hp : p.Prime) :
      ∃ a b c d : ℤ, form a b c d = (p : ℤ) := by
    by_cases h : 5 < p
    · obtain ⟨x,y,m,hm,hm',hs⟩ := prime_seed p hp h
      have reduce : ∀ k : ℕ, 0 < k → k < p →
          (∃ a b c d : ℤ, form a b c d = (k : ℤ)*p) →
          ∃ a b c d : ℤ, form a b c d = (p : ℤ) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          rintro hk hk' ⟨a,b,c,d,hf⟩
          by_cases h1 : k = 1
          · subst k
            exact ⟨a,b,c,d,by simpa using hf⟩
          have hd : ¬ (k : ℤ) ∣ (p : ℤ) := by
            intro hd
            have hdiv : k ∣ p := by exact_mod_cast hd
            exact (hp.eq_one_or_self_of_dvd k hdiv).elim h1 hk'.ne
          obtain ⟨t,ht,ht',i,j,r,s,he⟩ := descent a b c d k p (by omega) hf hd
          exact ih t.toNat (by omega) (by omega) (by omega)
            ⟨i,j,r,s,by rw [Int.toNat_of_nonneg ht.le]; exact he⟩
      apply reduce m.toNat (by omega) (by omega)
      refine ⟨x+1,0,y-1,2,?_⟩
      rw [Int.toNat_of_nonneg hm.le, ← hs]
      unfold form
      ring
    · have small : p = 2 ∨ p = 3 ∨ p = 5 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      rcases small with rfl | rfl | rfl
      · exact ⟨0,0,1,0,by decide⟩
      · exact ⟨1,0,1,0,by decide⟩
      · exact ⟨1,0,-1,2,by decide⟩

  have all_order (n : ℕ) : ∃ a b c d : ℤ, form a b c d = (n : ℤ) := by
    induction n using Nat.recOnMul with
    | zero => exact ⟨0,0,0,0,by decide⟩
    | one => exact ⟨1,0,0,0,by decide⟩
    | prime p hp => exact prime_order p hp
    | mul p q h₁ h₂ =>
      obtain ⟨a,b,c,d,hp⟩ := h₁
      obtain ⟨x,y,z,w,hq⟩ := h₂
      rw [Nat.cast_mul, ← hp, ← hq]
      exact ⟨_,_,_,_,composition a b c d x y z w⟩
  obtain ⟨a,b,c,d,hn⟩ := all_order n
  have h := diagonal a b c d
  rw [hn] at h
  exact ⟨_,_,_,_,h⟩

/- Theorem 22 of Clark, Hicks, Thompson and Walters, *GoNII: Universal
Quaternary Quadratic Forms*, Integers 12 (2012), A50. We give a short
certificate using just four substitutions up to sign in the odd case. -/
private lemma halfA (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n)
    (hd : 8 ∣ x+3*z-2*w) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  obtain ⟨t,ht⟩ := hd
  have hx : x = 8*t - 3*z + 2*w := by omega
  rw [hx] at h
  exact ⟨y, t-z-w, 2*t-z+w, t, by linarith only [h]⟩

private lemma halfB (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n)
    (hd : 8 ∣ x+2*y-z) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  obtain ⟨t,ht⟩ := hd
  have hx : x = 8*t - 2*y + z := by omega
  rw [hx] at h
  exact ⟨2*t-y-z, 3*t-y+z, w, t, by linarith only [h]⟩

private lemma halfC (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n)
    (hd : 16 ∣ x-6*y-5*z-20*w) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  obtain ⟨t,ht⟩ := hd
  have hx : x = 16*t + 6*y + 5*z + 20*w := by omega
  rw [hx] at h
  exact ⟨4*t+2*y+5*w, t, 2*t+y+z+2*w, 3*t+y+z+4*w, by linarith only [h]⟩

private lemma halfD (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n)
    (hd : 16 ∣ x+4*y+z-6*w) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  obtain ⟨t,ht⟩ := hd
  have hx : x = 16*t - 4*y - z + 6*w := by omega
  rw [hx] at h
  exact ⟨6*t-2*y-z+w, t-z+w, 4*t-y+2*w, t, by linarith only [h]⟩

-- Changing the sign of an odd coordinate toggles its doubled value modulo 8.
private lemma toggle8 (s t : ℤ) (hs : s%4 = 2) (ht : t%2 = 1) :
    8 ∣ s-2*t ∨ 8 ∣ s+2*t := by omega

private lemma toggle16 (s t : ℤ) (hs : s%8 = 4) (ht : t%4 = 2) :
    16 ∣ s-6*t ∨ 16 ∣ s+6*t := by omega

private lemma halfOdd (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n)
    (hxz : 4 ∣ x-z) (hz : z%2 = 1) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  by_cases hw : w%2 = 1
  · rcases toggle8 (x+3*(-z)) w (by omega) hw with e | e
    · exact halfA n x y (-z) w (by simpa only [neg_sq] using h) e
    · exact halfA n x y (-z) (-w) (by simpa only [neg_sq] using h) (by omega)
  by_cases hy : y%2 = 1
  · rcases toggle8 (x+z) y (by omega) hy with e | e
    · exact halfB n x (-y) (-z) w (by simpa only [neg_sq] using h) (by omega)
    · exact halfB n x y (-z) w (by simpa only [neg_sq] using h) (by omega)
  by_cases ha : 8 ∣ x+3*z-2*w
  · exact halfA n x y z w h ha
  by_cases hb : 8 ∣ x+2*y-z
  · exact halfB n x y z w h hb
  -- Both y and w are even. Failure of A and B forces just one to be 2 mod 4.
  have h₁ : 8 ∣ x-z-2*w := by omega
  have h₂ : (x-z+2*y)%8 = 4 := by omega
  by_cases hy' : y%4 = 2
  · rcases toggle16 (x-5*z-20*w) y (by omega) hy' with e | e
    · exact halfC n x y z w h (by omega)
    · exact halfC n x (-y) z w (by simpa only [neg_sq] using h) (by omega)
  have hw' : w%4 = 2 := by omega
  rcases toggle16 (x+4*y+(-z)) w (by omega) hw' with e | e
  · exact halfD n x y (-z) w (by simpa only [neg_sq] using h) e
  · exact halfD n x y (-z) (-w) (by simpa only [neg_sq] using h) (by omega)

lemma halve (n x y z w : ℤ) (h : x^2 + 2*y^2 + 5*z^2 + 10*w^2 = 2*n) :
    ∃ a b c d : ℤ, a^2 + 2*b^2 + 5*c^2 + 10*d^2 = n := by
  have par (u : ℤ) : (u^2)%2 = u%2 := by
    rw [sq, Int.mul_emod]
    rcases show u%2 = 0 ∨ u%2 = 1 by omega with e | e <;> rw [e] <;> decide
  have hp : x%2 = z%2 := by have := par x; have := par z; omega
  by_cases hz : z%2 = 1
  · rcases show 4 ∣ x-z ∨ 4 ∣ x-(-z) by omega with e | e
    · exact halfOdd n x y z w h e hz
    · exact halfOdd n x y (-z) w (by simpa only [neg_sq] using h) e (by omega)
  obtain ⟨a,rfl⟩ : 2 ∣ x := by omega
  obtain ⟨b,rfl⟩ : 2 ∣ z := by omega
  exact ⟨y,a,w,b,by linarith only [h]⟩

/-- Liouville's universal form (1,2,5,10), via the norm and four halvings. -/
theorem universal12510 (n : ℕ) :
    ∃ p q r s : ℤ, p^2 + 2*q^2 + 5*r^2 + 10*s^2 = (n : ℤ) := by
  obtain ⟨a,b,c,d,h⟩ := times_sixteen n
  obtain ⟨i,j,u,v,h₈⟩ := halve (8*n) a b c d (h.trans (by ring))
  obtain ⟨x,y,z,w,h₄⟩ := halve (4*n) i j u v (h₈.trans (by ring))
  obtain ⟨p,q,r,s,h₂⟩ := halve (2*n) x y z w (h₄.trans (by ring))
  exact halve n p q r s h₂

set_option maxHeartbeats 9000000 in
/-- Every even number is represented by the diagonal form (1,7,2,14). -/
theorem twice_seven (n : ℤ) (hn : 0 < n) :
    ∃ x y z w : ℤ, x^2+7*y^2+2*(z^2+7*w^2) = 2*n := by
  let H (x y : ℤ) : ℤ := x^2+x*y+2*y^2
  let F (a b c d : ℤ) : ℤ := H a b + H c d

  -- Since H(a,b) ≡ a(a+b) mod 2, even values come from a or a+b even.
  -- In each case half the value is again represented by H.
  have split_H (a b : ℤ) :
      (∃ r s : ℤ, H a b = 2 * H r s) ∨
      (∃ u v : ℤ, a = 2*u+1 ∧ b = 2*v ∧ H a b % 2 = 1) := by
    by_cases ha : 2 ∣ a
    · obtain ⟨r,rfl⟩ := ha
      exact .inl ⟨b,r,by unfold H; ring⟩
    by_cases hab : 2 ∣ a+b
    · obtain ⟨s,hs⟩ := hab
      rw [show a = 2*s-b by omega]
      exact .inl ⟨-b,s,by unfold H; ring⟩
    obtain ⟨u,hu⟩ : ∃ u : ℤ, a = 2*u+1 := ⟨a/2, by omega⟩
    obtain ⟨v,hv⟩ : ∃ v : ℤ, b = 2*v := ⟨b/2, by omega⟩
    refine .inr ⟨u,v,hu,hv,?_⟩
    have h : H a b = 2*(2*u^2+2*u+2*u*v+v+4*v^2)+1 := by
      rw [hu,hv]
      unfold H
      ring
    omega

  -- Two odd norms have the same coordinate parities. Their half-sum and
  -- half-difference are therefore integral pairs.
  have halve (n a b c d : ℤ) (h : F a b c d = 2*n) :
      ∃ x y z w : ℤ, F x y z w = n := by
    unfold F at h
    rcases split_H a b with ⟨r,s,he⟩ | ⟨u,v,ha,hb,ho⟩ <;>
      rcases split_H c d with ⟨t,l,hf⟩ | ⟨j,k,hc,hd,hp⟩
    · exact ⟨r,s,t,l,by unfold F; omega⟩
    · omega
    · omega
    · rw [ha,hb,hc,hd] at h
      refine ⟨u+j+1,v+k,u-j,v-k,?_⟩
      unfold F H
      unfold H at h
      linarith only [h]

  -- For odd n one of the H-values is even. Use 4H(r,s) = (2r+s)² + 7s²
  -- for its half. The other H-value already has an even second coordinate.
  have diagonal_odd (n a b c d : ℤ) (h : F a b c d = n) (hn : ¬ 2 ∣ n) :
      ∃ x y z w : ℤ, x^2 + 7*y^2 + 2*z^2 + 14*w^2 = 2*n := by
    unfold F at h
    rcases split_H a b with ⟨r,s,he⟩ | ⟨u,v,ha,hb,ho⟩ <;>
      rcases split_H c d with ⟨t,l,hf⟩ | ⟨j,k,hc,hd,hp⟩
    · omega
    · rw [he,hc,hd] at h
      unfold H at h
      exact ⟨2*r+s,s,2*j+1+k,k,by linarith only [h]⟩
    · rw [hf,ha,hb] at h
      unfold H at h
      exact ⟨2*t+l,l,2*u+1+v,v,by linarith only [h]⟩
    · omega

  -- The diagonal form doubles under (x,y,z,w) ↦ (2z,2w,x,y).
  have diagonal (n a b c d : ℤ) (h : F a b c d = n) :
      ∃ x y z w : ℤ, x^2 + 7*y^2 + 2*z^2 + 14*w^2 = 2*n := by
    have hn : 0 ≤ n := by
      unfold F H at h
      linarith only [h, sq_nonneg (2*a+b), sq_nonneg b, sq_nonneg (2*c+d), sq_nonneg d]
    have go (m : ℕ) (a b c d : ℤ) (h : F a b c d = (m : ℤ)) :
        ∃ x y z w : ℤ, x^2 + 7*y^2 + 2*z^2 + 14*w^2 = 2*(m : ℤ) := by
      induction m using Nat.strong_induction_on generalizing a b c d with
      | h m ih =>
        by_cases hz : m = 0
        · exact ⟨0,0,0,0,by rw [hz]; decide⟩
        by_cases he : (2 : ℤ) ∣ m
        · have hm : (m : ℤ) = 2*((m/2 : ℕ) : ℤ) := by omega
          rw [hm] at h
          obtain ⟨p,q,r,s,hh⟩ := halve _ _ _ _ _ h
          obtain ⟨x,y,z,w,hw⟩ := ih (m/2) (by omega) p q r s hh
          exact ⟨2*z,2*w,x,y,by rw [hm]; linarith only [hw]⟩
        exact diagonal_odd _ a b c d h he
    have result := go n.toNat a b c d (by simpa [Int.toNat_of_nonneg hn] using h)
    rwa [Int.toNat_of_nonneg hn] at result

  -- Choose a closest lattice point and compare it with its six neighbours.
  have round_seven (x y m : ℤ) (hm : 0 < m) :
      ∃ a b : ℤ, let u := x-m*a; let v := y-m*b
                 7 * H u v ≤ 4*m^2 ∧ (2*u+v)^2 ≤ m^2 ∧
                 (abs (2*u+v) + 7*abs v ≤ 4*m) := by
    classical
    have hn (s t : ℤ) : 0 ≤ H s t := by
      dsimp [H]
      linarith only [sq_nonneg (2*s+t), sq_nonneg t]
    have ex : ∃ n : ℕ, ∃ a b : ℤ, H (x-m*a) (y-m*b) = n :=
      ⟨_, 0, 0, (Int.toNat_of_nonneg (hn _ _)).symm⟩
    obtain ⟨a,b,hab⟩ := Nat.find_spec ex
    refine ⟨a,b,?_⟩
    let u := x-m*a
    let v := y-m*b
    have minimal (i j : ℤ) : H u v ≤ H (u-m*i) (v-m*j) := by
      have hj : H (x-m*(a+i)) (y-m*(b+j)) = (H (u-m*i) (v-m*j)).toNat := by
        rw [Int.toNat_of_nonneg (hn _ _), mul_add m a, mul_add m b, ← sub_sub, ← sub_sub]
      have h := Int.ofNat_le.mpr (Nat.find_min' ex ⟨a+i,b+j,hj⟩)
      rw [Int.toNat_of_nonneg (hn _ _), ← hab] at h
      exact h
    dsimp only [H] at minimal
    have hu : abs (2*u+v) ≤ m := by
      apply abs_le.mpr
      constructor
      · apply le_of_mul_le_mul_left _ hm
        linarith only [minimal (-1) 0]
      · apply le_of_mul_le_mul_left _ hm
        linarith only [minimal 1 0]
    have hv : abs (2*u+v) + 7*abs v ≤ 4*m := by
      apply le_of_mul_le_mul_left _ hm
      rcases le_total 0 (2*u+v) with h | h <;> rcases le_total 0 v with k | k
      · rw [abs_of_nonneg h, abs_of_nonneg k]
        linarith only [minimal 0 1]
      · rw [abs_of_nonneg h, abs_of_nonpos k]
        linarith only [minimal 1 (-1)]
      · rw [abs_of_nonpos h, abs_of_nonneg k]
        linarith only [minimal (-1) 1]
      · rw [abs_of_nonpos h, abs_of_nonpos k]
        linarith only [minimal 0 (-1)]
    refine ⟨?_, sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2, hv⟩
    have hs : (7*v)^2 ≤ (4*m - abs (2*u+v))^2 := by
      apply sq_le_sq' <;> linarith only [hv, le_abs_self v, neg_le_abs v]
    change 7 * H u v ≤ 4*m^2
    dsimp only [H]
    linarith only [hs, sq_abs (2*u+v), mul_nonneg (abs_nonneg (2*u+v)) (sub_nonneg.mpr hu)]

  have H_odd_iff (x y : ℤ) : H x y % 2 = 1 ↔ x%2 = 1 ∧ y%2 = 0 := by
    unfold H
    rw [Int.add_emod, Int.add_emod (x^2) (x*y), sq, Int.mul_emod x x, Int.mul_emod x y,
      Int.mul_emod 2 (y^2)]
    rcases show x%2 = 0 ∨ x%2 = 1 by omega with hx | hx <;>
      rcases show y%2 = 0 ∨ y%2 = 1 by omega with hy | hy <;> simp [hx, hy]

  -- All six neighbours below have even norm. If none has a small enough
  -- norm, opposite pairs force both |2u+v| and |v| to be small, contradicting
  -- 4 H(u,v) = (2u+v)^2 + 7v^2.
  have adjust (u v m : ℤ) (hm : 0 < m) (ho : m%2 = 1) (hp : H u v % 2 = 1)
      (hhi : 3*m^2 ≤ 7*H u v) (hlo : 7*H u v ≤ 4*m^2) :
      ∃ i j : ℤ, H (u-m*i) (v-m*j) % 2 = 0 ∧ 7*H (u-m*i) (v-m*j) < 10*m^2 := by
    obtain ⟨hu,hv⟩ := (H_odd_iff u v).mp hp
    by_contra! bad
    have lower (i j : ℤ) (he : (u-m*i)%2 = 0 ∨ (v-m*j)%2 = 1) :
        10*m^2 ≤ 7*H (u-m*i) (v-m*j) := by
      apply bad
      have h := H_odd_iff (u-m*i) (v-m*j)
      omega
    have ha := lower 1 0 (by simp; omega)
    have hb := lower (-1) 0 (by simp; omega)
    have hc := lower 0 1 (by simp; omega)
    have hd := lower 0 (-1) (by simp; omega)
    have he := lower (-1) 1 (by simp; omega)
    have hf := lower 1 (-1) (by simp; omega)
    unfold H at ha hb hc hd he hf hlo hhi
    have hx : (7*(2*u+v))^2 ≤ m^2 := by
      apply sq_le_sq'
      · apply le_of_mul_le_mul_left _ hm
        linarith only [hb, hlo]
      · apply le_of_mul_le_mul_left _ hm
        linarith only [ha, hlo]
    have hy : (49*v)^2 ≤ (16*m)^2 := by
      apply sq_le_sq'
      · apply le_of_mul_le_mul_left _ hm
        linarith only [hd, hf, hlo]
      · apply le_of_mul_le_mul_left _ hm
        linarith only [hc, he, hlo]
    linarith only [hhi, hx, hy, sq_pos_of_pos hm]

  -- The naive nearest point gives 8/7 instead of the required strict bound 1.
  -- For a large odd remainder, move one pair to a neighbour. This costs
  -- less than 2 in total and the extra factor 2 can then be removed.
  have pick_remainder (a b c d m : ℤ) (hm : 0 < m) (ho : m%2 = 1) :
      ∃ x y z w : ℤ, let R := F (a-m*x) (b-m*y) (c-m*z) (d-m*w)
                     R < m^2 ∨ (R < 2*m^2 ∧ R%2 = 0) := by
    obtain ⟨x,y,h⟩ := round_seven a b m hm
    obtain ⟨z,w,h'⟩ := round_seven c d m hm
    let A := a-m*x
    let B := b-m*y
    let C := c-m*z
    let D := d-m*w
    have h₁ : 7*H A B ≤ 4*m^2 := h.1
    have h₂ : 7*H C D ≤ 4*m^2 := h'.1
    by_cases small : H A B + H C D < m^2
    · exact ⟨x,y,z,w,.inl small⟩
    by_cases even : (H A B + H C D)%2 = 0
    · exact ⟨x,y,z,w,.inr ⟨show H A B + H C D < 2*m^2 by
        linarith only [h₁,h₂,sq_pos_of_pos hm],even⟩⟩
    rcases show (H A B % 2 = 1 ∧ H C D % 2 = 0) ∨ (H C D % 2 = 1 ∧ H A B % 2 = 0)
        by omega with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · obtain ⟨i,j,he,hl⟩ := adjust A B m hm ho hu (by linarith only [small,h₂]) h₁
      refine ⟨x+i,y+j,z,w,?_⟩
      dsimp only [F]
      rw [mul_add m x, mul_add m y, ← sub_sub, ← sub_sub]
      change H (A-m*i) (B-m*j) + H C D < m^2 ∨ _
      exact .inr ⟨show H (A-m*i) (B-m*j) + H C D < 2*m^2 by linarith only [hl,h₂],
        show (H (A-m*i) (B-m*j) + H C D)%2 = 0 by omega⟩
    · obtain ⟨i,j,he,hl⟩ := adjust C D m hm ho hu (by linarith only [small,h₁]) h₂
      refine ⟨x,y,z+i,w+j,?_⟩
      dsimp only [F]
      rw [mul_add m z, mul_add m w, ← sub_sub, ← sub_sub]
      exact .inr ⟨show H A B + H (C-m*i) (D-m*j) < 2*m^2 by linarith only [hl,h₁],
        show (H A B + H (C-m*i) (D-m*j))%2 = 0 by omega⟩

  -- Composition over the integers with τ² = τ − 2.
  have composition (a b c d x y z w : ℤ) :
      F (a*(x+y)+2*b*y+c*(z+w)+2*d*w) (b*x-a*y+d*z-c*w)
        (c*x-2*d*y-a*z+2*b*w) (c*y+d*x+d*y-a*w-b*z-b*w) =
        F a b c d * F x y z w := by
    unfold F H
    ring

  have rem_pos (a b c d m p x y z w : ℤ)
      (hm : 0 < m) (he : F a b c d = m*p) (hd : ¬ m ∣ p) :
      0 < F (a-m*x) (b-m*y) (c-m*z) (d-m*w) := by
    by_contra! h
    have zero (i j u v : ℤ) (h : F i j u v ≤ 0) : i=0 ∧ j=0 ∧ u=0 ∧ v=0 := by
      unfold F H at h
      have hs : (2*i+j)^2 = 0 ∧ j^2 = 0 ∧ (2*u+v)^2 = 0 ∧ v^2 = 0 := by
        refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h, sq_nonneg (2*i+j), sq_nonneg j,
          sq_nonneg (2*u+v), sq_nonneg v]
      simp only [sq_eq_zero_iff] at hs
      omega
    obtain ⟨ha,hb,hc,hd'⟩ := zero _ _ _ _ h
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc, sub_eq_zero.mp hd'] at he
    apply hd
    refine ⟨F x y z w, ?_⟩
    apply mul_left_cancel₀ hm.ne'
    rw [← he]
    unfold F H
    ring

  have descent (a b c d m p : ℤ) (hm : 0 < m) (he : F a b c d = m*p) (hd : ¬ m ∣ p) :
      ∃ k : ℤ, 0 < k ∧ k < m ∧ ∃ i j r s : ℤ, F i j r s = k*p := by
    by_cases h : 2 ∣ m
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,by omega,by omega,halve (k*p) a b c d (he.trans (by rw [hk]; ring))⟩
    have ho : m%2=1 := by omega
    obtain ⟨x,y,z,w,hs⟩ := pick_remainder a b c d m hm ho
    let i := a*(x+y)+2*b*y+c*(z+w)+2*d*w
    let j := b*x-a*y+d*z-c*w
    let r := c*x-2*d*y-a*z+2*b*w
    let s := c*y+d*x+d*y-a*w-b*z-b*w
    let k := p-(2*i+j)+m*F x y z w
    have hrem : F (a-m*x) (b-m*y) (c-m*z) (d-m*w) = m*k := by
      dsimp only [k,i,j,F,H] at *
      linear_combination he
    have hp := rem_pos a b c d m p x y z w hm he hd
    dsimp only at hs
    rw [hrem] at hp hs
    have hk := pos_of_mul_pos_right hp hm.le
    have eq : F (i-p) j r s = k*p := by
      have hc : F i j r s = m*p * F x y z w := by
        rw [← he]
        exact composition a b c d x y z w
      dsimp only [k]
      unfold F H at hc ⊢
      linear_combination hc
    rcases hs with hlt | ⟨hlt,hev⟩
    · exact ⟨k,hk,lt_of_mul_lt_mul_left (by linarith only [hlt] : m*k < m*m) hm.le,
        i-p,j,r,s,eq⟩
    rw [Int.mul_emod, ho, one_mul, Int.emod_emod] at hev
    have kl := lt_of_mul_lt_mul_left (show m*k < m*(2*m) by linarith only [hlt]) hm.le
    have heq : k = 2*(k/2) := by omega
    exact ⟨k/2, by omega, by omega, halve (k/2*p) (i-p) j r s
      (eq.trans (by rw [← mul_assoc, ← heq]))⟩

  have prime_seed (p : ℕ) (hp : p.Prime) (h : 4 < p) :
      ∃ a b m : ℤ, 0 < m ∧ m < (p : ℤ) ∧ F (a-1) 2 b 0 = m*(p : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.sq_add_sq_zmodEq p (-7)
    obtain ⟨m,he⟩ := Int.modEq_iff_dvd.mp hab.symm
    rw [sub_neg_eq_add, mul_comm (p : ℤ)] at he
    have hp0 : (0 : ℤ) < p := by omega
    refine ⟨a,b,m,?_,?_,?_⟩
    · apply pos_of_mul_pos_left _ hp0.le
      rw [← he]
      positivity
    · have h₁ : (2*(a : ℤ))^2 ≤ (p : ℤ)^2 := by apply sq_le_sq' <;> omega
      have h₂ : (2*(b : ℤ))^2 ≤ (p : ℤ)^2 := by apply sq_le_sq' <;> omega
      apply lt_of_mul_lt_mul_right _ hp0.le
      nlinarith only [he,h₁,h₂, show (5 : ℤ) ≤ p by omega]
    · unfold F H
      linear_combination he

  have prime_order (p : ℕ) (hp : p.Prime) :
      ∃ a b c d : ℤ, F a b c d = (p : ℤ) := by
    by_cases h : 4 < p
    · obtain ⟨x,y,m,hm,hm',hs⟩ := prime_seed p hp h
      have reduce : ∀ k : ℕ, 0 < k → k < p →
          (∃ a b c d : ℤ, F a b c d = (k : ℤ)*p) →
          ∃ a b c d : ℤ, F a b c d = (p : ℤ) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          rintro hk hk' ⟨a,b,c,d,hf⟩
          by_cases h1 : k = 1
          · subst k
            exact ⟨a,b,c,d,by simpa using hf⟩
          have hd : ¬ (k : ℤ) ∣ (p : ℤ) := by
            intro hd
            have hdiv : k ∣ p := by exact_mod_cast hd
            exact (hp.eq_one_or_self_of_dvd k hdiv).elim h1 hk'.ne
          obtain ⟨t,ht,ht',i,j,r,s,he⟩ := descent a b c d k p (by omega) hf hd
          exact ih t.toNat (by omega) (by omega) (by omega)
            ⟨i,j,r,s,by rw [Int.toNat_of_nonneg ht.le]; exact he⟩
      apply reduce m.toNat (by omega) (by omega)
      refine ⟨x-1,2,y,0,?_⟩
      rw [Int.toNat_of_nonneg hm.le, ← hs]
    · have small : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      rcases small with rfl | rfl
      · exact ⟨0,1,0,0,by decide⟩
      · exact ⟨0,1,1,0,by decide⟩

  have all_order (n : ℕ) : ∃ a b c d : ℤ, F a b c d = (n : ℤ) := by
    induction n using Nat.recOnMul with
    | zero => exact ⟨0,0,0,0,by decide⟩
    | one => exact ⟨1,0,0,0,by decide⟩
    | prime p hp => exact prime_order p hp
    | mul p q h₁ h₂ =>
      obtain ⟨a,b,c,d,hp⟩ := h₁
      obtain ⟨x,y,z,w,hq⟩ := h₂
      rw [Nat.cast_mul, ← hp, ← hq]
      exact ⟨_,_,_,_,composition a b c d x y z w⟩
  obtain ⟨a,b,c,d,h⟩ := all_order n.toNat
  rw [Int.toNat_of_nonneg hn.le] at h
  obtain ⟨x,y,z,w,he⟩ := diagonal n a b c d h
  exact ⟨x,y,z,w,by linear_combination he⟩

/-- The common arithmetic input for all six values in Park's question. -/
theorem twice (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ)) (n : ℤ) (hn : 0 < n) :
    ∃ x y z w : ℤ, x^2+k*y^2+2*(z^2+k*w^2) = 2*n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p,q,r,s,h⟩ := universal_1248 n.toNat
    rw [Int.toNat_of_nonneg hn.le] at h
    exact ⟨2*q,2*s,p,r,by linarith only [h]⟩
  · obtain ⟨p,q,r,s,h⟩ := universal12510 n.toNat
    rw [Int.toNat_of_nonneg hn.le] at h
    exact ⟨2*q,2*s,p,r,by linarith only [h]⟩
  · obtain ⟨p,q,r,s,h⟩ := universal1236 n.toNat
    rw [Int.toNat_of_nonneg hn.le] at h
    exact ⟨2*q,r,p,s,by linarith only [h]⟩
  · exact twice_seven n hn
  · obtain ⟨p,q,r,s,h⟩ := universal_1248 n.toNat
    rw [Int.toNat_of_nonneg hn.le] at h
    exact ⟨2*q,r,p,s,by linarith only [h]⟩
  · obtain ⟨p,q,r,s,h⟩ := universal12510 n.toNat
    rw [Int.toNat_of_nonneg hn.le] at h
    exact ⟨2*q,r,p,s,by linarith only [h]⟩

/-- An unconditional family in the notation of the original question. -/
theorem twice_family (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ))
    (a c : ℤ) (ha : 0 < a) (hc : 0 < c) :
    ∃ f : Fin 6 → ℤ, a*(f 0^2+k*f 1^2)+(2*a)*(f 2^2+k*f 3^2)+c*(f 4^2+k*f 5^2)
      = a*(2*a)*c := by
  obtain ⟨x,y,z,w,h⟩ := twice k hk (a*c) (mul_pos ha hc)
  refine ⟨![x,y,z,w,0,0],?_⟩
  change a*(x^2+k*y^2)+(2*a)*(z^2+k*w^2)+c*(0^2+k*0^2) = _
  linear_combination a*h

-- The two coordinates of a product of two even-norm elements are even.
private lemma halve_product (k u v x y b : ℤ) (hb : u^2+k*v^2 = 2*b)
    (he : 2 ∣ x^2+k*y^2) :
    ∃ r s : ℤ, 2*(r^2+k*s^2) = b*(x^2+k*y^2) := by
  have even_iff (t : ℤ) : 2 ∣ t ↔ (t : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  have both : 2 ∣ u*x-k*v*y ∧ 2 ∣ u*y+v*x := by
    have mod_two : ∀ K U V X Y : ZMod 2, U^2+K*V^2 = 0 → X^2+K*Y^2 = 0 →
        U*X-K*V*Y = 0 ∧ U*Y+V*X = 0 := by decide
    have hu : 2 ∣ u^2+k*v^2 := ⟨b,hb⟩
    simp only [even_iff, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul] at hu he ⊢
    exact mod_two _ _ _ _ _ hu he
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := both
  refine ⟨r,s,?_⟩
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination (x^2+k*y^2)*hb - (u*x-k*v*y+2*r)*hr - k*(u*y+v*x+2*s)*hs

-- Equal choices of multiplier give a solution supported on the third pair.
private lemma axial (k g a b c r s : ℤ) (h : r^2+k*s^2 = a*b) :
    ∃ f : Fin 6 → ℤ, (g*a)*(f 0^2+k*f 1^2)+(g*b)*(f 2^2+k*f 3^2)+c*(f 4^2+k*f 5^2)
      = (g*a)*(g*b)*c := by
  refine ⟨![0,0,0,0,g*r,g*s],?_⟩
  change (g*a)*(0^2+k*0^2)+(g*b)*(0^2+k*0^2)+c*((g*r)^2+k*(g*s)^2) = _
  linear_combination c*g^2*h

theorem lift_pairs (k : ℤ)
    (twice : ∀ n : ℤ, 0 < n → ∃ x y z w : ℤ, x^2+k*y^2+2*(z^2+k*w^2) = 2*n)
    (g a b c : ℤ) (hg : 0 < g) (hc : 0 < c)
    (ha : ∃ u v : ℤ, u^2+k*v^2 = a ∨ u^2+k*v^2 = 2*a)
    (hb : ∃ u v : ℤ, u^2+k*v^2 = b ∨ u^2+k*v^2 = 2*b) :
    ∃ f : Fin 6 → ℤ, (g*a)*(f 0^2+k*f 1^2)+(g*b)*(f 2^2+k*f 3^2)+c*(f 4^2+k*f 5^2)
      = (g*a)*(g*b)*c := by
  obtain ⟨x,y,z,w,h⟩ := twice (g*c) (mul_pos hg hc)
  have he : 2 ∣ x^2+k*y^2 := ⟨g*c-(z^2+k*w^2),by linear_combination h⟩
  obtain ⟨u,v,hu⟩ := ha
  obtain ⟨p,q,hp⟩ := hb
  rcases hu with hu | hu <;> rcases hp with hp | hp
  · apply axial k g a b c (u*p-k*v*q) (u*q+v*p)
    linear_combination (p^2+k*q^2)*hu + a*hp
  · obtain ⟨r,s,hr⟩ := halve_product k p q x y b hp he
    refine ⟨![r,s,u*z-k*v*w,u*w+v*z,0,0],?_⟩
    change (g*a)*(r^2+k*s^2)+(g*b)*((u*z-k*v*w)^2+k*(u*w+v*z)^2)+c*(0^2+k*0^2) = _
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination g*a*hr + 2*g*b*(z^2+k*w^2)*hu + g*a*b*h
  · obtain ⟨r,s,hr⟩ := halve_product k u v x y a hu he
    refine ⟨![p*z-k*q*w,p*w+q*z,r,s,0,0],?_⟩
    change (g*a)*((p*z-k*q*w)^2+k*(p*w+q*z)^2)+(g*b)*(r^2+k*s^2)+c*(0^2+k*0^2) = _
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination g*b*hr + 2*g*a*(z^2+k*w^2)*hp + g*a*b*h
  · obtain ⟨r,s,hr⟩ := halve_product k u v p q a hu ⟨b,hp⟩
    apply axial k g a b c r s
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination hr + a*hp

-- For a positive definite binary form with determinant k, first reduce the
-- middle coefficient by a unimodular substitution. If the new last coefficient
-- is smaller than the first, exchange the variables and repeat.
private lemma binary_reduce (k : ℤ) (hk : k ∈ ({4,5,6,7,10} : Finset ℤ))
    (n x c : ℤ) (hn : 0 < n) (h : n*c = x^2+k) :
    ∃ u v : ℤ, n*u^2 + 2*x*u*v + c*v^2 = 1 ∨ n*u^2 + 2*x*u*v + c*v^2 = 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  let P (N : ℕ) := ∀ n x c : ℤ, n.toNat = N → 0 < n → n*c = x^2+k →
    ∃ u v : ℤ, n*u^2 + 2*x*u*v + c*v^2 = 1 ∨ n*u^2 + 2*x*u*v + c*v^2 = 2
  have step (N : ℕ) : P N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro n x c hN hn he
      let t := (n-2*x)/(2*n)
      let r := x+n*t
      let d := c+2*x*t+n*t^2
      have hd : n*d = r^2+k := by
        dsimp only [d,r]
        linear_combination he
      have hd0 : 0 < d := by
        apply pos_of_mul_pos_right _ hn.le
        rw [hd]
        linarith only [sq_nonneg r, show 0 < k by omega]
      have hr : -n ≤ 2*r ∧ 2*r ≤ n := by
        have hm := Int.emod_nonneg (n-2*x) (show 2*n ≠ 0 by omega)
        have hl := Int.emod_lt_of_pos (n-2*x) (show 0 < 2*n by omega)
        have hr' : n-2*r = (n-2*x)%(2*n) := by
          dsimp only [r,t]
          rw [Int.emod_def]
          ring
        omega
      by_cases hlt : d < n
      · obtain ⟨u,v,hv⟩ := ih d.toNat (by omega) d r n rfl hd0 (by rw [mul_comm,hd])
        have eq : n*(v+t*u)^2 + 2*x*(v+t*u)*u + c*u^2 = d*u^2 + 2*r*u*v + n*v^2 := by
          dsimp only [d,r]
          ring
        exact ⟨v+t*u,u,by rw [eq]; exact hv⟩
      -- At termination 3n² ≤ 4k. The only possible exception n=3
      -- would require a square congruent to −7 or −10 modulo three.
      have bound : 3*n^2 ≤ 4*k := by
        have hs := sq_le_sq' hr.1 hr.2
        linarith only [hs, hd, mul_le_mul_of_nonneg_left (le_of_not_gt hlt) hn.le]
      have hsmall : n ≤ 2 := by
        by_contra! hbig
        have h3 : n = 3 := by
          by_contra h3
          nlinarith only [bound, show k ≤ 10 by omega, show 4 ≤ n by omega]
        rw [h3] at hd bound hr
        rcases show r = -1 ∨ r = 0 ∨ r = 1 by omega with e | e | e <;>
          rw [e] at hd <;> norm_num at hd bound <;> omega
      refine ⟨1,0,?_⟩
      simp only [one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero]
      omega
  exact step n.toNat n x c rfl hn h

/-- A square root of −k modulo n suffices to represent n or 2n by X²+kY².
The modulus may be composite. -/
theorem small_norm (k : ℤ) (hk : k ∈ ({4,5,6,7,10} : Finset ℤ))
    (n x : ℤ) (hn : 0 < n) (h : n ∣ x^2 + k) :
    ∃ u v : ℤ, u^2 + k*v^2 = n ∨ u^2 + k*v^2 = 2*n := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨u,v,hu⟩ := binary_reduce k hk n x c hn hc.symm
  have eq : (n*u+x*v)^2 + k*v^2 = n*(n*u^2 + 2*x*u*v + c*v^2) := by
    linear_combination v^2 * hc
  refine ⟨n*u+x*v,v,?_⟩
  rw [eq]
  rcases hu with h1 | h2
  · exact .inl (by rw [h1, mul_one])
  · exact .inr (by rw [h2, mul_comm])

-- For a positive definite binary form with determinant 2, first reduce the
-- middle coefficient by a unimodular substitution. If the new last coefficient
-- is smaller than the first, exchange the variables and repeat.
private lemma reduce_two
    (n x c : ℤ) (hn : 0 < n) (h : n*c = x^2+2) :
    ∃ u v : ℤ, n*u^2 + 2*x*u*v + c*v^2 = 1 := by
  let P (N : ℕ) := ∀ n x c : ℤ, n.toNat = N → 0 < n → n*c = x^2+2 →
    ∃ u v : ℤ, n*u^2 + 2*x*u*v + c*v^2 = 1
  have step (N : ℕ) : P N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro n x c hN hn he
      let t := (n-2*x)/(2*n)
      let r := x+n*t
      let d := c+2*x*t+n*t^2
      have hd : n*d = r^2+2 := by
        dsimp only [d,r]
        linear_combination he
      have hd0 : 0 < d := by
        apply pos_of_mul_pos_right _ hn.le
        rw [hd]
        linarith only [sq_nonneg r]
      have hr : -n ≤ 2*r ∧ 2*r ≤ n := by
        have hm := Int.emod_nonneg (n-2*x) (show 2*n ≠ 0 by omega)
        have hl := Int.emod_lt_of_pos (n-2*x) (show 0 < 2*n by omega)
        have hr' : n-2*r = (n-2*x)%(2*n) := by
          dsimp only [r,t]
          rw [Int.emod_def]
          ring
        omega
      by_cases hlt : d < n
      · obtain ⟨u,v,hv⟩ := ih d.toNat (by omega) d r n rfl hd0 (by rw [mul_comm,hd])
        have eq : n*(v+t*u)^2 + 2*x*(v+t*u)*u + c*u^2 = d*u^2 + 2*r*u*v + n*v^2 := by
          dsimp only [d,r]
          ring
        exact ⟨v+t*u,u,by rw [eq]; exact hv⟩
      -- At determinant 2, a reduced positive form must represent 1.
      have bound : 3*n^2 ≤ 8 := by
        have hs := sq_le_sq' hr.1 hr.2
        linarith only [hs, hd, mul_le_mul_of_nonneg_left (le_of_not_gt hlt) hn.le]
      have h1 : n = 1 := by
        by_contra h1
        nlinarith only [bound, show 2 ≤ n by omega]
      exact ⟨1,0,by rw [h1]; ring⟩
  exact step n.toNat n x c rfl hn h

private lemma norm_two (x n : ℤ) (hn : 0 < n) (hd : n ∣ x^2+2) :
    ∃ u v : ℤ, u^2 + 2*v^2 = n := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨u,v,hu⟩ := reduce_two n x c hn hc.symm
  refine ⟨n*u+x*v,v,?_⟩
  linear_combination n*hu + v^2*hc

-- If all positive divisors of A are norms, the same holds for 2A.
private lemma double_divisors (A : ℤ)
    (h : ∀ n : ℤ, 0 < n → n ∣ A → ∃ u v : ℤ, u^2 + 2*v^2 = n)
    (b : ℤ) (hb : 0 < b) (hd : b ∣ 2*A) :
    ∃ u v : ℤ, u^2 + 2*v^2 = b := by
  obtain ⟨d,hd⟩ := hd
  by_cases he : 2 ∣ b
  · obtain ⟨r,rfl⟩ := he
    obtain ⟨u,v,hu⟩ := h r (by omega) ⟨d, by linarith only [hd]⟩
    exact ⟨2*v,u,by linarith only [hu]⟩
  obtain ⟨r,hr⟩ : ∃ r : ℤ, b = 2*r+1 := ⟨b/2, by omega⟩
  apply h b hb
  exact ⟨A-r*d,by linear_combination -A*hr - r*hd⟩

private lemma even_of_square (x : ℤ) (hx : 2 ∣ x^2) : 2 ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero, sq, Int.mul_emod] at hx
  by_contra h
  rw [show x%2 = 1 by omega] at hx
  contradiction

/-- Every positive divisor of x²+8 has the form u²+2v².
First choose an even representative of the root, then absorb the factor 4. -/
lemma eight_split (b x : ℤ) (hb : 0 < b) (hd : b ∣ x^2+8) :
    ∃ u v : ℤ, u^2 + 2*v^2 = b := by
  obtain ⟨t,ht⟩ : ∃ t : ℤ, b ∣ 2*(2*(t^2+2)) := by
    by_cases he : 2 ∣ x
    · obtain ⟨t,rfl⟩ := he
      exact ⟨t, by convert hd using 1; ring⟩
    have ho : ¬ 2 ∣ b := by
      intro h
      have hx := dvd_trans h hd
      exact he (even_of_square x (by omega))
    obtain ⟨t,ht⟩ : 2 ∣ x+b := by omega
    obtain ⟨d,hd⟩ := hd
    exact ⟨t,d+2*x+b,by linear_combination hd - (x+b+2*t)*ht⟩
  exact double_divisors _ (double_divisors _ (norm_two t)) b hb ht

/-- For even b represented by u²+2v² the value 2b is represented by p²+8q². -/
lemma eight_even (b u v : ℤ) (he : 2 ∣ b) (h : u^2+2*v^2=b) :
    ∃ p q : ℤ, p^2+8*q^2=2*b := by
  obtain ⟨t,rfl⟩ := even_of_square u (by omega)
  exact ⟨2*v,t,by linarith only [h]⟩

-- If d is odd, the congruence hypothesis forces a to be odd too.
-- Thus multiplying the first pair by h+j√(-2) gives an even second coordinate.
theorem eight_odd
    (Q : ∀ n : ℕ, ∃ p q r s : ℤ, p^2+2*q^2+4*r^2+8*s^2=(n : ℤ))
    (b c h j : ℤ) (hb : h^2+2*j^2=b) (ho : b % 2 = 1) (hj : j % 2 = 1)
    (hc : 0<c) (hm : c%4 ≠ 2) :
    ∃ x y z w : ℤ, x^2+8*y^2+b*(z^2+8*w^2)=b*c := by
  obtain ⟨a,d,r,s,hq⟩ := Q c.toNat
  rw [Int.toNat_of_nonneg hc.le] at hq
  by_cases hd : d % 2 = 0
  · obtain ⟨t,rfl⟩ : ∃ t, d=2*t := ⟨d/2,by omega⟩
    refine ⟨2*(h*r-2*j*s),h*s+j*r,a,t,?_⟩
    linear_combination (4*r^2+8*s^2)*hb + b*hq
  obtain ⟨t,rfl⟩ : ∃ t, d=2*t+1 := ⟨d/2,by omega⟩
  have ha : a % 2 = 1 := by
    by_contra hn
    obtain ⟨u,rfl⟩ : ∃ u, a=2*u := ⟨a/2,by omega⟩
    have : c = 4*(u^2+2*t^2+2*t+r^2+2*s^2)+2 := by linear_combination -hq
    omega
  have hh : h % 2 = 1 := by
    by_contra hn
    obtain ⟨u,rfl⟩ : ∃ u, h=2*u := ⟨h/2,by omega⟩
    have : b = 2*(2*u^2+j^2) := by linear_combination -hb
    omega
  obtain ⟨u,rfl⟩ : ∃ u, a=2*u+1 := ⟨a/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, h+j=2*v := ⟨(h+j)/2,by omega⟩
  have he : h*(2*t+1)+j*(2*u+1) = 2*(h*t+j*u+v) := by linear_combination hv
  refine ⟨h*(2*u+1)-2*j*(2*t+1),h*t+j*u+v,2*r,s,?_⟩
  linear_combination ((2*u+1)^2+2*(2*t+1)^2)*hb + b*hq -
    2*(h*(2*t+1)+j*(2*u+1)+2*(h*t+j*u+v))*he

-- uses note #1056047
-- uses note #1056890
/-- The full universality hypothesis proposed by locopayjang for this step.
The even first norm in 'twice' forces x ≡ e y (mod 2). -/
theorem gram_universal :
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ e d : ℤ,
    (e = 0 ∨ e = 1) → 2 * d - e ^ 2 = k → ∀ n : ℕ, 0 < n →
    ∃ z w u v : ℤ, z ^ 2 + k * w ^ 2 +
      (2 * u ^ 2 + 2 * e * u * v + d * v ^ 2) = (n : ℤ) := by
  intro k hk e d _ hd n hn
  obtain ⟨x,y,z,w,h⟩ := twice k hk n (by omega)
  have he : 2 ∣ (x-e*y)^2 := by
    refine ⟨n-(z^2+k*w^2)-x*e*y+(e^2-d)*y^2,?_⟩
    linear_combination h + y^2*hd
  obtain ⟨u,hu⟩ := even_of_square _ he
  refine ⟨z,w,u,y,?_⟩
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination h + y^2*hd - (x+2*u+e*y)*hu

/-- Two independent local tests, with an arbitrary common scaling g and an
unrestricted third coefficient. No coprimality between a and b is required. -/
theorem root_pairs (k : ℤ) (hk : k ∈ ({4,5,6,7,10} : Finset ℤ))
    (g a b c : ℤ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y : ℤ) (hx : a ∣ x^2+k) (hy : b ∣ y^2+k) :
    ∃ f : Fin 6 → ℤ, (g*a)*(f 0^2+k*f 1^2)+(g*b)*(f 2^2+k*f 3^2)+c*(f 4^2+k*f 5^2)
      = (g*a)*(g*b)*c := by
  have hall : k ∈ ({4,5,6,7,8,10} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  exact lift_pairs k (twice k hall) g a b c hg hc (small_norm k hk a x ha hx)
    (small_norm k hk b y hb hy)

/-- Ratio three at k=8 also covers the parity excluded by eight_odd.
For even gc the last pair contributes c*g² and the other two give 2*c*g². -/
theorem eight_three (g c : ℤ) (hg : 0 < g) (hc : 0 < c) :
    ∃ x y z w r s : ℤ, g*(x^2+8*y^2)+(3*g)*(z^2+8*w^2)+c*(r^2+8*s^2) = g*(3*g)*c := by
  have hgc := mul_pos hg hc
  by_cases he : 2 ∣ g*c
  · obtain ⟨m,hm⟩ := he
    obtain ⟨x,y,z,w,h⟩ := universal1236 m.toNat
    rw [Int.toNat_of_nonneg (by omega)] at h
    exact ⟨2*x,y,2*z,w,g,0,by linear_combination 4*g*h - 2*g*hm⟩
  obtain ⟨x,y,z,w,h⟩ := eight_odd universal_1248 3 (g*c) 1 1
    (by decide) (by decide) (by decide) hgc (by omega)
  exact ⟨x,y,z,w,0,0,by linear_combination g*h⟩

/-- The two non-unit coefficients both obstruct the local test. -/
def H1 : Prop :=
  ∀ k ∈ ({4,5,6,7,8,10} : Finset ℤ), ∀ b c : ℕ,
    0 < b → b ≤ c → Squarefree b → Squarefree c →
    (∀ d : ℕ, 1 < d → d ∣ b → ¬ ∃ u v : ℤ, u^2+k*v^2 = (d : ℤ)) →
    (∀ d : ℕ, 1 < d → d ∣ c → ¬ ∃ u v : ℤ, u^2+k*v^2 = (d : ℤ)) →
    (¬ ∃ u v : ℤ, u^2+k*v^2 = ((b*c : ℕ) : ℤ)) →
    (¬ ∃ u v : ℤ, u^2+k*v^2 = 2*(b : ℤ)) →
    (¬ ∃ u v : ℤ, u^2+k*v^2 = 2*(c : ℤ)) →
    (∀ t : ℤ, ¬ (b : ℤ) ∣ t^2+k) → (∀ t : ℤ, ¬ (c : ℤ) ∣ t^2+k) →
    ∃ x y z w r s : ℤ, x^2+k*y^2+(b : ℤ)*(z^2+k*w^2)+(c : ℤ)*(r^2+k*s^2) = (b : ℤ)*c

/-- The exceptional parity at eight. Here b is an odd norm for the larger
order, and c is twice an odd integer which fails the local test. -/
def H2 : Prop :=
  ∀ b c : ℕ, 3 < b → 0 < c → Squarefree b → Squarefree c →
    (∀ d : ℕ, 1 < d → d ∣ b → ¬ ∃ u v : ℤ, u^2+8*v^2 = (d : ℤ)) →
    (∀ d : ℕ, 1 < d → d ∣ c → ¬ ∃ u v : ℤ, u^2+8*v^2 = (d : ℤ)) →
    (¬ ∃ u v : ℤ, u^2+8*v^2 = ((b*c : ℕ) : ℤ)) →
    (∃ t : ℤ, (b : ℤ) ∣ t^2+8) →
    (∃ h j : ℤ, h^2+2*j^2 = (b : ℤ) ∧ h%2 = 1 ∧ j%2 = 1) →
    (c : ℤ)%4 = 2 → (¬ ∃ u v : ℤ, u^2+2*v^2 = (c : ℤ)) →
    ∃ x y z w r s : ℤ, x^2+8*y^2+(b : ℤ)*(z^2+8*w^2)+(c : ℤ)*(r^2+8*s^2) = (b : ℤ)*c

theorem main : H1 → H2 → OMA.R_mo_250801_R1.H1 := by
  intro obstructed exceptional k hk
  let prim (b : ℕ) := ∀ d : ℕ, 1 < d → d ∣ b → ¬ ∃ u v : ℤ, u^2+k*v^2 = (d : ℤ)
  let norm (a : ℕ) := ∃ u v : ℤ, u^2+k*v^2 = (a : ℤ)
  let sol (b c : ℕ) := ∃ x y z w r s : ℤ,
    x^2+k*y^2+(b : ℤ)*(z^2+k*w^2)+(c : ℤ)*(r^2+k*s^2) = (b : ℤ)*c
  have flip {b c : ℕ} (h : sol b c) : sol c b := by
    obtain ⟨x,y,z,w,r,s,h⟩ := h
    exact ⟨x,y,r,s,z,w,by linear_combination h⟩
  have basic (b c : ℕ) (hc : 0 < c)
      (hb : ∃ u v : ℤ, u^2+k*v^2 = (b : ℤ) ∨ u^2+k*v^2 = 2*(b : ℤ)) : sol b c := by
    obtain ⟨f,h⟩ := lift_pairs k (twice k hk) 1 1 b c (by decide) (by omega)
      ⟨1,0,Or.inl (by simp)⟩ hb
    exact ⟨f 0,f 1,f 2,f 3,f 4,f 5,by simpa only [one_mul] using h⟩
  have local_case (b c : ℕ) (hb : 0 < b) (hc : 0 < c) (sb : Squarefree b)
      (sc : Squarefree c) (pb : prim b) (pc : prim c) (hn : ¬ norm (b*c))
      (t : ℤ) (ht : (b : ℤ) ∣ t^2+k) : sol b c := by
    by_cases h8 : k = 8
    · subst k
      obtain ⟨h,j,hj⟩ := eight_split b t (by omega) ht
      by_cases he : 2 ∣ (b : ℤ)
      · obtain ⟨u,v,hu⟩ := eight_even b h j he hj
        exact basic b c hc ⟨u,v,Or.inr hu⟩
      by_cases je : 2 ∣ j
      · obtain ⟨l,rfl⟩ := je
        exact basic b c hc ⟨h,l,Or.inl (by linarith only [hj])⟩
      by_cases hm : (c : ℤ)%4 = 2
      · by_cases hrep : ∃ u v : ℤ, u^2+2*v^2 = (c : ℤ)
        · obtain ⟨u,v,hu⟩ := hrep
          obtain ⟨p,q,hp⟩ := eight_even c u v (by omega) hu
          exact flip (basic c b hb ⟨p,q,Or.inr hp⟩)
        have hh : h%2 = 1 := by
          by_contra bad
          obtain ⟨l,rfl⟩ : 2 ∣ h := by omega
          apply he
          exact ⟨2*l^2+j^2, by linarith only [hj]⟩
        have low : 3 ≤ b := by
          have h1 : 1 ≤ h^2 := by have := sq_pos_of_ne_zero (show h ≠ 0 by omega); omega
          have h2 : 1 ≤ j^2 := by have := sq_pos_of_ne_zero (show j ≠ 0 by omega); omega
          omega
        rcases low.eq_or_lt with h3 | large
        · subst b
          obtain ⟨x,y,z,w,r,s,h⟩ := eight_three 1 c (by decide) (by omega)
          exact ⟨x,y,z,w,r,s,by simpa using h⟩
        exact exceptional b c large hc sb sc pb pc hn ⟨t,ht⟩ ⟨h,j,hj,hh,by omega⟩ hm hrep
      obtain ⟨x,y,z,w,hw⟩ := eight_odd universal_1248 b c h j hj (by omega)
        (by omega) (by omega) hm
      exact ⟨x,y,z,w,0,0,by simpa using hw⟩
    have hk' : k ∈ ({4,5,6,7,10} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      tauto
    exact basic b c hc (small_norm k hk' b t (by omega) ht)
  have pair (b c : ℕ) (hb : 0 < b) (hc : 0 < c) (sb : Squarefree b)
      (sc : Squarefree c) (pb : prim b) (pc : prim c) (hn : ¬ norm (b*c)) : sol b c := by
    have hn' : ¬ norm (c*b) := by rwa [Nat.mul_comm]
    by_contra bad
    have nb : ¬ ∃ u v : ℤ, u^2+k*v^2 = 2*(b : ℤ) := by
      rintro ⟨u,v,h⟩
      exact bad (basic b c hc ⟨u,v,Or.inr h⟩)
    have nc : ¬ ∃ u v : ℤ, u^2+k*v^2 = 2*(c : ℤ) := by
      rintro ⟨u,v,h⟩
      exact bad (flip (basic c b hb ⟨u,v,Or.inr h⟩))
    have rb : ∀ t : ℤ, ¬ (b : ℤ) ∣ t^2+k :=
      fun t ht => bad (local_case b c hb hc sb sc pb pc hn t ht)
    have rc : ∀ t : ℤ, ¬ (c : ℤ) ∣ t^2+k :=
      fun t ht => bad (flip (local_case c b hc hb sc sb pc pb hn' t ht))
    rcases le_total b c with h | h
    · exact bad (obstructed k hk b c hb h sb sc pb pc hn nb nc rb rc)
    · exact bad (flip (obstructed k hk c b hc h sc sb pc pb hn' nc nb rc rb))
  -- The cyclic placements follow locopayjang's reduction in note #1056890.
  intro a b c ha hb hc unit sa sb sc pa pb pc noPair
  rcases unit with rfl | rfl | rfl
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair b c hb hc sb sc pb pc noPair.2.1
    refine ⟨x, y, z, w, r, s, ?_⟩
    change (1 : ℤ) * (x ^ 2 + k * y ^ 2) + (b : ℤ) * (z ^ 2 + k * w ^ 2) +
      (c : ℤ) * (r ^ 2 + k * s ^ 2) = 1 * (b : ℤ) * c
    simpa only [one_mul] using h
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair c a hc ha sc sa pc pa noPair.2.2
    refine ⟨r, s, x, y, z, w, ?_⟩
    change (a : ℤ) * (r ^ 2 + k * s ^ 2) + 1 * (x ^ 2 + k * y ^ 2) +
      (c : ℤ) * (z ^ 2 + k * w ^ 2) = (a : ℤ) * 1 * c
    linear_combination h
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair a b ha hb sa sb pa pb noPair.1
    refine ⟨z, w, r, s, x, y, ?_⟩
    change (a : ℤ) * (z ^ 2 + k * w ^ 2) + (b : ℤ) * (r ^ 2 + k * s ^ 2) +
      1 * (x ^ 2 + k * y ^ 2) = (a : ℤ) * b * 1
    linear_combination h

end OMA.R_mo_250801_R1_H1_R1
