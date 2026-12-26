import OMAReductions.R_oeis_a275299_R1_H2_R1_H1_R1

-- Credit: @billylubanski
/- For each parity of d separately, ask for positive off-diagonal mass
of the signed divisor sums. The even branch allows residual valuation
one or two; the odd branch requires no normalization. These have
different admissible congruence classes. The character is zero at even
divisors. A nonzero score forces every inert prime exponent to be even.
The finite cases below are unconditional, with explicit factorizations.
The list comes from a finite search, which the proof need not trust.
The character argument is adapted from our SignedShifts wiki lemma
6d6c1a155447008f92e2. -/
namespace OMA.R_oeis_a275299_R1_H2_R1_H1_R1_H2_R1
open ArithmeticFunction

/-- Odd differences, so the residual is odd. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n → n ∉ ([10095, 10629, 10756, 10914, 10991, 11264, 11424, 11656, 11684, 11796, 13231, 13703, 13839, 14583, 15071, 15519, 15863, 17144, 18735, 19096, 20135, 21255, 29864] : List ℕ) →
  let M := fun t : ℕ × ℕ => 2*n - (2*t.1^3+t.2^2)
  let B := ((Finset.range (2*n+1)).product (Finset.range (2*n+1))).filter
    (fun t => t.2 % 2 = 1 ∧ t.1 = t.2 + (t.1-t.2).sqrt^2 ∧
      2*t.1^3+t.2^2 < 2*n ∧ M t % 8 ≠ 0)
  let S := fun t : ℕ × ℕ => ∑ q ∈ (M t).divisors, ZMod.χ₈' (q : ℕ)
  (∑ t ∈ B, (S t)^2) < (∑ t ∈ B, S t)^2

/-- Even differences, removing residuals divisible by eight. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → n ∉ ([10095, 10629, 10756, 10914, 10991, 11264, 11424, 11656, 11684, 11796, 13231, 13703, 13839, 14583, 15071, 15519, 15863, 17144, 18735, 19096, 20135, 21255, 29864] : List ℕ) →
  let M := fun t : ℕ × ℕ => 2*n - (2*t.1^3+t.2^2)
  let B := ((Finset.range (2*n+1)).product (Finset.range (2*n+1))).filter
    (fun t => t.2 % 2 = 0 ∧ t.1 = t.2 + (t.1-t.2).sqrt^2 ∧
      2*t.1^3+t.2^2 < 2*n ∧ M t % 8 ≠ 0)
  let S := fun t : ℕ × ℕ => ∑ q ∈ (M t).divisors, ZMod.χ₈' (q : ℕ)
  (∑ t ∈ B, (S t)^2) < (∑ t ∈ B, S t)^2

theorem signed_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m*n).divisors, ZMod.χ₈' d) =
      (∑ d ∈ m.divisors, ZMod.χ₈' d) * (∑ d ∈ n.divisors, ZMod.χ₈' d) := by
  let f : ArithmeticFunction ℤ := toArithmeticFunction (fun d : ℕ => ZMod.χ₈' d)
  have hf : f.IsMultiplicative :=
    DirichletCharacter.isMultiplicative_toArithmeticFunction ZMod.χ₈'
  have hz := (isMultiplicative_zeta.natCast (R := ℤ)).mul hf
  have he (a : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * f) a = (∑ d ∈ a.divisors, ZMod.χ₈' d) := by
    rw [coe_zeta_mul_apply]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [f, toArithmeticFunction, Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)]
  simpa only [he] using hz.map_mul_of_coprime h



/-- The finite exceptions to the two odd and two even shift test. -/
theorem paritySupport {m : ℕ} (hm : m.Prime) (hs : m = 2 ∨ m % 8 = 1 ∨ m % 8 = 3) :
    ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 := by
  intro p hp h
  exact (Nat.prime_dvd_prime_iff_eq hp hm).mp h ▸ hs

theorem parityProduct {a b : ℕ}
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3)
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) :
    ∀ p : ℕ, p.Prime → p ∣ (a*b) → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

theorem parityUnit : ∀ p : ℕ, p.Prime → p ∣ 1 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 := by
  intro p hp h
  exact (hp.not_dvd_one h).elim

theorem parityFinite (n : ℕ) : ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*n ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).Finite := by
  refine (Set.finite_Iic ((2*n,2*n) : ℕ × ℕ)).subset ?_
  rintro ⟨x,d⟩ ⟨_,z,m,he,_⟩
  change 2*x^3 + d^2 + z^2*m = 2*n at he
  have hx := Nat.le_self_pow (by decide : 3 ≠ 0) x
  have hd := Nat.le_self_pow (by decide : 2 ≠ 0) d
  exact ⟨show x ≤ 2*n by omega, show d ≤ 2*n by omega⟩

theorem parityEntry (n x d s z : ℕ) {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3)
    (hs : x = d + s*s) (he : 2*x^3 + d^2 + z^2*m = 2*n) :
    (x,d) ∈ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*n ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)) := by
  refine ⟨⟨(s : ℤ), ?_⟩, z, m, he, hm⟩
  change (x : ℤ) - d = (s : ℤ)*s
  rw [hs]
  push_cast
  ring

theorem parityCount {S : Set (ℕ × ℕ)} {a b c d : ℕ × ℕ}
    (hf : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hw : ({a,b,c,d} : Finset (ℕ × ℕ)).card = 4) : 4 ≤ S.ncard := by
  rw [← hw, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ hf
  intro p hp
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> assumption

theorem parityP2 : ∀ p : ℕ, p.Prime → p ∣ 2 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP3 : ∀ p : ℕ, p.Prime → p ∣ 3 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP11 : ∀ p : ℕ, p.Prime → p ∣ 11 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP17 : ∀ p : ℕ, p.Prime → p ∣ 17 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP19 : ∀ p : ℕ, p.Prime → p ∣ 19 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP41 : ∀ p : ℕ, p.Prime → p ∣ 41 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP43 : ∀ p : ℕ, p.Prime → p ∣ 43 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP59 : ∀ p : ℕ, p.Prime → p ∣ 59 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP67 : ∀ p : ℕ, p.Prime → p ∣ 67 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP73 : ∀ p : ℕ, p.Prime → p ∣ 73 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP83 : ∀ p : ℕ, p.Prime → p ∣ 83 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP89 : ∀ p : ℕ, p.Prime → p ∣ 89 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP97 : ∀ p : ℕ, p.Prime → p ∣ 97 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP107 : ∀ p : ℕ, p.Prime → p ∣ 107 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP137 : ∀ p : ℕ, p.Prime → p ∣ 137 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP139 : ∀ p : ℕ, p.Prime → p ∣ 139 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP179 : ∀ p : ℕ, p.Prime → p ∣ 179 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP211 : ∀ p : ℕ, p.Prime → p ∣ 211 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP233 : ∀ p : ℕ, p.Prime → p ∣ 233 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP241 : ∀ p : ℕ, p.Prime → p ∣ 241 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP331 : ∀ p : ℕ, p.Prime → p ∣ 331 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP353 : ∀ p : ℕ, p.Prime → p ∣ 353 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP401 : ∀ p : ℕ, p.Prime → p ∣ 401 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP409 : ∀ p : ℕ, p.Prime → p ∣ 409 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP443 : ∀ p : ℕ, p.Prime → p ∣ 443 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP491 : ∀ p : ℕ, p.Prime → p ∣ 491 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP499 : ∀ p : ℕ, p.Prime → p ∣ 499 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP523 : ∀ p : ℕ, p.Prime → p ∣ 523 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP593 : ∀ p : ℕ, p.Prime → p ∣ 593 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP787 : ∀ p : ℕ, p.Prime → p ∣ 787 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP827 : ∀ p : ℕ, p.Prime → p ∣ 827 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP947 : ∀ p : ℕ, p.Prime → p ∣ 947 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP977 : ∀ p : ℕ, p.Prime → p ∣ 977 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP1259 : ∀ p : ℕ, p.Prime → p ∣ 1259 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP1627 : ∀ p : ℕ, p.Prime → p ∣ 1627 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP1811 : ∀ p : ℕ, p.Prime → p ∣ 1811 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP1913 : ∀ p : ℕ, p.Prime → p ∣ 1913 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP2243 : ∀ p : ℕ, p.Prime → p ∣ 2243 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP2953 : ∀ p : ℕ, p.Prime → p ∣ 2953 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP3001 : ∀ p : ℕ, p.Prime → p ∣ 3001 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP3019 : ∀ p : ℕ, p.Prime → p ∣ 3019 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP5449 : ∀ p : ℕ, p.Prime → p ∣ 5449 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP6833 : ∀ p : ℕ, p.Prime → p ∣ 6833 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP7499 : ∀ p : ℕ, p.Prime → p ∣ 7499 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP8443 : ∀ p : ℕ, p.Prime → p ∣ 8443 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP8641 : ∀ p : ℕ, p.Prime → p ∣ 8641 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP8713 : ∀ p : ℕ, p.Prime → p ∣ 8713 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP12763 : ∀ p : ℕ, p.Prime → p ∣ 12763 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityP20147 : ∀ p : ℕ, p.Prime → p ∣ 20147 → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 :=
  paritySupport (by norm_num) (by decide)

theorem parityCase10095 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*10095 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 10095)
    (parityEntry 10095 19 10 3 6 (parityProduct parityP3 parityP59) (by decide) (by decide))
    (parityEntry 10095 17 1 4 1 (parityProduct parityP43 parityP241) (by decide) (by decide))
    (parityEntry 10095 21 21 0 1 (parityProduct parityP3 parityP409) (by decide) (by decide))
    (parityEntry 10095 1 1 0 3 parityP2243 (by decide) (by decide))
    (by decide)

theorem parityCase10629 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*10629 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 10629)
    (parityEntry 10629 11 10 1 136 parityUnit (by decide) (by decide))
    (parityEntry 10629 21 12 3 36 parityP2 (by decide) (by decide))
    (parityEntry 10629 15 15 0 69 parityP3 (by decide) (by decide))
    (parityEntry 10629 9 0 3 30 (parityProduct parityP2 parityP11) (by decide) (by decide))
    (by decide)

theorem parityCase10756 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*10756 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 10756)
    (parityEntry 10756 15 11 2 121 parityUnit (by decide) (by decide))
    (parityEntry 10756 19 15 2 87 parityUnit (by decide) (by decide))
    (parityEntry 10756 4 0 2 18 (parityProduct parityP2 (parityProduct parityP3 parityP11)) (by decide) (by decide))
    (parityEntry 10756 20 16 2 6 (parityProduct parityP2 parityP73) (by decide) (by decide))
    (by decide)

theorem parityCase10914 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*10914 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 10914)
    (parityEntry 10914 22 13 3 11 parityP3 (by decide) (by decide))
    (parityEntry 10914 22 22 0 4 parityP3 (by decide) (by decide))
    (parityEntry 10914 1 1 0 15 parityP97 (by decide) (by decide))
    (parityEntry 10914 0 0 0 2 (parityProduct parityP3 (parityProduct parityP17 parityP107)) (by decide) (by decide))
    (by decide)

theorem parityCase10991 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*10991 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 10991)
    (parityEntry 10991 13 12 1 14 parityP89 (by decide) (by decide))
    (parityEntry 10991 5 5 0 7 parityP443 (by decide) (by decide))
    (parityEntry 10991 21 21 0 1 parityP3019 (by decide) (by decide))
    (parityEntry 10991 9 5 2 1 (parityProduct parityP3 parityP6833) (by decide) (by decide))
    (by decide)

theorem parityCase11264 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*11264 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 11264)
    (parityEntry 11264 20 16 2 56 parityP2 (by decide) (by decide))
    (parityEntry 11264 0 0 0 32 (parityProduct parityP2 parityP11) (by decide) (by decide))
    (parityEntry 11264 12 8 2 24 (parityProduct parityP3 parityP11) (by decide) (by decide))
    (parityEntry 11264 22 22 0 2 (parityProduct parityP11 parityP17) (by decide) (by decide))
    (by decide)

theorem parityCase11424 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*11424 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 11424)
    (parityEntry 11424 16 16 0 120 parityUnit (by decide) (by decide))
    (parityEntry 11424 10 6 2 22 parityP43 (by decide) (by decide))
    (parityEntry 11424 4 4 0 4 (parityProduct parityP3 (parityProduct parityP11 parityP43)) (by decide) (by decide))
    (parityEntry 11424 21 12 3 1 (parityProduct parityP2 (parityProduct parityP3 (parityProduct parityP17 parityP41))) (by decide) (by decide))
    (by decide)

theorem parityCase11656 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*11656 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 11656)
    (parityEntry 11656 20 16 2 84 parityUnit (by decide) (by decide))
    (parityEntry 11656 20 20 0 48 parityP3 (by decide) (by decide))
    (parityEntry 11656 15 15 0 31 parityP17 (by decide) (by decide))
    (parityEntry 11656 20 4 4 8 (parityProduct parityP2 (parityProduct parityP3 parityP19)) (by decide) (by decide))
    (by decide)

theorem parityCase11684 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*11684 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 11684)
    (parityEntry 11684 7 6 1 13 (parityProduct parityP2 parityP67) (by decide) (by decide))
    (parityEntry 11684 15 15 0 13 parityP97 (by decide) (by decide))
    (parityEntry 11684 9 8 1 1 (parityProduct parityP2 (parityProduct parityP3 (parityProduct parityP11 parityP331))) (by decide) (by decide))
    (parityEntry 11684 12 8 2 2 (parityProduct parityP2 (parityProduct parityP3 parityP827)) (by decide) (by decide))
    (by decide)

theorem parityCase11796 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*11796 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 11796)
    (parityEntry 11796 12 12 0 14 (parityProduct parityP2 (parityProduct parityP3 parityP17)) (by decide) (by decide))
    (parityEntry 11796 7 7 0 1 (parityProduct parityP3 (parityProduct parityP19 parityP401)) (by decide) (by decide))
    (parityEntry 11796 20 4 4 2 (parityProduct parityP2 parityP947) (by decide) (by decide))
    (parityEntry 11796 4 4 0 2 (parityProduct parityP2 (parityProduct parityP3 parityP977)) (by decide) (by decide))
    (by decide)

theorem parityCase13231 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*13231 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 13231)
    (parityEntry 13231 23 22 1 2 (parityProduct parityP3 parityP137) (by decide) (by decide))
    (parityEntry 13231 17 13 2 1 (parityProduct parityP3 (parityProduct parityP11 parityP499)) (by decide) (by decide))
    (parityEntry 13231 17 17 0 1 (parityProduct parityP3 parityP5449) (by decide) (by decide))
    (parityEntry 13231 21 21 0 1 parityP7499 (by decide) (by decide))
    (by decide)

theorem parityCase13703 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*13703 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 13703)
    (parityEntry 13703 1 1 0 1 (parityProduct parityP67 parityP409) (by decide) (by decide))
    (parityEntry 13703 21 5 4 1 (parityProduct parityP3 parityP2953) (by decide) (by decide))
    (parityEntry 13703 21 21 0 1 parityP8443 (by decide) (by decide))
    (parityEntry 13703 9 5 2 1 (parityProduct parityP3 parityP8641) (by decide) (by decide))
    (by decide)

theorem parityCase13839 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*13839 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 13839)
    (parityEntry 13839 1 1 0 15 (parityProduct parityP3 parityP41) (by decide) (by decide))
    (parityEntry 13839 5 5 0 1 (parityProduct parityP67 parityP409) (by decide) (by decide))
    (parityEntry 13839 23 14 3 2 parityP787 (by decide) (by decide))
    (parityEntry 13839 9 9 0 1 (parityProduct parityP3 parityP8713) (by decide) (by decide))
    (by decide)

theorem parityCase14583 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*14583 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 14583)
    (parityEntry 14583 5 4 1 170 parityUnit (by decide) (by decide))
    (parityEntry 14583 21 21 0 1 (parityProduct parityP3 (parityProduct parityP19 parityP179)) (by decide) (by decide))
    (parityEntry 14583 13 13 0 1 (parityProduct parityP3 (parityProduct parityP59 parityP139)) (by decide) (by decide))
    (parityEntry 14583 17 1 4 1 (parityProduct parityP83 parityP233) (by decide) (by decide))
    (by decide)

theorem parityCase15071 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*15071 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 15071)
    (parityEntry 15071 23 22 1 22 parityP11 (by decide) (by decide))
    (parityEntry 15071 9 5 2 1 (parityProduct parityP3 (parityProduct parityP41 parityP233)) (by decide) (by decide))
    (parityEntry 15071 21 17 2 3 parityP1259 (by decide) (by decide))
    (parityEntry 15071 17 13 2 1 parityP20147 (by decide) (by decide))
    (by decide)

theorem parityCase15519 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*15519 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 15519)
    (parityEntry 15519 13 13 0 5 (parityProduct parityP3 parityP353) (by decide) (by decide))
    (parityEntry 15519 23 14 3 2 parityP1627 (by decide) (by decide))
    (parityEntry 15519 5 1 2 1 (parityProduct parityP17 parityP1811) (by decide) (by decide))
    (parityEntry 15519 17 13 2 1 (parityProduct parityP11 parityP1913) (by decide) (by decide))
    (by decide)

theorem parityCase15863 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*15863 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 15863)
    (parityEntry 15863 21 20 1 2 (parityProduct parityP3 (parityProduct parityP11 parityP97)) (by decide) (by decide))
    (parityEntry 15863 9 5 2 1 (parityProduct parityP3 (parityProduct parityP17 parityP593)) (by decide) (by decide))
    (parityEntry 15863 5 1 2 5 parityP1259 (by decide) (by decide))
    (parityEntry 15863 21 21 0 1 parityP12763 (by decide) (by decide))
    (by decide)

theorem parityCase17144 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*17144 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 17144)
    (parityEntry 17144 3 3 0 185 parityUnit (by decide) (by decide))
    (parityEntry 17144 8 8 0 20 parityP83 (by decide) (by decide))
    (parityEntry 17144 4 4 0 4 (parityProduct parityP2 (parityProduct parityP11 parityP97)) (by decide) (by decide))
    (parityEntry 17144 24 8 4 4 (parityProduct parityP3 parityP137) (by decide) (by decide))
    (by decide)

theorem parityCase18735 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*18735 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 18735)
    (parityEntry 18735 9 8 1 2 (parityProduct parityP11 (parityProduct parityP19 parityP43)) (by decide) (by decide))
    (parityEntry 18735 19 10 3 18 parityP73 (by decide) (by decide))
    (parityEntry 18735 25 24 1 2 (parityProduct parityP17 parityP83) (by decide) (by decide))
    (parityEntry 18735 9 0 3 2 (parityProduct parityP3 parityP3001) (by decide) (by decide))
    (by decide)

theorem parityCase19096 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*19096 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 19096)
    (parityEntry 19096 16 0 4 100 parityP3 (by decide) (by decide))
    (parityEntry 19096 16 16 0 52 parityP11 (by decide) (by decide))
    (parityEntry 19096 5 4 1 21 (parityProduct parityP2 parityP43) (by decide) (by decide))
    (parityEntry 19096 8 4 2 12 (parityProduct parityP2 (parityProduct parityP3 parityP43)) (by decide) (by decide))
    (by decide)

theorem parityCase20135 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*20135 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 20135)
    (parityEntry 20135 27 2 5 30 parityUnit (by decide) (by decide))
    (parityEntry 20135 27 26 1 2 (parityProduct parityP3 parityP19) (by decide) (by decide))
    (parityEntry 20135 5 4 1 2 (parityProduct parityP73 parityP137) (by decide) (by decide))
    (parityEntry 20135 21 12 3 2 (parityProduct parityP11 parityP491) (by decide) (by decide))
    (by decide)

theorem parityCase21255 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*21255 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 21255)
    (parityEntry 21255 17 16 1 22 parityP67 (by decide) (by decide))
    (parityEntry 21255 5 4 1 2 (parityProduct parityP59 parityP179) (by decide) (by decide))
    (parityEntry 21255 15 14 1 2 (parityProduct parityP17 parityP523) (by decide) (by decide))
    (parityEntry 21255 11 10 1 2 (parityProduct parityP19 parityP523) (by decide) (by decide))
    (by decide)

theorem parityCase29864 : 4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*29864 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  exact parityCount (parityFinite 29864)
    (parityEntry 29864 4 4 0 56 parityP19 (by decide) (by decide))
    (parityEntry 29864 16 12 2 8 (parityProduct parityP11 parityP73) (by decide) (by decide))
    (parityEntry 29864 24 24 0 4 (parityProduct parityP11 parityP179) (by decide) (by decide))
    (parityEntry 29864 29 20 3 5 (parityProduct parityP2 parityP211) (by decide) (by decide))
    (by decide)

theorem finiteCases (n : ℕ) (hn : n ∈ ([10095, 10629, 10756, 10914, 10991, 11264, 11424, 11656, 11684, 11796, 13231, 13703, 13839, 14583, 15071, 15519, 15863, 17144, 18735, 19096, 20135, 21255, 29864] : List ℕ)) :
    4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*n ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact parityCase10095
  · exact parityCase10629
  · exact parityCase10756
  · exact parityCase10914
  · exact parityCase10991
  · exact parityCase11264
  · exact parityCase11424
  · exact parityCase11656
  · exact parityCase11684
  · exact parityCase11796
  · exact parityCase13231
  · exact parityCase13703
  · exact parityCase13839
  · exact parityCase14583
  · exact parityCase15071
  · exact parityCase15519
  · exact parityCase15863
  · exact parityCase17144
  · exact parityCase18735
  · exact parityCase19096
  · exact parityCase20135
  · exact parityCase21255
  · exact parityCase29864


theorem splitOfScore (a : ℕ) :
    (∑ d ∈ a.divisors, ZMod.χ₈' d) ≠ 0 →
    ∃ z m : ℕ, z^2*m = a ∧ ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  induction a using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0,1,rfl,parityUnit⟩
  | prime_pow p k hp =>
    intro he
    by_cases hs : p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3
    · refine ⟨1,p^k,by simp,?_⟩
      intro l hl hd
      exact paritySupport hp hs l hl (hl.dvd_of_dvd_pow hd)
    have hv : ZMod.χ₈' p = -1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg, if_neg (fun h => hs (.inr h))]
      rcases hp.eq_two_or_odd with h|h
      · exact (hs (.inl h)).elim
      · omega
    have hk : Even k := by
      by_contra hn
      have ho : Even (k+1) := by simpa [Nat.even_add_one] using hn
      apply he
      rw [Nat.sum_divisors_prime_pow hp]
      simp only [Nat.cast_pow, map_pow, hv, neg_one_geom_sum, if_pos ho]
    obtain ⟨t,rfl⟩ := hk
    exact ⟨p^t,1,by simp [pow_add,sq],parityUnit⟩
  | coprime a b _ _ hc ia ib =>
    rw [signed_mul hc, mul_ne_zero_iff]
    rintro ⟨ha,hb⟩
    obtain ⟨z,m,rfl,hm⟩ := ia ha
    obtain ⟨w,l,rfl,hl⟩ := ib hb
    exact ⟨z*w,m*l,by ring,parityProduct hm hl⟩

theorem twoScores {B : Finset (ℕ × ℕ)} {S : ℕ × ℕ → ℤ}
    (h : (∑ t ∈ B, (S t)^2) < (∑ t ∈ B, S t)^2) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ S a ≠ 0 ∧ S b ≠ 0 := by
  have hn : (∑ t ∈ B, S t) ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at h
    exact (not_lt.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h
  obtain ⟨a,ha,hta⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  by_contra hc
  have hz : ∀ b ∈ B, b ≠ a → S b = 0 := by
    intro b hb hba
    by_contra htb
    exact hc ⟨a,ha,b,hb,hba.symm,hta,htb⟩
  have h1 := Finset.sum_eq_single_of_mem a ha hz
  have h2 : (∑ b ∈ B, (S b)^2) = (S a)^2 :=
    Finset.sum_eq_single_of_mem a ha fun b hb hba => by simp [hz b hb hba]
  rw [h1,h2] at h
  exact (lt_irrefl _ h)

theorem main : H1 → H2 → OMA.R_oeis_a275299_R1_H2_R1_H1_R1.H2 := by
  intro hodd heven n hn
  by_cases hsmall : n ∈ ([10095, 10629, 10756, 10914, 10991, 11264, 11424, 11656, 11684, 11796, 13231, 13703, 13839, 14583, 15071, 15519, 15863, 17144, 18735, 19096, 20135, 21255, 29864] : List ℕ)
  · exact finiteCases n hsmall
  let M := fun t : ℕ × ℕ => 2*n - (2*t.1^3+t.2^2)
  let B := fun i : ℕ => ((Finset.range (2*n+1)).product (Finset.range (2*n+1))).filter
    (fun t => t.2 % 2 = i ∧ t.1 = t.2 + (t.1-t.2).sqrt^2 ∧
      2*t.1^3+t.2^2 < 2*n ∧ M t % 8 ≠ 0)
  let S := fun t : ℕ × ℕ => ∑ q ∈ (M t).divisors, ZMod.χ₈' (q : ℕ)
  let U := ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
      ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*n ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ))
  have lift {i : ℕ} {t : ℕ × ℕ} (ht : t ∈ B i) (hs : S t ≠ 0) :
      t ∈ U ∧ t.2 % 2 = i := by
    obtain ⟨hi,hx,hl,_⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨z,m,he,hm⟩ := splitOfScore (M t) hs
    refine ⟨parityEntry n t.1 t.2 (t.1-t.2).sqrt z hm ?_ ?_,hi⟩
    · simpa only [sq] using hx
    · rw [he]
      exact Nat.add_sub_of_le hl.le
  obtain ⟨a,ha,b,hb,hab,hsa,hsb⟩ := twoScores (B := B 1) (S := S) (hodd n hn hsmall)
  obtain ⟨c,hc,d,hd,hcd,hsc,hsd⟩ := twoScores (B := B 0) (S := S) (heven n hn hsmall)
  obtain ⟨ua,pa⟩ := lift ha hsa
  obtain ⟨ub,pb⟩ := lift hb hsb
  obtain ⟨uc,pc⟩ := lift hc hsc
  obtain ⟨ud,pd⟩ := lift hd hsd
  have sep {x y : ℕ × ℕ} (px : x.2 % 2 = 1) (py : y.2 % 2 = 0) : x ≠ y := by
    rintro rfl
    omega
  refine parityCount (parityFinite n) ua ub uc ud ?_
  simp [hab,hcd,sep pa pc,sep pa pd,sep pb pc,sep pb pd]

end OMA.R_oeis_a275299_R1_H2_R1_H1_R1_H2_R1

