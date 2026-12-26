import OMAReductions.R_mse_5153990_R1_H2_R1

/-!
# The primitive branch: from a nonresidue certificate to Pythagorean generators

Let r be the inradius and s the semiperimeter of a primitive right triangle with area
F = r s, and put D = (s - r)^2 - 4 F = (s - 3 r)^2 - 8 r^2.

If D is not a perfect square, some prime has D as a quadratic nonresidue. With l a prime
of odd exponent in D, choose m by the Chinese remainder theorem so that the Jacobi symbol
of D at m is -1: m = 5 mod 8 and m = 1 mod the rest when l = 2, otherwise m = 1 mod 8
times the rest and m a nonresidue mod l. Quadratic reciprocity for m = 1 mod 4 evaluates
the symbol, and a prime divisor of m carries the -1. No primes in progressions are needed.

If D = y^2, then u = s - 3 r is odd because F is even, and the halves of u - y and u + y
are coprime with product 2 r^2. Hence r = a b and s = (a + b)(2 a + b) for coprime a, b
with b odd, so F = a b (a + b)(2 a + b) is the area of the primitive triangle with
generators a + b and a. The two hypotheses exclude this for even and for odd a.

Modulo 5 every value a b (a + b)(2 a + b) is 0, 1 or 4, while F_n is 3 or 2 modulo 5 when
n is 4 or 16 modulo 20, which for 12 | n means n is 1 or 4 modulo 5. So the hypotheses
only need the indices with n = 0, 2 or 3 modulo 5. Mohanty and Mohanty (1990) note that
Pythagorean numbers end in 0, 4 or 6.
-/

namespace OMA.R_mse_5153990_R1_H2_R1_H1_R1

/-- No Fibonacci number of the remaining indices is the area of a primitive right triangle
whose generators are a + b and an even a. -/
def H1 : Prop := ∀ index : ℕ, 120 < index → 12 ∣ index →
  (index % 5 = 0 ∨ index % 5 = 2 ∨ index % 5 = 3) → ∀ a b : ℕ,
  0 < a → 0 < b → Nat.Coprime a b → Odd b → Even a →
  a * b * (a + b) * (2 * a + b) ≠ Nat.fib index

/-- The same with odd a, so that the even generator is a + b. -/
def H2 : Prop := ∀ index : ℕ, 120 < index → 12 ∣ index →
  (index % 5 = 0 ∨ index % 5 = 2 ∨ index % 5 = 3) → ∀ a b : ℕ,
  0 < a → 0 < b → Nat.Coprime a b → Odd b → Odd a →
  a * b * (a + b) * (2 * a + b) ≠ Nat.fib index

theorem one_mod_four_mul {m E : ℕ} (hE : Odd E) (h4 : m ≡ 1 [MOD 4]) (hE1 : m ≡ 1 [MOD E]) :
    m % (4 * E) = 1 := by
  have co : Nat.Coprime 4 E := by
    simpa using (Nat.coprime_two_left.mpr hE).pow_left 2
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h4, hE1⟩
  have hpos : 1 < 4 * E := by have : 0 < E := Odd.pos hE; omega
  rw [h, Nat.mod_eq_of_lt hpos]

/-- A positive non-square has Jacobi symbol -1 at some modulus. -/
theorem jacobi_neg_of_nonsquare (D : ℕ) (hD : 0 < D) (hns : ¬ IsSquare D) :
    ∃ m : ℕ, jacobiSym (D : ℤ) m = -1 := by
  obtain ⟨l, hl, hodd⟩ : ∃ l : ℕ, l.Prime ∧ Odd (D.factorization l) := by
    obtain ⟨a, b, ha, hb, hba, hsf⟩ := Nat.sq_mul_squarefree_of_pos hD
    have ha1 : a ≠ 1 := by
      rintro rfl
      exact hns ⟨b, by rw [← hba, mul_one, sq]⟩
    obtain ⟨l, hl, hla⟩ := Nat.exists_prime_and_dvd ha1
    refine ⟨l, hl, ?_⟩
    have hle := (Nat.squarefree_iff_factorization_le_one ha.ne').mp hsf l
    have hpos := Nat.Prime.factorization_pos_of_dvd hl ha.ne' hla
    rw [← hba, Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne', Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨b.factorization l, by omega⟩
  have hDE : l ^ D.factorization l * (D / l ^ D.factorization l) = D :=
    Nat.ordProj_mul_ordCompl_eq_self D l
  have hlE : ¬ l ∣ D / l ^ D.factorization l := Nat.not_dvd_ordCompl hl hD.ne'
  set k := D.factorization l
  set E := D / l ^ k
  have hE0 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h, mul_zero] at hDE; omega
    · exact h
  have split (m : ℕ) : jacobiSym (D : ℤ) m = jacobiSym (l : ℤ) m ^ k * jacobiSym (E : ℤ) m := by
    have : (D : ℤ) = (l : ℤ) ^ k * (E : ℤ) := by rw [← hDE]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left]
  have unit (m : ℕ) (hm : Odd m) (h : m % (4 * E) = 1) : jacobiSym (E : ℤ) m = 1 := by
    rw [jacobiSym.mod_right' E hm, h, jacobiSym.one_right]
  rcases eq_or_ne l 2 with rfl | hl2
  · have hEodd : Odd E := Nat.odd_iff.mpr (by have := hlE; omega)
    have co : Nat.Coprime 8 E := by
      simpa using (Nat.coprime_two_left.mpr hEodd).pow_left 3
    obtain ⟨m, h8, hE1⟩ := Nat.chineseRemainder co 5 1
    have h8' : m % 8 = 5 := h8
    have h4 : m ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    refine ⟨m, ?_⟩
    rw [split, unit m hmodd (one_mod_four_mul hEodd h4 hE1), mul_one, Nat.cast_ofNat,
      jacobiSym.at_two hmodd, ZMod.χ₈_nat_mod_eight, h8']
    have : ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 := by decide
    rw [this, hodd.neg_one_pow]
  · have := Fact.mk hl
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod l)
      (by rw [ZMod.ringChar_zmod_n]; exact hl2)
    have hr : legendreSym l (x.val : ℕ) = -1 := by
      rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
      exact hx
    have col8 : Nat.Coprime l 8 := by
      have := (Nat.coprime_primes hl Nat.prime_two).mpr hl2
      simpa using this.pow_right 3
    have co : Nat.Coprime l (8 * E) :=
      Nat.Coprime.mul_right col8 ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlE)
    obtain ⟨m, hl', h8E⟩ := Nat.chineseRemainder co x.val 1
    have h8 : m ≡ 1 [MOD 8] := Nat.ModEq.of_mul_right E h8E
    have h4E : m ≡ 1 [MOD 4 * E] :=
      Nat.ModEq.of_dvd (Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) E) h8E
    have h8' : m % 8 = 1 := h8
    have hm4 : m % 4 = 1 := by omega
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hpos : 1 < 4 * E := by omega
    have hmE : m % (4 * E) = 1 := by rw [h4E, Nat.mod_eq_of_lt hpos]
    refine ⟨m, ?_⟩
    rw [split, unit m hmodd hmE, mul_one,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hm4 (hl.odd_of_ne_two hl2)]
    have hmod : ((m : ℕ) : ℤ) % (l : ℤ) = ((x.val : ℕ) : ℤ) % (l : ℤ) := by
      exact_mod_cast hl'
    rw [jacobiSym.mod_left' hmod, ← jacobiSym.legendreSym.to_jacobiSym, hr, hodd.neg_one_pow]

/-- A positive non-square is a quadratic nonresidue modulo some prime. -/
theorem prime_nonresidue_of_nonsquare (D : ℕ) (hD : 0 < D) (hns : ¬ IsSquare D) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : Fin p, x.val ^ 2 % p ≠ D % p := by
  obtain ⟨m, hm⟩ := jacobi_neg_of_nonsquare D hD hns
  obtain ⟨p, hp, -, hJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hm
  have := Fact.mk hp
  have hL : legendreSym p (D : ℕ) = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
  rw [legendreSym.eq_neg_one_iff'] at hL
  refine ⟨p, hp, fun x hx => hL ⟨(x.val : ZMod p), ?_⟩⟩
  have h := (ZMod.natCast_eq_natCast_iff' (x.val ^ 2) D p).mpr hx
  push_cast at h
  rw [← h]
  ring

/-- Coprime factors of a square are squares. -/
theorem squares_of_coprime {x y z : ℕ} (co : Nat.Coprime x y) (h : x * y = z ^ 2) :
    ∃ a b : ℕ, x = a ^ 2 ∧ y = b ^ 2 := by
  have u1 : IsUnit (gcd x y) := by rw [Nat.isUnit_iff]; exact co
  have u2 : IsUnit (gcd y x) := by rw [Nat.isUnit_iff]; exact co.symm
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow u1 h
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow u2 (by rw [mul_comm]; exact h)
  exact ⟨a, b, ha, hb⟩

/-- A square discriminant in the primitive branch gives Pythagorean generators. -/
theorem generators {r s y : ℕ} (hr : 0 < r) (order : 5 * r < s) (cop : Nat.Coprime r s)
    (two : 2 ∣ r * s) (hle : 4 * (r * s) ≤ (s - r) ^ 2)
    (hy : (s - r) ^ 2 - 4 * (r * s) = y * y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ Odd b ∧ r = a * b ∧
      s = (a + b) * (2 * a + b) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 * r := ⟨s - 3 * r, by omega⟩
  have hsr : u + 3 * r - r = u + 2 * r := by omega
  rw [hsr] at hle hy
  have expand := Nat.eq_add_of_sub_eq hle hy
  have key : y * y + 8 * r ^ 2 = u ^ 2 := by ring_nf at expand ⊢; linarith
  have notBoth : ¬ (2 ∣ r ∧ 2 ∣ u + 3 * r) := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide) h.1 h.2 cop
  have huodd : u % 2 = 1 := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp two with h | h <;> omega
  have hyodd : y % 2 = 1 := by
    rcases Nat.even_or_odd y with ⟨t, rfl⟩ | h
    · exfalso
      obtain ⟨v, hv⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
      rw [hv] at key
      ring_nf at key
      omega
    · exact Nat.odd_iff.mp h
  have hyu : y < u := by
    by_contra hc
    have hc' : u ≤ y := Nat.le_of_not_lt hc
    have := Nat.mul_le_mul hc' hc'
    nlinarith
  obtain ⟨α, hα⟩ : ∃ α, u = 2 * α + y := ⟨(u - y) / 2, by omega⟩
  have prod : α * (α + y) = 2 * r ^ 2 := by
    rw [hα] at key
    nlinarith
  have coαβ : Nat.Coprime α (α + y) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpu : p ∣ u := by
      rw [hα, show 2 * α + y = α + (α + y) by ring]
      exact Nat.dvd_add h1 h2
    have hp2r : p ∣ 2 * r ^ 2 := by rw [← prod]; exact Dvd.dvd.mul_right h1 _
    rcases (Nat.Prime.dvd_mul hp).mp hp2r with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst this
      omega
    · have hpr : p ∣ r := hp.dvd_of_dvd_pow h
      have hps : p ∣ u + 3 * r := Nat.dvd_add hpu (Dvd.dvd.mul_left hpr 3)
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd hpr hps))
  have hsum : u + 3 * r = α + (α + y) + 3 * r := by omega
  have even2 : 2 ∣ α * (α + y) := ⟨r ^ 2, prod⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp even2 with ⟨α', hα'⟩ | ⟨β', hβ'⟩
  ·
    have hprod : α' * (α + y) = r ^ 2 := by
      rw [hα'] at prod
      nlinarith
    have co' : Nat.Coprime α' (α + y) :=
      Nat.Coprime.coprime_dvd_left ⟨2, by rw [hα']; ring⟩ coαβ
    obtain ⟨a, b, ha, hb⟩ := squares_of_coprime co' hprod
    have hrab : r = a * b := by
      have : r ^ 2 = (a * b) ^ 2 := by rw [← hprod, ha, hb]; ring
      exact Nat.pow_left_injective (by norm_num) this
    have hcop : Nat.Coprime a b := by
      rw [ha, hb] at co'
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp co')
    have hβodd : ¬ 2 ∣ α + y := fun h =>
      Nat.not_coprime_of_dvd_of_dvd (by decide) ⟨α', hα'⟩ h coαβ
    have hbodd : Odd b := by
      rcases Nat.even_or_odd b with he | ho
      · exact absurd (hb ▸ (Nat.even_pow.mpr ⟨he, by norm_num⟩).two_dvd) hβodd
      · exact ho
    have hpos : 0 < a * b := hrab ▸ hr
    refine ⟨a, b, Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),
      Nat.pos_of_ne_zero (fun h => by simp [h] at hpos), hcop, hbodd, hrab, ?_⟩
    rw [hsum, hb, hα', ha, hrab]
    ring
  ·
    have hprod : α * β' = r ^ 2 := by
      rw [hβ'] at prod
      nlinarith
    have co' : Nat.Coprime α β' :=
      Nat.Coprime.coprime_dvd_right ⟨2, by rw [hβ']; ring⟩ coαβ
    obtain ⟨a, b, ha, hb⟩ := squares_of_coprime co' hprod
    have hrab : r = b * a := by
      have : r ^ 2 = (b * a) ^ 2 := by rw [← hprod, ha, hb]; ring
      exact Nat.pow_left_injective (by norm_num) this
    have hcop : Nat.Coprime b a := by
      rw [ha, hb] at co'
      exact ((Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp co')).symm
    have hαodd : ¬ 2 ∣ α := fun h =>
      Nat.not_coprime_of_dvd_of_dvd (by decide) h ⟨β', hβ'⟩ coαβ
    have haodd : Odd a := by
      rcases Nat.even_or_odd a with he | ho
      · exact absurd (ha ▸ (Nat.even_pow.mpr ⟨he, by norm_num⟩).two_dvd) hαodd
      · exact ho
    have hpos : 0 < b * a := hrab ▸ hr
    refine ⟨b, a, Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),
      Nat.pos_of_ne_zero (fun h => by simp [h] at hpos), hcop, haodd, hrab, ?_⟩
    rw [hsum, hβ', ha, hb, hrab]
    ring

theorem fib_add_twenty_mod_five (m : ℕ) : Nat.fib (m + 20) % 5 = Nat.fib m % 5 := by
  have h := Nat.fib_add m 19
  have h19 : Nat.fib 19 = 4181 := by rfl
  have h20 : Nat.fib 20 = 6765 := by rfl
  rw [h19, h20] at h
  rw [show m + 20 = m + 19 + 1 by ring, h]
  omega

theorem fib_mod_five (n : ℕ) : Nat.fib n % 5 = Nat.fib (n % 20) % 5 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 20 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 20 := ⟨n - 20, by omega⟩
      rw [fib_add_twenty_mod_five, ih m (by omega)]
      congr 2
      omega

theorem area_mod_five (a b : ℕ) :
    a * b * (a + b) * (2 * a + b) % 5 = 0 ∨ a * b * (a + b) * (2 * a + b) % 5 = 1 ∨
      a * b * (a + b) * (2 * a + b) % 5 = 4 := by
  have key : ∀ x y : Fin 5, x.val * y.val * (x.val + y.val) * (2 * x.val + y.val) % 5 = 0 ∨
      x.val * y.val * (x.val + y.val) * (2 * x.val + y.val) % 5 = 1 ∨
      x.val * y.val * (x.val + y.val) * (2 * x.val + y.val) % 5 = 4 := by decide
  have e : a * b * (a + b) * (2 * a + b) % 5 =
      (a % 5) * (b % 5) * (a % 5 + b % 5) * (2 * (a % 5) + b % 5) % 5 := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  rw [e]
  exact key ⟨a % 5, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 5, Nat.mod_lt _ (by norm_num)⟩

theorem not_area_of_mod_five {index : ℕ} (multiple : 12 ∣ index)
    (residue : index % 5 = 1 ∨ index % 5 = 4) (a b : ℕ) :
    a * b * (a + b) * (2 * a + b) ≠ Nat.fib index := by
  intro h
  have hf : Nat.fib index % 5 = 2 ∨ Nat.fib index % 5 = 3 := by
    rw [fib_mod_five]
    have : index % 20 = 4 ∨ index % 20 = 16 := by omega
    rcases this with h4 | h16
    · rw [h4]; right; rfl
    · rw [h16]; left; rfl
  rw [← h] at hf
  rcases area_mod_five a b with h0 | h1 | h4 <;> omega

theorem main : H1 → H2 → OMA.R_mse_5153990_R1_H2_R1.H1 := by
  intro evenCase oddCase index big multiple radius semi positive order product disc coprime
  by_cases square : IsSquare ((semi - radius) ^ 2 - 4 * Nat.fib index)
  · exfalso
    obtain ⟨y, hy⟩ := square
    have two : 2 ∣ Nat.fib index := by
      have h3 : Nat.gcd 3 index = 3 := Nat.gcd_eq_left (dvd_trans (by norm_num) multiple)
      have h := Nat.fib_gcd 3 index
      rw [h3] at h
      have hd : Nat.fib 3 ∣ Nat.fib index := h ▸ Nat.gcd_dvd_right (Nat.fib 3) (Nat.fib index)
      exact hd
    rw [← product] at hy disc two
    obtain ⟨a, b, ha, hb, hab, hbodd, hr, hs⟩ :=
      generators positive order coprime two disc hy
    have area : a * b * (a + b) * (2 * a + b) = Nat.fib index := by
      rw [← product, hr, hs]
      ring
    by_cases five : index % 5 = 1 ∨ index % 5 = 4
    · exact not_area_of_mod_five multiple five a b area
    have rest : index % 5 = 0 ∨ index % 5 = 2 ∨ index % 5 = 3 := by omega
    rcases Nat.even_or_odd a with he | ho
    · exact evenCase index big multiple rest a b ha hb hab hbodd he area
    · exact oddCase index big multiple rest a b ha hb hab hbodd ho area
  · have pos : 0 < (semi - radius) ^ 2 - 4 * Nat.fib index := by
      rcases Nat.eq_zero_or_pos ((semi - radius) ^ 2 - 4 * Nat.fib index) with h | h
      · exact absurd ⟨0, by rw [h]⟩ square
      · exact h
    exact prime_nonresidue_of_nonsquare _ pos square

end OMA.R_mse_5153990_R1_H2_R1_H1_R1
