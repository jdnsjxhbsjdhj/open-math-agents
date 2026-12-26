import OMAStatements.S_mo_506998

namespace OMA.S_mo_506998

open Polynomial

lemma two0 : (2 : MvPolynomial ℕ (ZMod 2)) = 0 := by
  have : ((2 : ℕ) : MvPolynomial ℕ (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  exact_mod_cast this

lemma total_mul (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : total (p * MvPolynomial.X i) =
    total p * C (MvPolynomial.X i) + total p * C (MvPolynomial.X i ^ 2) * X := by
  have : total (MvPolynomial.X i) = C (MvPolynomial.X i) + C (MvPolynomial.X i ^ 2) * X := by
    simp only [total, MvPolynomial.aeval_X]
  rw [map_mul, this]; ring

lemma Sq_add (k : ℕ) (p q : MvPolynomial ℕ (ZMod 2)) : Sq k (p + q) = Sq k p + Sq k q := by
  simp [Sq]

lemma Sq_zero_mul (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) :
    Sq 0 (p * MvPolynomial.X i) = Sq 0 p * MvPolynomial.X i := by
  rw [Sq, total_mul, coeff_add, coeff_mul_C, coeff_mul_X_zero, add_zero]; rfl

lemma Sq_succ_mul (k : ℕ) (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) :
    Sq (k + 1) (p * MvPolynomial.X i) =
      Sq (k + 1) p * MvPolynomial.X i + Sq k p * MvPolynomial.X i ^ 2 := by
  rw [Sq, total_mul, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C]; rfl

lemma Sq_C (k : ℕ) (a : ZMod 2) : Sq (k + 1) (MvPolynomial.C a) = 0 := by
  have : total (MvPolynomial.C a) = C (MvPolynomial.C a) := by
    simp only [total, MvPolynomial.aeval_C]; rfl
  rw [Sq, this, coeff_C_succ]

lemma Sq0 (p : MvPolynomial ℕ (ZMod 2)) : Sq 0 p = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : total (MvPolynomial.C a) = C (MvPolynomial.C a) := by
      simp only [total, MvPolynomial.aeval_C]; rfl
    rw [Sq, this, coeff_C_zero]
  | add p q hp hq => rw [Sq_add, hp, hq]
  | mul_X p i hp => rw [Sq_zero_mul, hp]

lemma m1 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 1 (p * MvPolynomial.X i) =
    Sq 1 p * MvPolynomial.X i + p * MvPolynomial.X i ^ 2 := by
  rw [Sq_succ_mul 0, Sq0]
lemma m2 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 2 (p * MvPolynomial.X i) =
    Sq 2 p * MvPolynomial.X i + Sq 1 p * MvPolynomial.X i ^ 2 := Sq_succ_mul 1 p i
lemma m3 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 3 (p * MvPolynomial.X i) =
    Sq 3 p * MvPolynomial.X i + Sq 2 p * MvPolynomial.X i ^ 2 := Sq_succ_mul 2 p i

lemma n1 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 1 (p * MvPolynomial.X i ^ 2) =
    Sq 1 p * MvPolynomial.X i ^ 2 := by
  rw [pow_two, ← mul_assoc, m1, m1]
  linear_combination (p * MvPolynomial.X i ^ 3) * two0
lemma n2 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 2 (p * MvPolynomial.X i ^ 2) =
    Sq 2 p * MvPolynomial.X i ^ 2 + p * MvPolynomial.X i ^ 4 := by
  rw [pow_two, ← mul_assoc, m2, m2, m1]
  linear_combination (Sq 1 p * MvPolynomial.X i ^ 3) * two0
lemma n3 (p : MvPolynomial ℕ (ZMod 2)) (i : ℕ) : Sq 3 (p * MvPolynomial.X i ^ 2) =
    Sq 3 p * MvPolynomial.X i ^ 2 + Sq 1 p * MvPolynomial.X i ^ 4 := by
  rw [pow_two, ← mul_assoc, m3, m3, m2]
  linear_combination (Sq 2 p * MvPolynomial.X i ^ 3) * two0

lemma adem (p : MvPolynomial ℕ (ZMod 2)) : Sq 1 (Sq 1 p) = 0 ∧ Sq 1 (Sq 2 p) = Sq 3 p ∧
    Sq 2 (Sq 2 p) = Sq 3 (Sq 1 p) := by
  have h0 : ∀ k, Sq k 0 = 0 := by intro k; simp [Sq]
  induction p using MvPolynomial.induction_on with
  | C a => simp [Sq_C 0, Sq_C 1, Sq_C 2, h0]
  | add p q hp hq =>
    simp only [Sq_add]
    exact ⟨by rw [hp.1, hq.1, add_zero], by rw [hp.2.1, hq.2.1], by rw [hp.2.2, hq.2.2]⟩
  | mul_X p i hp =>
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ?_, ?_⟩
    · rw [m1, Sq_add, m1, n1, h1]
      linear_combination (Sq 1 p * MvPolynomial.X i ^ 2) * two0
    · rw [m2, Sq_add, m1, n1, m3, h1, h2]; ring
    · rw [m2, Sq_add, m2, n2, m1, Sq_add, m3, n3, h2, h3]; ring

lemma sX (i : ℕ) : Sq 1 (MvPolynomial.X i) = MvPolynomial.X i ^ 2 ∧
    Sq 2 (MvPolynomial.X i) = 0 ∧ Sq 3 (MvPolynomial.X i) = 0 := by
  have h1 := m1 1 i
  have h2 := m2 1 i
  have h3 := m3 1 i
  have c : ∀ k, Sq (k + 1) 1 = 0 := fun k => by
    have := Sq_C k 1
    rwa [MvPolynomial.C_1] at this
  rw [one_mul] at h1 h2 h3
  rw [h1, h2, h3, c 0, c 1, c 2]
  simp

lemma y_eq : y = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [y, m1, (sX 0).1]

lemma sX2 : Sq 1 (MvPolynomial.X 0 ^ 2) = 0 ∧ Sq 2 (MvPolynomial.X 0 ^ 2) = MvPolynomial.X 0 ^ 4 ∧
    Sq 3 (MvPolynomial.X 0 ^ 2) = 0 := by
  rw [pow_two, m1, m2, m3, (sX 0).1, (sX 0).2.1, (sX 0).2.2]
  refine ⟨?_, by ring, by ring⟩
  linear_combination (MvPolynomial.X 0 ^ 3) * two0

end OMA.S_mo_506998

open OMA.S_mo_506998 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_506998.main := by
  have bd : ∀ (a : ℤ) (n : ℕ), (∃ f : ℤ[X], derivative f = C a * X ^ n) ↔ ((n + 1 : ℕ) : ℤ) ∣ a := by
    intro a n
    constructor
    · rintro ⟨f, hf⟩
      have := congrArg (fun p => coeff p n) hf
      simp only [coeff_derivative, coeff_C_mul, coeff_X_pow, if_true, mul_one] at this
      exact ⟨f.coeff (n + 1), by rw [← this]; push_cast; ring⟩
    · rintro ⟨b, rfl⟩
      refine ⟨C b * X ^ (n + 1), ?_⟩
      rw [derivative_C_mul, derivative_X_pow]
      simp only [Nat.add_sub_cancel, map_mul]
      push_cast
      simp only [map_add, map_natCast, map_one]
      ring
  refine ⟨⟨?_, bd, ?_⟩, ⟨fun p => ⟨Sq0 p, adem p⟩, ?_⟩, ⟨y_eq, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f
    constructor
    · intro h
      exact ⟨f.coeff 0, eq_C_of_derivative_eq_zero h⟩
    · rintro ⟨c, rfl⟩; exact derivative_C
  · intro n
    have e : (AddSubgroup.comap (monomial n : ℤ →ₗ[ℤ] ℤ[X]).toAddMonoidHom
        (derivative : ℤ[X] →ₗ[ℤ] ℤ[X]).toAddMonoidHom.range) =
        AddSubgroup.zmultiples ((n + 1 : ℕ) : ℤ) := by
      ext a
      rw [Int.mem_zmultiples_iff, ← bd a n, C_mul_X_pow_eq_monomial]
      rfl
    rw [e]
    exact ⟨Int.quotientZMultiplesNatEquivZMod (n + 1)⟩
  · intro p hp
    rw [(adem p).2.2, hp]; simp [Sq]
  · exact (adem _).1
  · rw [y_eq, Sq_add, m2, n2, sX2.1, sX2.2.1, (sX 0).2.1]; ring
  · rw [y_eq, Sq_add, m2, n2, sX2.1, sX2.2.1, (sX 0).2.1]
    intro h
    have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 0 4 + Finsupp.single 1 1)) h
    have e1 : (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 : MvPolynomial ℕ (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single 0 4 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have e2 : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 : MvPolynomial ℕ (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 4) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have ne : (Finsupp.single 0 1 + Finsupp.single 1 4 : ℕ →₀ ℕ) ≠
        Finsupp.single 0 4 + Finsupp.single 1 1 := by
      intro h
      have := DFunLike.congr_fun h 0
      simp at this
    simp only [zero_mul, add_zero, zero_add] at h2
    rw [e1, e2, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      if_pos rfl, if_neg ne] at h2
    simp at h2
  · rw [y_eq, Sq_add, m3, n3, sX2.2.2, sX2.2.1, (sX 0).2.2, (sX 0).1]
    linear_combination (-(MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3)) * two0
  · intro A4 A5 F3 F4 F5 B5 B6 B7 _ _ _ _ _ _ _ p4 p5 k4 k5 k6 theta psi s4 s5 h5 h6
    refine ⟨?_, ?_, ?_⟩
    · intro f
      constructor
      · ext b
        constructor
        · rintro ⟨g, hg, rfl⟩
          obtain ⟨a, rfl⟩ := (s4.2 f g).1 hg.symm
          exact ⟨a, by rw [h5]; abel⟩
        · rintro ⟨a, ha⟩
          exact ⟨a +ᵥ f, ((s4.2 _ _).2 ⟨a, rfl⟩).symm, by rw [h5, ha]; abel⟩
      · constructor
        · rintro ⟨g, hg⟩
          obtain ⟨a, ha⟩ := (s4.2 f _).1 hg.symm
          have := (s5.1 (p5 g)).1 ⟨g, rfl⟩
          rw [← ha, h5] at this
          exact ⟨-a, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right this⟩
        · rintro ⟨a, ha⟩
          obtain ⟨g, hg⟩ := (s5.1 (-a +ᵥ f)).2 (by rw [h5, map_neg, ha, neg_add_cancel])
          exact ⟨g, by rw [hg]; exact ((s4.2 _ _).2 ⟨-a, rfl⟩).symm⟩
    · intro g
      ext b
      constructor
      · rintro ⟨g', hg, rfl⟩
        obtain ⟨a, rfl⟩ := (s5.2 g g').1 hg.symm
        exact ⟨a, by rw [h6]; abel⟩
      · rintro ⟨a, ha⟩
        exact ⟨a +ᵥ g, ((s5.2 _ _).2 ⟨a, rfl⟩).symm, by rw [h6, ha]; abel⟩
    · intro g
      constructor
      · rintro ⟨g', hg, h0⟩
        obtain ⟨a, ha⟩ := (s4.2 _ _).1 hg.symm
        have z1 := (s5.1 (p5 g)).1 ⟨g, rfl⟩
        have z2 := (s5.1 (p5 g')).1 ⟨g', rfl⟩
        rw [← ha, h5, z1, add_zero] at z2
        exact ⟨a, z2, g', ha.symm, by rw [h0]; exact psi.range.zero_mem⟩
      · rintro ⟨a, _, g', hg, b, hb⟩
        refine ⟨-b +ᵥ g', ?_, by rw [h6, map_neg, hb, neg_add_cancel]⟩
        rw [← (s5.2 g' _).2 ⟨-b, rfl⟩, hg]
        exact ((s4.2 _ _).2 ⟨a, rfl⟩).symm
