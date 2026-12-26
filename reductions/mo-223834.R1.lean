import OMAStatements.S_mo_223834
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_223834 NumberField Polynomial

namespace OMA.R_mo_223834_R1

private lemma exists_good_a (p : ℕ) [hp : Fact p.Prime] (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ p - 3) :
    ∃ a ∈ Finset.Icc 1 (p - 2),
      (1 + (a : ZMod p) ^ (p - 2 * i) - ((a + 1 : ℕ) : ZMod p) ^ (p - 2 * i)) ≠ 0 := by
  by_contra h
  push Not at h
  set k := p - 2 * i
  have hk_ge : 3 ≤ k := by omega
  have hk_lt : k < p - 1 := by omega
  have hstep : ∀ a : ℕ, 1 ≤ a → a ≤ p - 2 →
      ((a + 1 : ℕ) : ZMod p) ^ k = (a : ZMod p) ^ k + 1 := by
    intro a ha1 ha2
    have h0 := h a (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
    rw [sub_eq_zero] at h0
    rw [← h0, add_comm]
  have hind : ∀ m : ℕ, m ≤ p - 1 → (m : ZMod p) ^ k = (m : ZMod p) := by
    intro m hm
    induction m with
    | zero =>
      simp [zero_pow (by omega : k ≠ 0)]
    | succ m ih =>
      rcases m with _ | m
      · simp
      · have hm1 : 1 ≤ m + 1 := by omega
        have hm2 : m + 1 ≤ p - 2 := by omega
        rw [hstep (m + 1) hm1 hm2, ih (by omega)]
        push_cast
        ring
  have hall : ∀ x : (ZMod p)ˣ, x ^ (k - 1) = 1 := by
    intro x
    apply Units.ext
    have hval : (x : ZMod p).val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hx : (x : ZMod p) ^ k = (x : ZMod p) := by
      simpa [ZMod.natCast_zmod_val] using hind (x : ZMod p).val hval
    have hxne : (x : ZMod p) ≠ 0 := Units.ne_zero x
    have hmul : (x : ZMod p) ^ (k - 1) * (x : ZMod p) = 1 * (x : ZMod p) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), one_mul]
      exact hx
    simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ hxne hmul
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = Fintype.card (ZMod p)ˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hdvd : p - 1 ∣ k - 1 := by
    rw [← hcard, ← hord]
    exact orderOf_dvd_of_pow_eq_one (hall g)
  have hle : p - 1 ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma exists_poly_repr (p : ℕ) [hp : Fact p.Prime]
    (ζ : RingOfIntegers (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (α : RingOfIntegers (CyclotomicField p ℚ)) :
    ∃ f : ℤ[X], f.natDegree < p - 1 ∧ aeval ζ f = α := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζK : IsPrimitiveRoot (ζ : CyclotomicField p ℚ) (p ^ 1) := by
    rw [pow_one]
    exact hζ.map_of_injective RingOfIntegers.coe_injective
  have : IsCyclotomicExtension {p ^ 1} ℚ (CyclotomicField p ℚ) := by
    rw [pow_one]
    exact CyclotomicField.isCyclotomicExtension p ℚ
  let pb := hζK.integralPowerBasisOfPrimePow
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim, pow_one, Nat.totient_prime hp.out]
  have hgen : pb.gen = ζ := by
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
    exact Subtype.ext rfl
  let f : ℤ[X] := ∑ j : Fin pb.dim, Polynomial.C (pb.basis.repr α j) * X ^ (j : ℕ)
  refine ⟨f, ?_, ?_⟩
  · have hdim_pos : 0 < pb.dim := by rw [hdim]; exact Nat.sub_pos_of_lt hp.out.one_lt
    rw [← hdim]
    have hle : f.natDegree ≤ pb.dim - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.isLt)
    omega
  · calc
      aeval ζ f = ∑ j : Fin pb.dim, (pb.basis.repr α j) • pb.basis j := by
        simp only [f, map_sum, map_mul, map_pow, aeval_X, aeval_C, pb.coe_basis, hgen]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zsmul_eq_mul, eq_intCast]
      _ = α := pb.basis.sum_repr α

private lemma not_one_sub_zeta_dvd_singularInt (p : ℕ) [hp : Fact p.Prime] (hp_odd : Odd p)
    (ζ : RingOfIntegers (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (i q : ℕ) (hq : q.Prime) (hdvd : p ∣ q - 1) (e : ℕ → ℕ → ℕ) :
    ¬ (1 - ζ) ∣
      ∏ b ∈ Finset.Icc 1 (p - 1),
        (∑ x ∈ Finset.Icc 2 (q - 1), ζ ^ (e b x)) ^ (p - b ^ (2 * i - 1) % p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set I : Ideal (RingOfIntegers (CyclotomicField p ℚ)) := Ideal.span {1 - ζ}
  set mk := Ideal.Quotient.mk I
  have hmk_sub : mk (1 - ζ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hmk_zeta : mk ζ = 1 := by
    have h0 : (1 : RingOfIntegers (CyclotomicField p ℚ) ⧸ I) - mk ζ = 0 := by
      simpa only [map_sub, map_one] using hmk_sub
    exact (sub_eq_zero.mp h0).symm
  have hmk_p : mk (p : RingOfIntegers (CyclotomicField p ℚ)) = 0 := by
    have hgeom : ∑ k ∈ Finset.range p, ζ ^ k = 0 := hζ.geom_sum_eq_zero hp.out.one_lt
    have h1 := congrArg mk hgeom
    simp only [map_sum, map_pow, hmk_zeta, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at h1
    simpa only [map_natCast] using h1
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hq3 : 3 ≤ q := by
    have hq1 : 1 < q := hq.one_lt
    have hle : p ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmk_jacobi : ∀ b, mk (∑ x ∈ Finset.Icc 2 (q - 1), ζ ^ (e b x)) = -1 := by
    intro b
    simp only [map_sum, map_pow, hmk_zeta, one_pow, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one]
    have hcard : q - 1 + 1 - 2 = q - 2 := by omega
    rw [hcard]
    obtain ⟨m, hm⟩ := hdvd
    have hq2 : ((q - 2 : ℕ) : RingOfIntegers (CyclotomicField p ℚ) ⧸ I) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show q - 2 + 1 = q - 1 by omega, hm, Nat.cast_mul]
      have hp0 : ((p : ℕ) : RingOfIntegers (CyclotomicField p ℚ) ⧸ I) = 0 := by
        simpa only [map_natCast] using hmk_p
      rw [hp0, zero_mul]
    exact eq_neg_of_add_eq_zero_left hq2
  have hmk_sing : IsUnit (mk (∏ b ∈ Finset.Icc 1 (p - 1),
      (∑ x ∈ Finset.Icc 2 (q - 1), ζ ^ (e b x)) ^ (p - b ^ (2 * i - 1) % p))) := by
    rw [map_prod]
    apply Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
    intro b _
    rw [map_pow, hmk_jacobi]
    exact isUnit_one.neg.pow _
  have hζK : IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p :=
    hζ.map_of_injective RingOfIntegers.coe_injective
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hprime : Prime (ζ - 1) := by
    simpa only [IsPrimitiveRoot.toInteger_coe] using hζK.zeta_sub_one_prime'
  have hnotunit : ¬ IsUnit (1 - ζ) := by
    intro hu
    apply hprime.not_isUnit
    have : ζ - 1 = -(1 - ζ) := by ring
    rw [this]
    exact hu.neg
  intro hd
  have hmem := Ideal.mem_span_singleton.mpr hd
  have hzero : mk _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [hzero] at hmk_sing
  obtain ⟨u, hu⟩ := hmk_sing
  have h10 : (1 : RingOfIntegers (CyclotomicField p ℚ) ⧸ I) = 0 := by
    have := u.val_inv
    rw [hu, zero_mul] at this
    exact this.symm
  have h1mem : (1 : RingOfIntegers (CyclotomicField p ℚ)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h10
  exact hnotunit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1mem))

/-- Voronoi congruence: when p divides the numerator of B_{2i}, the projected
Stickelberger exponents are all divisible by p. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
  (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num →
  ∀ a ∈ Finset.Icc 1 (p - 2), ∀ t ∈ Finset.Icc 1 (p - 1),
    p ∣ ∑ b ∈ Finset.Icc 1 (p - 1),
      (p - b ^ (2 * i - 1) % p) *
        (((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p)

/-- Stickelberger ideal factorization of Jacobi sums J(chi^b, chi^(a*b)). -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ q : ℕ, q.Prime → p ∣ q - 1 →
  ∀ z : ZMod q, IsPrimitiveRoot z p →
  ∀ a ∈ Finset.Icc 1 (p - 2),
    let charExp : ZMod q → ℕ := fun x =>
      if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0
    ∃ Q : ℕ → Ideal (RingOfIntegers (CyclotomicField p ℚ)),
      ∀ b ∈ Finset.Icc 1 (p - 1),
        Ideal.span {∑ x ∈ Finset.Icc 2 (q - 1),
          ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))} =
          ∏ t ∈ Finset.Icc 1 (p - 1),
            Q t ^ (((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p)

/-- Iwasawa-Miki explicit reciprocity law: for nonzero weight 1 + a^(p-2i) - (1+a)^(p-2i) mod p,
a non-p-th-power cyclotomic unit mod q forces nonzero (p-2i)-th Kummer log derivative mod p. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
  ∀ q : ℕ, q.Prime → p ∣ q - 1 →
  ∀ z : ZMod q, IsPrimitiveRoot z p →
  ∀ a ∈ Finset.Icc 1 (p - 2),
    (1 + (a : ZMod p) ^ (p - 2 * i) - ((a + 1 : ℕ) : ZMod p) ^ (p - 2 * i)) ≠ 0 →
    ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
      let d := (c * ((p + 1) / 2)) % p
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) ^ ((q - 1) / p) ≠ 1 →
    let charExp : ZMod q → ℕ := fun x =>
      if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0
    let α : RingOfIntegers (CyclotomicField p ℚ) :=
      ∏ b ∈ Finset.Icc 1 (p - 1),
        (∑ x ∈ Finset.Icc 2 (q - 1),
          ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))) ^
          (p - b ^ (2 * i - 1) % p)
    ∀ f : ℤ[X], f.natDegree < p - 1 → aeval ζ f = α →
      ¬ (p : ℤ) ∣ (kummerLog f (p - 2 * i)).num

/-- Auxiliary prime criterion (Vandiver cyclotomic-unit witness): every irregular pair
admits a split prime q = 1 (mod p) where the cyclotomic unit is not a p-th power mod q. -/
def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
  (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num →
  ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z p ∧
    ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
      let d := (c * ((p + 1) / 2)) % p
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) ^ ((q - 1) / p) ≠ 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_223834.main := by
  intro h1 h2 h3 h4 p hp hp_odd ζ hζ i hi1 hi2 hbern
  obtain ⟨q, hq, hdvd, z, hz, hunit⟩ := h4 p hp_odd i hi1 hi2 hbern
  obtain ⟨a, ha, hfa⟩ := exists_good_a p i hi1 hi2
  let charExp : ZMod q → ℕ := fun x =>
    if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0
  let α : RingOfIntegers (CyclotomicField p ℚ) :=
    ∏ b ∈ Finset.Icc 1 (p - 1),
      (∑ x ∈ Finset.Icc 2 (q - 1),
        ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))) ^
        (p - b ^ (2 * i - 1) % p)
  obtain ⟨f, hdeg, hf⟩ := exists_poly_repr p ζ hζ α
  refine ⟨f, hdeg, ?_, ?_, ?_⟩
  · rw [hf]
    exact not_one_sub_zeta_dvd_singularInt p hp_odd ζ hζ i q hq hdvd
      (fun b x => b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))
  · rw [hf]
    obtain ⟨Q, hQ⟩ := h2 p hp_odd ζ hζ q hq hdvd z hz a ha
    let sExp : ℕ → ℕ → ℕ := fun b t =>
      ((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p
    let E : ℕ → ℕ := fun t =>
      ∑ b ∈ Finset.Icc 1 (p - 1), (p - b ^ (2 * i - 1) % p) * sExp b t
    refine ⟨∏ t ∈ Finset.Icc 1 (p - 1), Q t ^ (E t / p), ?_⟩
    change Ideal.span {∏ b ∈ Finset.Icc 1 (p - 1),
      (∑ x ∈ Finset.Icc 2 (q - 1),
        ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))) ^
        (p - b ^ (2 * i - 1) % p)} = _
    rw [← Ideal.prod_span_singleton]
    have hprod :
        ∏ b ∈ Finset.Icc 1 (p - 1),
            Ideal.span {(∑ x ∈ Finset.Icc 2 (q - 1),
              ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))) ^
              (p - b ^ (2 * i - 1) % p)} =
          ∏ b ∈ Finset.Icc 1 (p - 1),
            ∏ t ∈ Finset.Icc 1 (p - 1),
              Q t ^ ((p - b ^ (2 * i - 1) % p) * sExp b t) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [← Ideal.span_singleton_pow, hQ b hb, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hprod, Finset.prod_comm, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 1
    exact (Nat.div_mul_cancel (h1 p hp_odd i hi1 hi2 hbern a ha t ht)).symm
  · exact h3 p hp_odd ζ hζ i hi1 hi2 q hq hdvd z hz a ha hfa hunit f hdeg hf

end OMA.R_mo_223834_R1
