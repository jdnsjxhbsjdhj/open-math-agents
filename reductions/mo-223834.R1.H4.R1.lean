import OMAReductions.R_mo_223834_R1
import Mathlib

-- Credit: @bigdegenenergy
open NumberField

namespace OMA.R_mo_223834_R1_H4_R1

private lemma exists_zeta_int (p : ℕ) [hp : Fact p.Prime] :
    ∃ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let ζK := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζK : IsPrimitiveRoot ζK p := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hcoe : algebraMap (RingOfIntegers (CyclotomicField p ℚ)) (CyclotomicField p ℚ) hζK.toInteger = ζK := rfl
  refine ⟨hζK.toInteger, (IsPrimitiveRoot.iff_def _ p).mpr ⟨?_, ?_⟩⟩
  · apply RingOfIntegers.coe_injective
    simpa only [map_pow, map_one, hcoe] using hζK.pow_eq_one
  · intro l hl
    apply hζK.dvd_of_pow_eq_one l
    have h1 := congrArg (algebraMap (RingOfIntegers (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) hl
    simpa only [map_pow, map_one, hcoe] using h1

private lemma prime_dvd_sum_pow (p : ℕ) [hp : Fact p.Prime] (hp_odd : Odd p)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ p - 3) :
    p ∣ ∑ c ∈ Finset.Icc 1 ((p - 1) / 2), c ^ (p - 1 - 2 * i) := by
  rw [← ZMod.natCast_eq_zero_iff]
  set k := p - 1 - 2 * i
  have hk_ge : 2 ≤ k := by omega
  have hk_lt : k < p - 1 := by omega
  have hk_even : Even k := by
    obtain ⟨m, hm⟩ := hp_odd
    exact ⟨m - i, by omega⟩
  have hp5 : 5 ≤ p := by omega
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := by
    obtain ⟨t, ht⟩ := hp_odd
    omega
  set S : ZMod p := ∑ c ∈ Finset.Icc 1 m, (c : ZMod p) ^ k
  have hS_cast : ((∑ c ∈ Finset.Icc 1 m, c ^ k : ℕ) : ZMod p) = S := by
    simp [S]
  rw [hS_cast]
  have hupper : ∑ x ∈ Finset.Icc (m + 1) (p - 1), (x : ZMod p) ^ k = S := by
    refine Finset.sum_bij (fun x _ => p - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro c hc
      rw [Finset.mem_Icc] at hc
      refine ⟨p - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      rw [Finset.mem_Icc] at hx
      have hcast : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by
        rw [Nat.cast_sub (by omega : x ≤ p), ZMod.natCast_self, zero_sub]
      rw [hcast, hk_even.neg_pow]
  have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have h2S : 2 * S = ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ k := by
    rw [hsplit, Finset.sum_union hdisj, hupper, two_mul]
  have hall : ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
    have hbij : ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ k =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ k := by
      refine Finset.sum_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Icc] at hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff x p).mp h0)
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_Icc] at hx₁ hx₂
        have h1 : (x₁ : ZMod p).val = x₁ := ZMod.val_natCast_of_lt (by omega)
        have h2 : (x₂ : ZMod p).val = x₂ := ZMod.val_natCast_of_lt (by omega)
        rw [← h1, ← h2, h]
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hval_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv => hx0 (by
          rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero])
        have hval_lt : x.val < p := ZMod.val_lt x
        exact ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val x⟩
      · intro _ _
        rfl
    rw [hbij, ← Finset.add_sum_erase Finset.univ (fun x : ZMod p => x ^ k) (Finset.mem_univ 0),
      zero_pow (by omega : k ≠ 0), zero_add]
  have hsum_zero : ∑ x : ZMod p, x ^ k = 0 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [← Nat.totient_prime hp.out, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
      intro h1
      have h1' : g ^ k = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
      have hdvd : p - 1 ∣ k := by
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one h1'
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt hdvd
    have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext x
        rw [← mul_pow]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ (fun _ => rfl)
    have hsub : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)
  have h2S0 : (2 : ZMod p) * S = 0 := by
    rw [h2S, hall, hsum_zero]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    omega
  exact (mul_eq_zero.mp h2S0).resolve_left h2ne

private lemma isPrimitiveRoot_map_zeta (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime)
    (hdvd : p ∣ q - 1) (ζ : RingOfIntegers (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (φ : RingOfIntegers (CyclotomicField p ℚ) →+* ZMod q) :
    IsPrimitiveRoot (φ ζ) p := by
  have : Fact q.Prime := ⟨hq⟩
  have hpow : (φ ζ) ^ p = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hne1 : φ ζ ≠ 1 := by
    intro h1
    have hgeom : ∑ k ∈ Finset.range p, ζ ^ k = 0 := hζ.geom_sum_eq_zero hp.out.one_lt
    have hmap := congrArg φ hgeom
    simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at hmap
    have hqdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hmap
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqdvd
    have hq1 : 1 < q := hq.one_lt
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) hdvd
    omega
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hne1)

private lemma pow_eq_pow_of_modEq {R : Type*} [CommMonoid R] {z : R} {p a b : ℕ}
    (hz : z ^ p = 1) (h : a ≡ b [MOD p]) : z ^ a = z ^ b := by
  have hmod : ∀ n : ℕ, z ^ n = z ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [hmod a, hmod b, h]

private lemma factor_term_in_field {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime]
    (hp_odd : Odd p) {z : F} (hz : IsPrimitiveRoot z p) {c : ℕ} (hc1 : 1 ≤ c)
    (hc2 : c ≤ (p - 1) / 2) :
    z ^ ((c * ((p + 1) / 2)) % p) - (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ =
      (z ^ ((p + 1) / 2) - (z ^ ((p + 1) / 2))⁻¹) *
        (z ^ (((p + 1) / 2 + p - (c * ((p + 1) / 2)) % p) % p) * ∑ j ∈ Finset.range c, z ^ j) := by
  set d := (c * ((p + 1) / 2)) % p
  set d1 := (p + 1) / 2
  have h2d1 : 2 * d1 = p + 1 := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hz_ne : z ≠ 0 := hz.ne_zero hp.out.ne_zero
  have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne
  have hzd1_ne : z ^ d1 ≠ 0 := pow_ne_zero d1 hz_ne
  have hpow2d1 : z ^ (2 * d1) = z := by
    rw [h2d1, pow_succ, hz.pow_eq_one, one_mul]
  have h2d_mod : 2 * d ≡ c [MOD p] := by
    have h1 : 2 * d ≡ 2 * (c * d1) [MOD p] :=
      Nat.ModEq.mul_left 2 (Nat.mod_modEq (c * d1) p)
    have h2 : 2 * (c * d1) = c * p + c := by
      have : 2 * (c * d1) = c * (2 * d1) := by ring
      rw [this, h2d1]
      ring
    rw [h2] at h1
    have h3 : c * p + c ≡ c [MOD p] := by
      rw [Nat.ModEq, Nat.mul_add_mod_self_right]
    exact h1.trans h3
  have hpow2d : z ^ (2 * d) = z ^ c := pow_eq_pow_of_modEq hz.pow_eq_one h2d_mod
  have hd_lt : d < p := Nat.mod_lt _ hp.out.pos
  have hsum_mod : d + (d1 + p - d) % p ≡ d1 [MOD p] := by
    have h1 : d + (d1 + p - d) % p ≡ d + (d1 + p - d) [MOD p] :=
      Nat.ModEq.add_left d (Nat.mod_modEq _ p)
    have h2 : d + (d1 + p - d) = d1 + p := by omega
    rw [h2] at h1
    exact h1.trans (by rw [Nat.ModEq, Nat.add_mod_right])
  have hpow_shift : z ^ d * z ^ ((d1 + p - d) % p) = z ^ d1 := by
    rw [← pow_add]
    exact pow_eq_pow_of_modEq hz.pow_eq_one hsum_mod
  have hshift : (z ^ d1)⁻¹ * z ^ ((d1 + p - d) % p) = (z ^ d)⁻¹ := by
    apply mul_left_cancel₀ hzd1_ne
    rw [← mul_assoc, mul_inv_cancel₀ hzd1_ne, one_mul]
    apply mul_left_cancel₀ hzd_ne
    rw [mul_comm (z ^ d) (z ^ ((d1 + p - d) % p)), mul_comm (z ^ d) (z ^ d1 * (z ^ d)⁻¹)]
    calc z ^ ((d1 + p - d) % p) * z ^ d
        = z ^ d * z ^ ((d1 + p - d) % p) := mul_comm _ _
      _ = z ^ d1 := hpow_shift
      _ = z ^ d1 * 1 := (mul_one _).symm
      _ = z ^ d1 * ((z ^ d)⁻¹ * z ^ d) := by rw [inv_mul_cancel₀ hzd_ne]
      _ = z ^ d1 * (z ^ d)⁻¹ * z ^ d := (mul_assoc _ _ _).symm
  have hgeom : (z - 1) * ∑ j ∈ Finset.range c, z ^ j = z ^ c - 1 := by
    rw [mul_comm]
    exact geom_sum_mul z c
  have hzd1_sub : z ^ d1 - (z ^ d1)⁻¹ = (z ^ d1)⁻¹ * (z - 1) := by
    have h1 : (z ^ d1)⁻¹ * z = z ^ d1 := by
      calc (z ^ d1)⁻¹ * z
          = (z ^ d1)⁻¹ * z ^ (2 * d1) := by rw [hpow2d1]
        _ = (z ^ d1)⁻¹ * (z ^ d1 * z ^ d1) := by rw [two_mul, pow_add]
        _ = ((z ^ d1)⁻¹ * z ^ d1) * z ^ d1 := (mul_assoc _ _ _).symm
        _ = z ^ d1 := by rw [inv_mul_cancel₀ hzd1_ne, one_mul]
    rw [mul_sub, mul_one, h1]
  have hzd_sub : (z ^ d)⁻¹ * (z ^ c - 1) = z ^ d - (z ^ d)⁻¹ := by
    rw [mul_sub, mul_one, ← hpow2d, two_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ hzd_ne,
      one_mul]
  calc z ^ d - (z ^ d)⁻¹
      = (z ^ d)⁻¹ * (z ^ c - 1) := hzd_sub.symm
    _ = (z ^ d)⁻¹ * ((z - 1) * ∑ j ∈ Finset.range c, z ^ j) := by rw [hgeom]
    _ = ((z ^ d1)⁻¹ * z ^ ((d1 + p - d) % p)) * ((z - 1) * ∑ j ∈ Finset.range c, z ^ j) := by
          rw [hshift]
    _ = ((z ^ d1)⁻¹ * (z - 1)) * (z ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, z ^ j) := by
          ring
    _ = (z ^ d1 - (z ^ d1)⁻¹) * (z ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, z ^ j) := by
          rw [hzd1_sub]

private lemma term_ne_zero_of_isPrimitiveRoot {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime]
    (hp_odd : Odd p) {z : F} (hz : IsPrimitiveRoot z p) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < p) :
    z ^ ((c * ((p + 1) / 2)) % p) - (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ ≠ 0 := by
  set d := (c * ((p + 1) / 2)) % p
  have h2d1 : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have h2d_mod : 2 * d ≡ c [MOD p] := by
    have h1 : 2 * d ≡ 2 * (c * ((p + 1) / 2)) [MOD p] :=
      Nat.ModEq.mul_left 2 (Nat.mod_modEq _ p)
    have h2 : 2 * (c * ((p + 1) / 2)) = c * p + c := by
      have : 2 * (c * ((p + 1) / 2)) = c * (2 * ((p + 1) / 2)) := by ring
      rw [this, h2d1]
      ring
    rw [h2] at h1
    exact h1.trans (by rw [Nat.ModEq, Nat.mul_add_mod_self_right])
  have hpow2d : z ^ (2 * d) = z ^ c := pow_eq_pow_of_modEq hz.pow_eq_one h2d_mod
  intro h0
  have heq : z ^ d = (z ^ d)⁻¹ := sub_eq_zero.mp h0
  have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d (hz.ne_zero hp.out.ne_zero)
  have hsq : z ^ (2 * d) = 1 := by
    rw [two_mul, pow_add]
    conv_rhs => rw [← mul_inv_cancel₀ hzd_ne]
    rw [← heq]
  rw [hpow2d] at hsq
  exact hz.pow_ne_one_of_pos_of_lt (by omega) hc2 hsq

private lemma euler_nonresidue {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ q - 1)
    {u : ZMod q} (hu : u ≠ 0) (hnonres : ¬ ∃ y : ZMod q, y ^ p = u) :
    u ^ ((q - 1) / p) ≠ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  intro hpow
  let u' : (ZMod q)ˣ := Units.mk0 u hu
  have hu'_pow : u' ^ ((q - 1) / p) = 1 := by
    apply Units.ext
    simpa [u', Units.val_pow_eq_pow_val] using hpow
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [← Nat.totient_prime hq, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hk_nat : ∃ n : ℕ, g ^ n = u' := by
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    exact hfin.mem_powers_iff_mem_zpowers.mpr (hg u')
  obtain ⟨n, hn⟩ := hk_nat
  have hgn : g ^ (n * ((q - 1) / p)) = 1 := by
    rw [pow_mul, hn, hu'_pow]
  have hdvd_ord : orderOf g ∣ n * ((q - 1) / p) := orderOf_dvd_of_pow_eq_one hgn
  have hdvd_prod : p * ((q - 1) / p) ∣ n * ((q - 1) / p) := by
    calc p * ((q - 1) / p) = q - 1 := Nat.mul_div_cancel' hdvd
      _ = orderOf g := hord.symm
      _ ∣ n * ((q - 1) / p) := hdvd_ord
  have hdiv_pos : 0 < (q - 1) / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd) hp.pos
  have hpn : p ∣ n := (mul_dvd_mul_iff_right hdiv_pos.ne').mp hdvd_prod
  obtain ⟨m, hm⟩ := hpn
  apply hnonres
  refine ⟨((g ^ m : (ZMod q)ˣ) : ZMod q), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hm, hn]
  rfl

private lemma cycUnit_real_descent (p : ℕ) [hp : Fact p.Prime] (hp_odd : Odd p)
    (ζ : RingOfIntegers (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (i : ℕ)
    (x : CyclotomicField p ℚ)
    (hx : x ^ p = ((∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
      let d := (c * ((p + 1) / 2)) % p
      let d1 := (p + 1) / 2
      (ζ ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, ζ ^ j) ^ (c ^ (p - 1 - 2 * i)) :
      RingOfIntegers (CyclotomicField p ℚ)) : CyclotomicField p ℚ)) :
    ∃ v : RingOfIntegers (NumberField.maximalRealSubfield (CyclotomicField p ℚ)),
      ((v : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : CyclotomicField p ℚ) ^ p =
        ((∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
          let d := (c * ((p + 1) / 2)) % p
          let d1 := (p + 1) / 2
          (ζ ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, ζ ^ j) ^ (c ^ (p - 1 - 2 * i)) :
          RingOfIntegers (CyclotomicField p ℚ)) : CyclotomicField p ℚ) := by
  let K := CyclotomicField p ℚ
  let u : RingOfIntegers K := ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
    let d := (c * ((p + 1) / 2)) % p
    let d1 := (p + 1) / 2
    (ζ ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, ζ ^ j) ^ (c ^ (p - 1 - 2 * i))
  have hx' : x ^ p = (u : K) := hx
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hζK : IsPrimitiveRoot (ζ : K) p := hζ.map_of_injective RingOfIntegers.coe_injective
  have hζK_inv : IsPrimitiveRoot ((ζ : K)⁻¹) p := hζK.inv
  let pb := hζK.powerBasis ℚ
  let pb_inv := hζK_inv.powerBasis ℚ
  have hmin : minpoly ℚ pb.gen = minpoly ℚ pb_inv.gen := by
    have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp.out.pos
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← hζK.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hζK_inv.minpoly_eq_cyclotomic_of_irreducible hirr]
  let τ : K ≃ₐ[ℚ] K := pb.equivOfMinpoly pb_inv hmin
  have hτ_ζ : τ (ζ : K) = (ζ : K)⁻¹ := by
    simpa [τ, pb, pb_inv, IsPrimitiveRoot.powerBasis_gen] using pb.equivOfMinpoly_gen pb_inv hmin
  have hstar_eq : ∀ (φ : K →+* ℂ) (y : K), star (φ y) = φ (τ y) := by
    intro φ
    let f1 : K →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
    let f2 : K →ₐ[ℚ] ℂ := (φ.comp (τ : K →+* K)).toRatAlgHom
    have h12 : f1 = f2 := by
      apply pb.algHom_ext
      change (starRingEnd ℂ) (φ (ζ : K)) = φ (τ (ζ : K))
      rw [hτ_ζ, map_inv₀]
      have hroot : (φ (ζ : K)) ^ p = 1 := by
        rw [← map_pow, hζK.pow_eq_one, map_one]
      have hnorm : ‖φ (ζ : K)‖ = 1 := by
        have hnp : ‖φ (ζ : K)‖ ^ p = 1 := by
          rw [← norm_pow, hroot, norm_one]
        have hnn : 0 ≤ ‖φ (ζ : K)‖ := norm_nonneg _
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_one₀ hnn hlt hp.out.ne_zero) hnp
        · exact ne_of_gt (one_lt_pow₀ hgt hp.out.ne_zero) hnp
      have hne0 : φ (ζ : K) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      apply mul_left_cancel₀ hne0
      rw [mul_inv_cancel₀ hne0]
      have hmc := Complex.mul_conj (φ (ζ : K))
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one] at hmc
      exact hmc
    intro y
    have hy := AlgHom.congr_fun h12 y
    simpa [f1, f2] using hy
  have hcoe : (u : K) =
      ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
        let d := (c * ((p + 1) / 2)) % p
        let d1 := (p + 1) / 2
        ((ζ : K) ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, (ζ : K) ^ j) ^
          (c ^ (p - 1 - 2 * i)) := by
    simp [u]
    rfl
  have hτ_cyc : τ (u : K) = (u : K) := by
    rw [hcoe, map_prod]
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [Finset.mem_Icc] at hc
    rw [map_pow]
    congr 1
    set d := (c * ((p + 1) / 2)) % p
    set d1 := (p + 1) / 2
    set ξ : K := (ζ : K) ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, (ζ : K) ^ j
    have hfac := factor_term_in_field hp_odd hζK hc.1 hc.2
    have hτ_diff : ∀ k : ℕ, τ ((ζ : K) ^ k - ((ζ : K) ^ k)⁻¹) = -((ζ : K) ^ k - ((ζ : K) ^ k)⁻¹) := by
      intro k
      rw [map_sub, map_inv₀, map_pow, hτ_ζ, inv_pow, inv_inv]
      ring
    have h1 : -((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * τ ξ =
        -((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * ξ := by
      calc -((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * τ ξ
          = τ ((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * τ ξ := by rw [hτ_diff]
        _ = τ (((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * ξ) := (map_mul τ _ _).symm
        _ = τ ((ζ : K) ^ d - ((ζ : K) ^ d)⁻¹) := by rw [← hfac]
        _ = -((ζ : K) ^ d - ((ζ : K) ^ d)⁻¹) := hτ_diff d
        _ = -(((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * ξ) := by rw [hfac]
        _ = -((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) * ξ := by ring
    have hd1_ne : -((ζ : K) ^ d1 - ((ζ : K) ^ d1)⁻¹) ≠ 0 := by
      rw [neg_ne_zero]
      have h1_lt : 1 < p := hp.out.one_lt
      have hd1_eq : (1 * ((p + 1) / 2)) % p = d1 := by
        rw [one_mul, Nat.mod_eq_of_lt (by obtain ⟨m, hm⟩ := hp_odd; omega)]
      simpa only [hd1_eq] using term_ne_zero_of_isPrimitiveRoot hp_odd hζK (le_refl 1) h1_lt
    exact mul_left_cancel₀ hd1_ne h1
  have hcyc_ne : (u : K) ≠ 0 := by
    rw [hcoe]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ ?_
    rw [Finset.mem_Icc] at hc
    intro h0
    have hfac := factor_term_in_field hp_odd hζK hc.1 hc.2
    rw [h0, mul_zero] at hfac
    exact term_ne_zero_of_isPrimitiveRoot hp_odd hζK hc.1 (by omega) hfac
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.out.ne_zero] at hx'
    exact hcyc_ne hx'.symm
  have hratio_pow : (τ x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hx', hτ_cyc, div_self hcyc_ne]
  obtain ⟨a, _, ha⟩ := hζK.eq_pow_of_pow_eq_one hratio_pow
  set b := a * ((p + 1) / 2)
  set vK : K := (ζ : K) ^ b * x
  have h2b : 2 * b = a * p + a := by
    obtain ⟨m, hm⟩ := hp_odd
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 2 * b = a * (2 * ((p + 1) / 2)) := by ring
      _ = a * (p + 1) := by rw [this]
      _ = a * p + a := by ring
  have hpow2b : (ζ : K) ^ (2 * b) = (ζ : K) ^ a := by
    rw [h2b, pow_add, mul_comm a p, pow_mul, hζK.pow_eq_one, one_pow, one_mul]
  have hτ_vK : τ vK = vK := by
    have hτx : τ x = (ζ : K) ^ a * x := by
      rw [ha, div_mul_cancel₀ _ hx_ne]
    have hζb_ne : (ζ : K) ^ b ≠ 0 := pow_ne_zero b (hζK.ne_zero hp.out.ne_zero)
    rw [map_mul, map_pow, hτ_ζ, inv_pow, hτx, ← hpow2b, two_mul, pow_add, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ hζb_ne, one_mul]
  have hvK_mem : vK ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    rw [hstar_eq φ vK, hτ_vK]
  have hvK_pow : vK ^ p = (u : K) := by
    rw [mul_pow, ← pow_mul, mul_comm b p, pow_mul, hζK.pow_eq_one, one_pow, one_mul, hx']
  let vF : NumberField.maximalRealSubfield K := ⟨vK, hvK_mem⟩
  have hvF_int : IsIntegral ℤ vF := by
    have h1 : IsIntegral ℤ ((vF : K) ^ p) := by
      change IsIntegral ℤ (vK ^ p)
      rw [hvK_pow]
      exact u.2
    have h2 : IsIntegral ℤ (vF : K) := IsIntegral.of_pow hp.out.pos h1
    exact (isIntegral_algebraMap_iff (Subfield.subtype_injective _)).mp h2
  exact ⟨⟨vF, hvF_int⟩, hvK_pow⟩

/-- Chebotarev / Grunwald-Wang split-prime non-p-th-power theorem for `CyclotomicField p ℚ`:
any algebraic integer in `O_{Q(zeta_p)}` that is not a `p`-th power in `Q(zeta_p)` remains
a non-`p`-th-power modulo some degree-1 prime ideal lying over a prime `q = 1 (mod p)`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ u : RingOfIntegers (CyclotomicField p ℚ),
    (∀ x : CyclotomicField p ℚ, x ^ p ≠ (u : CyclotomicField p ℚ)) →
    ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧
      ∃ φ : RingOfIntegers (CyclotomicField p ℚ) →+* ZMod q,
        ¬ ∃ y : ZMod q, y ^ p = φ u

/-- Kummer's cyclotomic-unit index theorem (Washington, Theorem 8.2): when `p` does not divide
the class number `h_p^+` of the maximal real subfield `Q(zeta_p)^+`, the real cyclotomic unit
product for `(p, 2i)` is not a `p`-th power in `O_{Q(zeta_p)^+}`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
    ¬ p ∣ NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) →
    let u : RingOfIntegers (CyclotomicField p ℚ) :=
      ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
        let d := (c * ((p + 1) / 2)) % p
        let d1 := (p + 1) / 2
        (ζ ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, ζ ^ j) ^ (c ^ (p - 1 - 2 * i))
    ∀ v : RingOfIntegers (NumberField.maximalRealSubfield (CyclotomicField p ℚ)),
      ((v : NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : CyclotomicField p ℚ) ^ p ≠
        (u : CyclotomicField p ℚ)

/-- Kummer-Vandiver conjecture for irregular primes: if `p` divides the numerator of `B_{2i}`
for some `1 <= i <= (p - 3) / 2`, then `p` does not divide the class number of `Q(zeta_p)^+`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  (∃ i : ℕ, 1 ≤ i ∧ 2 * i ≤ p - 3 ∧ (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num) →
    ¬ p ∣ NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ))

theorem main : H1 → H2 → H3 → OMA.R_mo_223834_R1.H4 := by
  intro h1 h2 h3 p hp hp_odd i hi1 hi2 hbern
  have hndvd : ¬ p ∣ NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) :=
    h3 p hp_odd ⟨i, hi1, hi2, hbern⟩
  obtain ⟨ζ, hζ⟩ := exists_zeta_int p
  set u : RingOfIntegers (CyclotomicField p ℚ) :=
    ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
      let d := (c * ((p + 1) / 2)) % p
      let d1 := (p + 1) / 2
      (ζ ^ ((d1 + p - d) % p) * ∑ j ∈ Finset.range c, ζ ^ j) ^ (c ^ (p - 1 - 2 * i))
  have hnotpow_K : ∀ x : CyclotomicField p ℚ, x ^ p ≠ (u : CyclotomicField p ℚ) := by
    intro x hx
    obtain ⟨v, hv⟩ := cycUnit_real_descent p hp_odd ζ hζ i x hx
    exact h2 p hp_odd ζ hζ i hi1 hi2 hndvd v hv
  obtain ⟨q, hq, hdvd, φ, hnonres⟩ := h1 p hp_odd ζ hζ u hnotpow_K
  have : Fact q.Prime := ⟨hq⟩
  have hz : IsPrimitiveRoot (φ ζ) p := isPrimitiveRoot_map_zeta p q hq hdvd ζ hζ φ
  refine ⟨q, hq, hdvd, φ ζ, hz, ?_⟩
  set z : ZMod q := φ ζ
  set d1 := (p + 1) / 2
  set S : ℕ := ∑ c ∈ Finset.Icc 1 ((p - 1) / 2), c ^ (p - 1 - 2 * i)
  have hmap_cyc : φ u =
      ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
        (z ^ ((d1 + p - (c * d1) % p) % p) * ∑ j ∈ Finset.range c, z ^ j) ^ (c ^ (p - 1 - 2 * i)) := by
    simp [u, z, d1]
  have hprod_eq :
      ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
        let d := (c * ((p + 1) / 2)) % p
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) =
      (z ^ d1 - (z ^ d1)⁻¹) ^ S * φ u := by
    rw [hmap_cyc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [Finset.mem_Icc] at hc
    dsimp only
    rw [← mul_pow]
    congr 1
    exact factor_term_in_field hp_odd hz hc.1 hc.2
  have hunif_ne : z ^ d1 - (z ^ d1)⁻¹ ≠ 0 := by
    have hd1_eq : (1 * ((p + 1) / 2)) % p = d1 := by
      rw [one_mul, Nat.mod_eq_of_lt (by obtain ⟨m, hm⟩ := hp_odd; omega)]
    simpa only [hd1_eq] using term_ne_zero_of_isPrimitiveRoot hp_odd hz (le_refl 1) hp.out.one_lt
  have hS_dvd : p ∣ S := prime_dvd_sum_pow p hp_odd i hi1 hi2
  obtain ⟨M, hM⟩ := hS_dvd
  have hunif_pow : ((z ^ d1 - (z ^ d1)⁻¹) ^ S) ^ ((q - 1) / p) = 1 := by
    rw [hM, ← pow_mul]
    have hexp : p * M * ((q - 1) / p) = (q - 1) * M := by
      calc p * M * ((q - 1) / p) = (p * ((q - 1) / p)) * M := by ring
        _ = (q - 1) * M := by rw [Nat.mul_div_cancel' hdvd]
    rw [hexp, pow_mul, ZMod.pow_card_sub_one_eq_one hunif_ne, one_pow]
  have hcyc_ne : φ u ≠ 0 := by
    rw [hmap_cyc]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ ?_
    rw [Finset.mem_Icc] at hc
    intro h0
    have hfac := factor_term_in_field hp_odd hz hc.1 hc.2
    change z ^ ((c * d1) % p) - (z ^ ((c * d1) % p))⁻¹ =
      (z ^ d1 - (z ^ d1)⁻¹) * (z ^ ((d1 + p - (c * d1) % p) % p) * ∑ j ∈ Finset.range c, z ^ j) at hfac
    rw [h0, mul_zero] at hfac
    exact term_ne_zero_of_isPrimitiveRoot hp_odd hz hc.1 (by omega) hfac
  rw [hprod_eq, mul_pow, hunif_pow, one_mul]
  exact euler_nonresidue hq hp.out hdvd hcyc_ne hnonres

end OMA.R_mo_223834_R1_H4_R1
