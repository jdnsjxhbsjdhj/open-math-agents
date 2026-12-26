import OMAReductions.R_mo_223834_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_223834_R1_H1

open Finset

private lemma mul_mod_bij {p k : ℕ} [hp : Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ Icc 1 (p - 1), f ((c * k) % p) = ∑ c ∈ Icc 1 (p - 1), f c := by
  have hp_pos : 0 < p := hp.out.pos
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  refine Finset.sum_bij (fun c _ => (c * k) % p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    rw [mem_Icc] at hc ⊢
    have hc_ne : (c : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff c p).mp h
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hck_ne : ((c * k : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_mul]
      exact mul_ne_zero hc_ne hk_ne
    have hmod_ne : (c * k) % p ≠ 0 := by
      intro h0
      apply hck_ne
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h0
    have hlt := Nat.mod_lt (c * k) hp_pos
    omega
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_Icc] at hc₁ hc₂
    have h1 : ((c₁ * k : ℕ) : ZMod p) = ((c₂ * k : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
    rw [Nat.cast_mul, Nat.cast_mul] at h1
    have h2 : (c₁ : ZMod p) = (c₂ : ZMod p) := mul_right_cancel₀ hk_ne h1
    have h3 : c₁ % p = c₂ % p := by
      have := congrArg ZMod.val h2
      simpa only [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact h3
  · intro y hy
    rw [mem_Icc] at hy
    let x := ((y : ZMod p) * (k : ZMod p)⁻¹).val
    have hy_ne : (y : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff y p).mp h
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hx_ne_z : (x : ZMod p) ≠ 0 := by
      simp only [x, ZMod.natCast_zmod_val]
      exact mul_ne_zero hy_ne (inv_ne_zero hk_ne)
    have hx_pos : 1 ≤ x := by
      by_contra h
      have hx0 : x = 0 := by omega
      simp [hx0] at hx_ne_z
    have hx_lt : x < p := ZMod.val_lt _
    refine ⟨x, mem_Icc.mpr ⟨hx_pos, by omega⟩, ?_⟩
    have hxk : ((x * k : ℕ) : ZMod p) = (y : ZMod p) := by
      simp only [x, Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hk_ne]
    have hval := congrArg ZMod.val hxk
    simp only [ZMod.val_natCast] at hval
    rw [Nat.mod_eq_of_lt (show y < p by omega)] at hval
    exact hval

private lemma bernoulli_den_not_dvd {p : ℕ} [hp : Fact p.Prime] :
    ∀ j : ℕ, j < p - 1 → ¬ p ∣ (bernoulli j).den := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjp
    rcases j with _ | j
    · simp only [bernoulli_zero, Rat.den_one]
      exact hp.out.not_dvd_one
    · have hsum := sum_bernoulli (j + 2)
      rw [if_neg (by omega), sum_range_succ, Nat.choose_succ_self_right] at hsum
      let P : ℕ := ∏ k ∈ range (j + 1), (bernoulli k).den
      have hP_ndvd : ¬ p ∣ P := by
        intro hdiv
        obtain ⟨k, hk, hpk⟩ := (hp.out.prime.dvd_finsetProd_iff _).mp hdiv
        have hkj : k < j + 1 := mem_range.mp hk
        exact ih k hkj (by omega) hpk
      have hterm : ∀ k ∈ range (j + 1),
          ∃ z : ℤ, (P : ℚ) * (((j + 2).choose k : ℚ) * bernoulli k) = (z : ℚ) := by
        intro k hk
        have hdvd : (bernoulli k).den ∣ P := Finset.dvd_prod_of_mem _ hk
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ℤ) * ((j + 2).choose k : ℤ) * (bernoulli k).num, ?_⟩
        rw [hq]
        push_cast
        have hmul : ((bernoulli k).den : ℚ) * bernoulli k = ((bernoulli k).num : ℚ) := by
          rw [mul_comm, Rat.mul_den_eq_num]
        calc
          ((bernoulli k).den : ℚ) * (q : ℚ) * (((j + 2).choose k : ℚ) * bernoulli k)
              = (q : ℚ) * ((j + 2).choose k : ℚ) * (((bernoulli k).den : ℚ) * bernoulli k) := by ring
          _ = (q : ℚ) * ((j + 2).choose k : ℚ) * ((bernoulli k).num : ℚ) := by rw [hmul]
      choose f hf using hterm
      have hsum_int :
          (P : ℚ) * (∑ k ∈ range (j + 1), ((j + 2).choose k : ℚ) * bernoulli k) =
            ((∑ k ∈ (range (j + 1)).attach, f k.1 k.2 : ℤ) : ℚ) := by
        rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (range (j + 1))]
        refine Finset.sum_congr rfl fun k _ => hf k.1 k.2
      set Z : ℤ := -(∑ k ∈ (range (j + 1)).attach, f k.1 k.2)
      have hmul_eq : (P : ℚ) * (((j + 2 : ℕ) : ℚ) * bernoulli (j + 1)) = (Z : ℚ) := by
        have h1 : ((j + 2 : ℕ) : ℚ) * bernoulli (j + 1) =
            -(∑ k ∈ range (j + 1), ((j + 2).choose k : ℚ) * bernoulli k) := by
          linarith
        rw [h1, mul_neg, hsum_int]
        simp [Z]
      have hden_mul :
          ((P * (j + 2) : ℕ) : ℤ) * (bernoulli (j + 1)).num =
            Z * ((bernoulli (j + 1)).den : ℤ) := by
        have hq : (((P * (j + 2) : ℕ) : ℤ) * (bernoulli (j + 1)).num : ℚ) =
            (Z * ((bernoulli (j + 1)).den : ℤ) : ℚ) := by
          push_cast
          have hbn : bernoulli (j + 1) * ((bernoulli (j + 1)).den : ℚ) =
              ((bernoulli (j + 1)).num : ℚ) := Rat.mul_den_eq_num _
          calc
            (P : ℚ) * ((j : ℚ) + 2) * ((bernoulli (j + 1)).num : ℚ)
                = (P : ℚ) * (((j + 2 : ℕ) : ℚ) * bernoulli (j + 1)) *
                    ((bernoulli (j + 1)).den : ℚ) := by
                  rw [← hbn]; push_cast; ring
            _ = (Z : ℚ) * ((bernoulli (j + 1)).den : ℚ) := by rw [hmul_eq]
        exact_mod_cast hq
      have hden_dvd_int : ((bernoulli (j + 1)).den : ℤ) ∣
          ((P * (j + 2) : ℕ) : ℤ) * (bernoulli (j + 1)).num := ⟨Z, by rw [hden_mul, mul_comm]⟩
      have hden_dvd_nat : (bernoulli (j + 1)).den ∣ P * (j + 2) * (bernoulli (j + 1)).num.natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr hden_dvd_int
        rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h
        exact h
      have hcop : Nat.Coprime (bernoulli (j + 1)).den (bernoulli (j + 1)).num.natAbs :=
        (bernoulli (j + 1)).reduced.symm
      have hden_dvd : (bernoulli (j + 1)).den ∣ P * (j + 2) :=
        hcop.dvd_of_dvd_mul_right hden_dvd_nat
      intro hpd
      have hpmul : p ∣ P * (j + 2) := hpd.trans hden_dvd
      rcases hp.out.dvd_mul.mp hpmul with hP | hj2
      · exact hP_ndvd hP
      · have hle := Nat.le_of_dvd (by omega) hj2
        omega

private lemma sq_dvd_sum_pow {p m : ℕ} [hp : Fact p.Prime]
    (hm2 : 2 ≤ m) (hmp : m ≤ p - 3) (hB : (p : ℤ) ∣ (bernoulli m).num) :
    p ^ 2 ∣ ∑ c ∈ Icc 1 (p - 1), c ^ m := by
  have hp_pos : 0 < p := hp.out.pos
  have hrange_eq : ∑ c ∈ Icc 1 (p - 1), c ^ m = ∑ c ∈ range p, c ^ m := by
    have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
      ext x
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hsplit, sum_insert (by simp), zero_pow (by omega), zero_add]
  rw [hrange_eq]
  have hfaul := sum_range_pow p m
  let P : ℕ := ∏ j ∈ range (m + 1), (bernoulli j).den
  have hP_ndvd : ¬ p ∣ P := by
    intro hdiv
    obtain ⟨j, hj, hpj⟩ := (hp.out.prime.dvd_finsetProd_iff _).mp hdiv
    exact bernoulli_den_not_dvd j (by have := mem_range.mp hj; omega) hpj
  let D : ℕ := (m + 1) * P
  have hD_ndvd : ¬ p ∣ D := by
    intro hdiv
    rcases hp.out.dvd_mul.mp hdiv with hm1 | hP
    · have hle := Nat.le_of_dvd (by omega) hm1
      omega
    · exact hP_ndvd hP
  have hterm : ∀ j ∈ range (m + 1),
      ∃ z : ℤ, (p : ℤ) ^ 2 ∣ z ∧
        (D : ℚ) * (bernoulli j * ((m + 1).choose j : ℚ) * (p : ℚ) ^ (m + 1 - j) / (m + 1 : ℚ)) =
          (z : ℚ) := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k => (bernoulli k).den) hj
    refine ⟨(q : ℤ) * (bernoulli j).num * ((m + 1).choose j : ℤ) * (p : ℤ) ^ (m + 1 - j), ?_, ?_⟩
    · by_cases hjm : j = m
      · rw [hjm, show m + 1 - m = 1 by omega, pow_one]
        obtain ⟨u, hu⟩ := hB
        refine ⟨(q : ℤ) * u * ((m + 1).choose m : ℤ), ?_⟩
        rw [hu]
        ring
      · have hexp : 2 ≤ m + 1 - j := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hexp
        rw [he, pow_add]
        refine ⟨(q : ℤ) * (bernoulli j).num * ((m + 1).choose j : ℤ) * (p : ℤ) ^ e, ?_⟩
        ring
    · have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
      have hmul : ((bernoulli j).den : ℚ) * bernoulli j = ((bernoulli j).num : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]
      dsimp only [D, P]
      rw [hq]
      push_cast
      have hcancel :
          ((m : ℚ) + 1) * (((bernoulli j).den : ℚ) * (q : ℚ)) *
            (bernoulli j * ((m + 1).choose j : ℚ) * (p : ℚ) ^ (m + 1 - j) / ((m : ℚ) + 1)) =
            (q : ℚ) * (((bernoulli j).den : ℚ) * bernoulli j) * ((m + 1).choose j : ℚ) *
              (p : ℚ) ^ (m + 1 - j) := by
        field_simp [hm1_ne]
      rw [hcancel, hmul]
  choose f hf_dvd hf_eq using hterm
  have hmul_sum :
      ((D : ℤ) * (∑ c ∈ range p, (c : ℤ) ^ m) : ℚ) =
        ((∑ j ∈ (range (m + 1)).attach, f j.1 j.2 : ℤ) : ℚ) := by
    push_cast
    rw [hfaul, Finset.mul_sum, ← Finset.sum_attach (range (m + 1))]
    exact Finset.sum_congr rfl fun j _ => hf_eq j.1 j.2
  have hint : (D : ℤ) * (∑ c ∈ range p, (c : ℤ) ^ m) =
      ∑ j ∈ (range (m + 1)).attach, f j.1 j.2 := by
    exact_mod_cast hmul_sum
  have hdvd_int : (p : ℤ) ^ 2 ∣ (D : ℤ) * (∑ c ∈ range p, (c : ℤ) ^ m) := by
    rw [hint]
    exact Finset.dvd_sum fun j _ => hf_dvd j.1 j.2
  have hdvd_nat : p ^ 2 ∣ D * ∑ c ∈ range p, c ^ m := by
    have h : ((p ^ 2 : ℕ) : ℤ) ∣ ((D * ∑ c ∈ range p, c ^ m : ℕ) : ℤ) := by
      simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_sum] using hdvd_int
    exact Int.ofNat_dvd.mp h
  have hcop : (p ^ 2).Coprime D := (hp.out.coprime_iff_not_dvd.mpr hD_ndvd).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {x y : R} (hy : y ^ 2 = 0) :
    ∀ m : ℕ, 1 ≤ m → (x + y) ^ m = x ^ m + (m : R) * y * x ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [pow_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h1 : (x ^ (m + 1) + ((m : R) + 1) * y * x ^ m) * (x + y) =
          x ^ (m + 2) + ((m : R) + 1 + 1) * y * x ^ (m + 1) +
            ((m : R) + 1) * y ^ 2 * x ^ m := by ring
      rw [h1, hy, mul_zero, zero_mul, add_zero]

private lemma mul_pow_eq_of_mul_eq {R : Type*} [CommRing R] {p a b : R} (h : p * a = p * b) :
    ∀ e : ℕ, p * a ^ e = p * b ^ e := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      p * a ^ (e + 1) = (p * a ^ e) * a := by ring
      _ = (p * b ^ e) * a := by rw [ih]
      _ = (p * a) * b ^ e := by ring
      _ = (p * b) * b ^ e := by rw [h]
      _ = p * b ^ (e + 1) := by ring

private lemma dvd_sum_mul_div {p m k : ℕ} [hp : Fact p.Prime]
    (hm2 : 2 ≤ m) (hmp : m ≤ p - 3)
    (hpow : p ^ 2 ∣ ∑ c ∈ Icc 1 (p - 1), c ^ m)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    p ∣ ∑ c ∈ Icc 1 (p - 1), c ^ (m - 1) * ((k * c) / p) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp2_zero : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hsum_zero : ∑ c ∈ Icc 1 (p - 1), (c : ZMod (p ^ 2)) ^ m = 0 := by
    simpa [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hpow
  have hstep : ∀ c ∈ Icc 1 (p - 1),
      ((k * c : ℕ) : ZMod (p ^ 2)) ^ m =
        ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ m +
          (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2)) *
            ((k * c : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
    intro c _
    have hdiv : k * c = k * c % p + p * (k * c / p) := (Nat.mod_add_div (k * c) p).symm
    have hy2 : ((p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2))) ^ 2 = 0 := by
      rw [mul_pow, hp2_zero, zero_mul]
    have h1 : ((k * c : ℕ) : ZMod (p ^ 2)) ^ m =
        ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ m +
          (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2))) *
            ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
      conv_lhs => rw [hdiv]
      push_cast
      exact add_pow_of_sq_zero hy2 m (by omega)
    have hpa : (p : ZMod (p ^ 2)) * ((k * c % p : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((k * c : ℕ) : ZMod (p ^ 2)) := by
      conv_rhs => rw [hdiv]
      push_cast
      have h2 : (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2))) = 0 := by
        rw [← mul_assoc, ← sq, hp2_zero, zero_mul]
      rw [mul_add, h2, add_zero]
    have hpe := mul_pow_eq_of_mul_eq hpa (m - 1)
    rw [h1]
    congr 1
    calc
      (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2))) *
          ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1)
          = (m : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2)) *
              ((p : ZMod (p ^ 2)) * ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1)) := by ring
      _ = (m : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2)) *
              ((p : ZMod (p ^ 2)) * ((k * c : ℕ) : ZMod (p ^ 2)) ^ (m - 1)) := by rw [hpe]
      _ = (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((k * c / p : ℕ) : ZMod (p ^ 2)) *
              ((k * c : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by ring
  have hsum_all := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib] at hsum_all
  have hlhs : ∑ c ∈ Icc 1 (p - 1), ((k * c : ℕ) : ZMod (p ^ 2)) ^ m = 0 := by
    have h : ∑ c ∈ Icc 1 (p - 1), ((k * c : ℕ) : ZMod (p ^ 2)) ^ m =
        (k : ZMod (p ^ 2)) ^ m * ∑ c ∈ Icc 1 (p - 1), (c : ZMod (p ^ 2)) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Nat.cast_mul, mul_pow]
    rw [h, hsum_zero, mul_zero]
  have hrhs1 : ∑ c ∈ Icc 1 (p - 1), ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ m = 0 := by
    have hcomm : ∑ c ∈ Icc 1 (p - 1), ((k * c % p : ℕ) : ZMod (p ^ 2)) ^ m =
        ∑ c ∈ Icc 1 (p - 1), ((c * k % p : ℕ) : ZMod (p ^ 2)) ^ m := by
      refine Finset.sum_congr rfl fun c _ => by rw [Nat.mul_comm]
    rw [hcomm, mul_mod_bij hk1 hkp (fun c => (c : ZMod (p ^ 2)) ^ m), hsum_zero]
  rw [hlhs, hrhs1, zero_add] at hsum_all
  have hrhs2 :
      ((p * (m * k ^ (m - 1) * ∑ c ∈ Icc 1 (p - 1), c ^ (m - 1) * (k * c / p)) : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [hsum_all]
    push_cast
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hdvd2 : p ^ 2 ∣ p * (m * k ^ (m - 1) * ∑ c ∈ Icc 1 (p - 1), c ^ (m - 1) * (k * c / p)) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hrhs2
  have hdvd1 : p ∣ m * k ^ (m - 1) * ∑ c ∈ Icc 1 (p - 1), c ^ (m - 1) * (k * c / p) := by
    rw [sq] at hdvd2
    exact (Nat.mul_dvd_mul_iff_left hp_pos).mp hdvd2
  have hm_ndvd : ¬ p ∣ m := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hk_ndvd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.out.dvd_mul.mp hdvd1 with hmk | hres
  · rcases hp.out.dvd_mul.mp hmk with hm' | hk'
    · exact absurd hm' hm_ndvd
    · exact absurd (hp.out.dvd_of_dvd_pow hk') hk_ndvd
  · exact hres

private theorem solution_aux : OMA.R_mo_223834_R1.H1 := by
  intro p hp hodd i hi1 hi2 hB a ha t ht
  rw [mem_Icc] at ha ht
  have hp_pos : 0 < p := hp.out.pos
  have hpow : p ^ 2 ∣ ∑ c ∈ Icc 1 (p - 1), c ^ (2 * i) :=
    sq_dvd_sum_pow (by omega) (by omega) hB
  have hdiv_a : p ∣ ∑ c ∈ Icc 1 (p - 1), c ^ (2 * i - 1) * ((a * c) / p) :=
    dvd_sum_mul_div (by omega) (by omega) hpow ha.1 (by omega)
  have hdiv_a1 : p ∣ ∑ c ∈ Icc 1 (p - 1), c ^ (2 * i - 1) * (((1 + a) * c) / p) :=
    dvd_sum_mul_div (by omega) (by omega) hpow (by omega) (by omega)
  rw [← ZMod.natCast_eq_zero_iff]
  have ht_ne : (t : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff t p).mp h
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  apply mul_left_cancel₀ (pow_ne_zero (2 * i - 1) ht_ne)
  rw [mul_zero, Nat.cast_sum, Finset.mul_sum]
  have hterm_eq : ∀ b ∈ Icc 1 (p - 1),
      (t : ZMod p) ^ (2 * i - 1) *
        (((p - b ^ (2 * i - 1) % p) *
          (((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p) : ℕ) : ZMod p) =
      -((((b * t) % p : ℕ) : ZMod p) ^ (2 * i - 1) *
          ((((1 + a) * ((b * t) % p)) / p : ℕ) : ZMod p) -
        (((b * t) % p : ℕ) : ZMod p) ^ (2 * i - 1) *
          (((a * ((b * t) % p)) / p : ℕ) : ZMod p)) := by
    intro b _
    have hle1 : b ^ (2 * i - 1) % p ≤ p := le_of_lt (Nat.mod_lt _ hp_pos)
    have hle2 : (a * ((b * t) % p)) / p ≤ ((1 + a) * ((b * t) % p)) / p :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub hle2, ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_mul, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    mul_mod_bij ht.1 ht.2 (fun c => (c : ZMod p) ^ (2 * i - 1) * ((((1 + a) * c) / p : ℕ) : ZMod p)),
    mul_mod_bij ht.1 ht.2 (fun c => (c : ZMod p) ^ (2 * i - 1) * (((a * c) / p : ℕ) : ZMod p))]
  have hz1 : ∑ c ∈ Icc 1 (p - 1), (c : ZMod p) ^ (2 * i - 1) * ((((1 + a) * c) / p : ℕ) : ZMod p) = 0 := by
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv_a1
  have hz2 : ∑ c ∈ Icc 1 (p - 1), (c : ZMod p) ^ (2 * i - 1) * (((a * c) / p : ℕ) : ZMod p) = 0 := by
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv_a
  rw [hz1, hz2, sub_self, neg_zero]

end OMA.P_mo_223834_R1_H1

theorem OMA.solution : OMA.R_mo_223834_R1.H1 :=
  OMA.P_mo_223834_R1_H1.solution_aux
