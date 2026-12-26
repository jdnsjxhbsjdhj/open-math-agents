import OMAStatements.S_mo_490165

namespace MO490165Disproof

open CategoryTheory

/-! ### 1. The group `G = (C₃ ≀ S₅) ×_{C₂} C₄` -/

private def signOfZMod4 (c : ZMod 4) : ℤˣ :=
  if Even c.val then 1 else -1

private lemma signOfZMod4_zero : signOfZMod4 0 = 1 := by decide

private lemma signOfZMod4_add (x y : ZMod 4) :
    signOfZMod4 (x + y) = signOfZMod4 x * signOfZMod4 y := by
  decide +revert

private lemma signOfZMod4_neg (x : ZMod 4) :
    signOfZMod4 (-x) = signOfZMod4 x := by
  decide +revert

private structure GElem where
  a : Fin 5 → ZMod 3
  σ : Equiv.Perm (Fin 5)
  c : ZMod 4
  parity : Equiv.Perm.sign σ = signOfZMod4 c
deriving DecidableEq

private lemma GElem.ext {g h : GElem} (ha : g.a = h.a) (hσ : g.σ = h.σ) (hc : g.c = h.c) :
    g = h := by
  cases g; cases h
  simp only at ha hσ hc
  subst ha; subst hσ; subst hc
  rfl

private instance : One GElem where
  one := ⟨0, 1, 0, by simp [signOfZMod4_zero]⟩

private instance : Mul GElem where
  mul g h :=
    ⟨fun i => g.a i + h.a (g.σ⁻¹ i),
     g.σ * h.σ,
     g.c + h.c,
     by rw [map_mul, g.parity, h.parity, signOfZMod4_add]⟩

private instance : Inv GElem where
  inv g :=
    ⟨fun i => -g.a (g.σ i),
     g.σ⁻¹,
     -g.c,
     by rw [map_inv, Int.units_inv_eq_self, g.parity, signOfZMod4_neg]⟩

@[simp] private lemma GElem.one_a : (1 : GElem).a = 0 := rfl
@[simp] private lemma GElem.one_σ : (1 : GElem).σ = 1 := rfl
@[simp] private lemma GElem.one_c : (1 : GElem).c = 0 := rfl
@[simp] private lemma GElem.mul_a (g h : GElem) (i : Fin 5) :
    (g * h).a i = g.a i + h.a (g.σ⁻¹ i) := rfl
@[simp] private lemma GElem.mul_σ (g h : GElem) : (g * h).σ = g.σ * h.σ := rfl
@[simp] private lemma GElem.mul_c (g h : GElem) : (g * h).c = g.c + h.c := rfl
@[simp] private lemma GElem.inv_a (g : GElem) (i : Fin 5) :
    g⁻¹.a i = -g.a (g.σ i) := rfl
@[simp] private lemma GElem.inv_σ (g : GElem) : g⁻¹.σ = g.σ⁻¹ := rfl
@[simp] private lemma GElem.inv_c (g : GElem) : g⁻¹.c = -g.c := rfl

private instance : Group GElem where
  mul_assoc g h k := by
    apply GElem.ext
    · funext i; simp [add_assoc]
    · simp [mul_assoc]
    · simp [add_assoc]
  one_mul g := by
    apply GElem.ext
    · funext i; simp
    · simp
    · simp
  mul_one g := by
    apply GElem.ext
    · funext i; simp
    · simp
    · simp
  inv_mul_cancel g := by
    apply GElem.ext
    · funext i; simp
    · simp
    · simp

private def gelemEquiv :
    GElem ≃ { x : (Fin 5 → ZMod 3) × Equiv.Perm (Fin 5) × ZMod 4 //
      Equiv.Perm.sign x.2.1 = signOfZMod4 x.2.2 } where
  toFun g := ⟨(g.a, g.σ, g.c), g.parity⟩
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite GElem :=
  Finite.of_equiv _ gelemEquiv.symm

private noncomputable instance : Fintype GElem :=
  Fintype.ofFinite GElem

/-! ### 2. The cyclic 2-subgroup `D = ⟨x₀⟩ ≅ C₄` and its centralizer `H` -/

private def s01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1

private lemma s01_sq : s01 * s01 = 1 := Equiv.swap_mul_self 0 1
private lemma s01_inv : s01⁻¹ = s01 := by decide
private lemma s01_fix_iff (i : Fin 5) : s01 i = i ↔ 2 ≤ i.val := by
  fin_cases i <;> decide

private def x0 : GElem where
  a := 0
  σ := s01
  c := 1
  parity := by decide

private def D : Subgroup GElem := Subgroup.zpowers x0

private lemma x0_sq : x0 ^ 2 = ⟨0, 1, 2, by decide⟩ := by
  rw [sq]
  apply GElem.ext
  · funext i; simp [x0]
  · simp [x0, s01_sq]
  · change (1 : ZMod 4) + 1 = 2; decide

private lemma x0_pow_four : x0 ^ 4 = 1 := by
  have h4 : x0 ^ 4 = x0 ^ 2 * x0 ^ 2 := by rw [← pow_add]
  rw [h4, x0_sq]
  apply GElem.ext
  · funext i; simp
  · simp
  · change (2 : ZMod 4) + 2 = 0; decide

private lemma x0_sq_ne_one : x0 ^ 2 ≠ 1 := by
  intro h
  have hc := congrArg GElem.c h
  rw [x0_sq] at hc
  exact absurd hc (by decide)

private lemma x0_ne_one : x0 ≠ 1 := by
  intro h
  have hc := congrArg GElem.c h
  exact absurd hc (by decide)

private lemma orderOf_x0 : orderOf x0 = 4 := by
  have hdvd : orderOf x0 ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one x0_pow_four
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  rcases hdvd with ⟨k, hk2, hk⟩
  interval_cases k
  · rw [pow_zero] at hk
    exact absurd (orderOf_eq_one_iff.mp hk) x0_ne_one
  · rw [pow_one] at hk
    have h2 : x0 ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one x0
    exact absurd h2 x0_sq_ne_one
  · simpa using hk

private lemma card_D : Nat.card D = 4 := by
  rw [D, Nat.card_zpowers, orderOf_x0]

private lemma isCyclic_D : IsCyclic D := by
  refine ⟨⟨x0, Subgroup.mem_zpowers x0⟩, fun ⟨y, hy⟩ => ?_⟩
  rw [D, Subgroup.mem_zpowers_iff] at hy
  rcases hy with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  simp

private lemma isPGroup_D : IsPGroup 2 D :=
  IsPGroup.of_card (n := 2) (by rw [card_D]; norm_num)

private lemma x0_sq_mul (g : GElem) : x0 ^ 2 * g = g * x0 ^ 2 := by
  rw [x0_sq]
  apply GElem.ext
  · funext i; simp
  · simp
  · simp [add_comm]

private lemma conj_x0_invol (g : GElem) : x0 * (x0 * g * x0⁻¹) * x0⁻¹ = g := by
  have h1 : x0 * (x0 * g * x0⁻¹) * x0⁻¹ = (x0 ^ 2 * g) * (x0 ^ 2)⁻¹ := by
    rw [sq]; group
  rw [h1, x0_sq_mul]
  group

private abbrev H : Subgroup GElem := Subgroup.centralizer (D : Set GElem)

private lemma mem_H_iff_comm_x0 (g : GElem) : g ∈ H ↔ x0 * g = g * x0 := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    exact hg x0 (Subgroup.mem_zpowers x0)
  · intro hcomm d hd
    rw [SetLike.mem_coe, D, Subgroup.mem_zpowers_iff] at hd
    rcases hd with ⟨k, rfl⟩
    exact Commute.zpow_left hcomm k

private lemma mem_H_iff (g : GElem) :
    g ∈ H ↔ g.a 0 = g.a 1 ∧ g.σ * s01 = s01 * g.σ := by
  rw [mem_H_iff_comm_x0]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have ha := congrArg (fun u : GElem => u.a 1) h
      simpa [x0, s01_inv, s01] using ha
    · have hσ := congrArg GElem.σ h
      simpa [x0] using hσ.symm
  · rintro ⟨ha, hσ⟩
    apply GElem.ext
    · funext i
      simp only [GElem.mul_a, x0, Pi.zero_apply, zero_add, add_zero, s01_inv]
      fin_cases i
      · change g.a (s01 0) = g.a 0
        rw [show s01 0 = 1 by decide]; exact ha.symm
      · change g.a (s01 1) = g.a 1
        rw [show s01 1 = 0 by decide]; exact ha
      · change g.a (s01 2) = g.a 2
        rw [show s01 2 = 2 by decide]
      · change g.a (s01 3) = g.a 3
        rw [show s01 3 = 3 by decide]
      · change g.a (s01 4) = g.a 4
        rw [show s01 4 = 4 by decide]
    · simpa [x0] using hσ.symm
    · simp [x0, add_comm]

private instance : DecidablePred (· ∈ H) :=
  fun g => decidable_of_iff _ (mem_H_iff g).symm

private lemma comm_s01_preserves_ge2 {σ : Equiv.Perm (Fin 5)}
    (hσ : σ * s01 = s01 * σ) (i : Fin 5) :
    2 ≤ (σ i).val ↔ 2 ≤ i.val := by
  rw [← s01_fix_iff, ← s01_fix_iff]
  have h : σ (s01 i) = s01 (σ i) := by
    have := Equiv.Perm.ext_iff.mp hσ i
    simpa [Equiv.Perm.mul_apply] using this
  rw [← h]
  exact σ.injective.eq_iff

private lemma comm_s01_inv {σ : Equiv.Perm (Fin 5)}
    (hσ : σ * s01 = s01 * σ) : σ⁻¹ * s01 = s01 * σ⁻¹ := by
  have h : σ⁻¹ * (σ * s01) * σ⁻¹ = σ⁻¹ * (s01 * σ) * σ⁻¹ := by rw [hσ]
  simpa [mul_assoc] using h.symm

private def cOfParity (s : ℤˣ) (b : Bool) : ZMod 4 :=
  (if s = 1 then 0 else 1) + (if b then 2 else 0)

private lemma signOfZMod4_cOfParity (s : ℤˣ) (b : Bool) :
    signOfZMod4 (cOfParity s b) = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases b <;> decide

private lemma cOfParity_roundtrip (c : ZMod 4) :
    cOfParity (signOfZMod4 c) (decide (2 ≤ c.val)) = c := by
  decide +revert

private lemma decide_cOfParity (s : ℤˣ) (b : Bool) :
    decide (2 ≤ (cOfParity s b).val) = b := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases b <;> decide

private def HEquiv :
    H ≃ (Fin 4 → ZMod 3) × { σ : Equiv.Perm (Fin 5) // σ * s01 = s01 * σ } × Bool where
  toFun h :=
    (fun k => h.1.a (if k.val = 0 then 0 else ⟨k.val + 1, by omega⟩),
     ⟨h.1.σ, ((mem_H_iff h.1).mp h.2).2⟩,
     decide (2 ≤ h.1.c.val))
  invFun t :=
    ⟨⟨fun i => if h0 : i.val = 0 then t.1 0
               else if h1 : i.val = 1 then t.1 0
               else t.1 ⟨i.val - 1, by omega⟩,
      t.2.1.1,
      cOfParity (Equiv.Perm.sign t.2.1.1) t.2.2,
      (signOfZMod4_cOfParity _ _).symm⟩,
     (mem_H_iff _).mpr ⟨by simp, t.2.1.2⟩⟩
  left_inv h := by
    apply Subtype.ext
    apply GElem.ext
    · funext i
      have ha01 := ((mem_H_iff h.1).mp h.2).1
      fin_cases i
      · simp
      · simp [ha01]
      · simp
      · simp
      · simp
    · rfl
    · simp only [h.1.parity, cOfParity_roundtrip]
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext k
      fin_cases k <;> simp
    · rfl
    · simp [decide_cOfParity]

private lemma card_comm_s01 :
    Fintype.card { σ : Equiv.Perm (Fin 5) // σ * s01 = s01 * σ } = 12 := by
  decide

private lemma card_H : Nat.card H = 1944 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr HEquiv]
  simp [Fintype.card_prod, card_comm_s01]

private lemma p_part_div_six :
    2 ^ (Nat.card H / Nat.card D).factorization 2 ∣ 6 := by
  rw [card_H, card_D]
  have h1 : (1944 / 4 : ℕ) = 2 * 243 := by norm_num
  rw [h1, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have h3 : (243 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [h2, h3]
  norm_num

/-! ### 3. Roots of unity `i` and `ω`, and algebraic integers -/

private noncomputable def ω : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

private lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  unfold ω
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

private lemma ω_cube : ω ^ 3 = 1 := by
  have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
  rw [ω_sq_add_ω_add_one, mul_zero] at h
  exact sub_eq_zero.mp h

private noncomputable def iPow (c : ZMod 4) : ℂ := Complex.I ^ c.val
private noncomputable def wPow (z : ZMod 3) : ℂ := ω ^ z.val

private lemma iPow_zero : iPow 0 = 1 := by simp [iPow]

private lemma I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  have hdiv := Nat.mod_add_div n 4
  conv_rhs => rw [← hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

private lemma iPow_add (x y : ZMod 4) : iPow (x + y) = iPow x * iPow y := by
  simp only [iPow, ZMod.val_add, I_pow_mod_four, pow_add]

private lemma wPow_zero : wPow 0 = 1 := by simp [wPow]

private lemma ω_pow_mod_three (n : ℕ) : ω ^ (n % 3) = ω ^ n := by
  have hdiv := Nat.mod_add_div n 3
  conv_rhs => rw [← hdiv, pow_add, pow_mul, ω_cube, one_pow, mul_one]

private lemma wPow_add (x y : ZMod 3) : wPow (x + y) = wPow x * wPow y := by
  simp only [wPow, ZMod.val_add, ω_pow_mod_three, pow_add]

private lemma isIntegral_I : IsIntegral ℤ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  · simp [Complex.I_sq]

private lemma isIntegral_ω : IsIntegral ℤ ω := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, ?_, ?_⟩
  · have h : Polynomial.X ^ 2 + Polynomial.X + (1 : Polynomial ℤ) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
    rw [h]
    exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
  · simpa using ω_sq_add_ω_add_one

private noncomputable def iAlg : integralClosure ℤ ℂ := ⟨Complex.I, isIntegral_I⟩
private noncomputable def ωAlg : integralClosure ℤ ℂ := ⟨ω, isIntegral_ω⟩

private noncomputable def iPowAlg (c : ZMod 4) : integralClosure ℤ ℂ := iAlg ^ c.val
private noncomputable def wPowAlg (z : ZMod 3) : integralClosure ℤ ℂ := ωAlg ^ z.val

private lemma coe_iAlg : ((iAlg : integralClosure ℤ ℂ) : ℂ) = Complex.I := rfl
private lemma coe_two_alg : ((2 : integralClosure ℤ ℂ) : ℂ) = 2 := rfl

private lemma coe_iPowAlg (c : ZMod 4) : ((iPowAlg c : integralClosure ℤ ℂ) : ℂ) = iPow c := by
  simp [iPowAlg, iAlg, iPow]

private lemma coe_wPowAlg (z : ZMod 3) : ((wPowAlg z : integralClosure ℤ ℂ) : ℂ) = wPow z := by
  simp [wPowAlg, ωAlg, wPow]

private lemma not_isUnit_two_integralClosure :
    ¬ IsUnit (2 : integralClosure ℤ ℂ) := by
  intro hu
  rcases hu.exists_right_inv with ⟨u, h2u⟩
  have h2uC : (2 : ℂ) * (u : ℂ) = 1 := by
    have := congrArg (fun x : integralClosure ℤ ℂ => (x : ℂ)) h2u
    push_cast at this
    exact this
  have hu_val : (u : ℂ) = (2 : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right h2uC
  rcases u.2 with ⟨p, hmonic, hroot⟩
  rw [hu_val, Polynomial.eval₂_eq_sum_range] at hroot
  simp only [eq_intCast] at hroot
  set n := p.natDegree
  have hmul : (∑ i ∈ Finset.range (n + 1), (p.coeff i : ℂ) * (2 : ℂ)⁻¹ ^ i) * (2 : ℂ) ^ n = 0 := by
    rw [hroot, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (p.coeff i : ℂ) * (2 : ℂ)⁻¹ ^ i * (2 : ℂ) ^ n =
      ((p.coeff i * (2 : ℤ) ^ (n - i) : ℤ) : ℂ) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ i * (2 : ℂ) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← mul_assoc, mul_assoc (p.coeff i : ℂ), inv_pow,
      inv_mul_cancel₀ (pow_ne_zero i (by norm_num : (2 : ℂ) ≠ 0)), mul_one]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, ← Int.cast_sum] at hmul
  have hint : (∑ i ∈ Finset.range (n + 1), p.coeff i * (2 : ℤ) ^ (n - i)) = 0 :=
    Int.cast_eq_zero.mp hmul
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hmonic.coeff_natDegree] at hint
  have heven : (2 : ℤ) ∣ ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hlt : i < n := Finset.mem_range.mp hi
    have hpos : 1 ≤ n - i := by omega
    have hpow : (2 : ℤ) ^ (n - i) = 2 * (2 : ℤ) ^ (n - i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow]
    exact ⟨p.coeff i * 2 ^ (n - i - 1), by ring⟩
  rcases heven with ⟨k, hk⟩
  omega

private lemma exists_maximal_ideal_two :
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsMaximal ∧ (2 : integralClosure ℤ ℂ) ∈ P := by
  have hne : Ideal.span ({(2 : integralClosure ℤ ℂ)} : Set _) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    exact not_isUnit_two_integralClosure (IsUnit.of_mul_eq_one u hu.symm)
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨P, hPmax, hle (Ideal.subset_span rfl)⟩

private lemma iPowAlg_sub_one_mem {P : Ideal (integralClosure ℤ ℂ)}
    (hPmax : P.IsMaximal) (h2 : (2 : integralClosure ℤ ℂ) ∈ P) (c : ZMod 4) :
    iPowAlg c - 1 ∈ P := by
  have hi_sub : iAlg - 1 ∈ P := by
    have hsq : (iAlg - 1) * (iAlg - 1) = (2 : integralClosure ℤ ℂ) * (-iAlg) := by
      apply Subtype.ext
      push_cast
      rw [coe_iAlg, coe_two_alg]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hmem : (iAlg - 1) * (iAlg - 1) ∈ P := by
      rw [hsq]
      exact P.mul_mem_right (-iAlg) h2
    exact (hPmax.isPrime.mem_or_mem hmem).elim id id
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide +revert
  rcases hc with rfl | rfl | rfl | rfl
  · have h0 : iPowAlg 0 - 1 = 0 := by
      apply Subtype.ext; push_cast; rw [coe_iPowAlg, iPow_zero]; ring
    rw [h0]; exact P.zero_mem
  · have h1 : iPowAlg 1 - 1 = iAlg - 1 := by
      apply Subtype.ext; push_cast; rw [coe_iPowAlg, coe_iAlg, iPow]
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
    rw [h1]; exact hi_sub
  · have h2eq : iPowAlg 2 - 1 = -(2 : integralClosure ℤ ℂ) := by
      apply Subtype.ext; push_cast; rw [coe_iPowAlg, coe_two_alg, iPow]
      rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
      norm_num
    rw [h2eq]; exact P.neg_mem h2
  · have h3eq : iPowAlg 3 - 1 = -(iAlg - 1) - (2 : integralClosure ℤ ℂ) := by
      apply Subtype.ext; push_cast; rw [coe_iPowAlg, coe_iAlg, coe_two_alg, iPow]
      rw [show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three]
      ring
    rw [h3eq]; exact P.sub_mem (P.neg_mem hi_sub) h2

/-! ### 4. The representations `V` (dim 20) of `G` and `W` (dim 6) of `H` -/

private abbrev Pairs5 := { p : Fin 5 × Fin 5 // p.1 ≠ p.2 }
private abbrev Pairs3 := { p : Fin 5 × Fin 5 // p.1 ≠ p.2 ∧ 2 ≤ p.1.val ∧ 2 ≤ p.2.val }

private instance : Nonempty Pairs5 := ⟨⟨(0, 1), by decide⟩⟩
private instance : Nonempty Pairs3 := ⟨⟨(2, 3), by decide⟩⟩

private lemma card_Pairs5 : Fintype.card Pairs5 = 20 := by decide
private lemma card_Pairs3 : Fintype.card Pairs3 = 6 := by decide

private noncomputable def Vlin (g : GElem) : (Pairs5 → ℂ) →ₗ[ℂ] (Pairs5 → ℂ) where
  toFun v y := iPow g.c * wPow (g.a y.1.1 + 2 * g.a y.1.2) *
    v ⟨(g.σ⁻¹ y.1.1, g.σ⁻¹ y.1.2), fun h => y.2 (g.σ⁻¹.injective h)⟩
  map_add' v w := by funext y; simp [mul_add]
  map_smul' r v := by funext y; simp; ring

private noncomputable def Vrep : Representation ℂ GElem (Pairs5 → ℂ) where
  toFun := Vlin
  map_one' := by
    apply LinearMap.ext; intro v; funext y
    simp [Vlin, iPow_zero, wPow_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext y
    change Vlin (g * h) v y = Vlin g (Vlin h v) y
    simp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk, GElem.mul_c, GElem.mul_a,
      GElem.mul_σ, mul_inv_rev, Equiv.Perm.mul_apply, iPow_add]
    have hadd : (g.a y.1.1 + h.a (g.σ⁻¹ y.1.1)) + 2 * (g.a y.1.2 + h.a (g.σ⁻¹ y.1.2)) =
        (g.a y.1.1 + 2 * g.a y.1.2) + (h.a (g.σ⁻¹ y.1.1) + 2 * h.a (g.σ⁻¹ y.1.2)) := by ring
    rw [hadd, wPow_add]
    ring

private noncomputable def V : FDRep ℂ GElem := FDRep.of Vrep

private lemma finrank_V : Module.finrank ℂ V = 20 := by
  change Module.finrank ℂ (Pairs5 → ℂ) = 20
  rw [Module.finrank_pi, card_Pairs5]

private noncomputable def Wlin (h : H) : (Pairs3 → ℂ) →ₗ[ℂ] (Pairs3 → ℂ) where
  toFun v y := wPow (h.1.a y.1.1 + 2 * h.1.a y.1.2) *
    v ⟨(h.1.σ⁻¹ y.1.1, h.1.σ⁻¹ y.1.2),
       ⟨fun heq => y.2.1 (h.1.σ⁻¹.injective heq),
        (comm_s01_preserves_ge2 (comm_s01_inv ((mem_H_iff h.1).mp h.2).2) y.1.1).mpr y.2.2.1,
        (comm_s01_preserves_ge2 (comm_s01_inv ((mem_H_iff h.1).mp h.2).2) y.1.2).mpr y.2.2.2⟩⟩
  map_add' v w := by funext y; simp [mul_add]
  map_smul' r v := by funext y; simp; ring

private noncomputable def Wrep : Representation ℂ H (Pairs3 → ℂ) where
  toFun := Wlin
  map_one' := by
    apply LinearMap.ext; intro v; funext y
    simp [Wlin, wPow_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext y
    change Wlin (g * h) v y = Wlin g (Wlin h v) y
    simp only [Wlin, LinearMap.coe_mk, AddHom.coe_mk, Subgroup.coe_mul, GElem.mul_a,
      GElem.mul_σ, mul_inv_rev, Equiv.Perm.mul_apply]
    have hadd : (g.1.a y.1.1 + h.1.a (g.1.σ⁻¹ y.1.1)) + 2 * (g.1.a y.1.2 + h.1.a (g.1.σ⁻¹ y.1.2)) =
        (g.1.a y.1.1 + 2 * g.1.a y.1.2) + (h.1.a (g.1.σ⁻¹ y.1.1) + 2 * h.1.a (g.1.σ⁻¹ y.1.2)) := by
      ring
    rw [hadd, wPow_add]
    ring

private noncomputable def W : FDRep ℂ H := FDRep.of Wrep

private lemma finrank_W : Module.finrank ℂ W = 6 := by
  change Module.finrank ℂ (Pairs3 → ℂ) = 6
  rw [Module.finrank_pi, card_Pairs3]

private lemma W_trivial_on_D (h : H) (hd : (h : GElem) ∈ D) : W.ρ h = 1 := by
  rw [D, Subgroup.mem_zpowers_iff] at hd
  rcases hd with ⟨k, hk⟩
  have hmod : x0 ^ k = x0 ^ (k % 4) := by
    have h1 := Int.emod_add_mul_ediv k 4
    conv_lhs => rw [← h1]
    rw [zpow_add, zpow_mul, show x0 ^ (4 : ℤ) = 1 from by exact_mod_cast x0_pow_four,
      one_zpow, mul_one]
  have hge2 : ∀ i : Fin 5, 2 ≤ i.val → (h.1.σ⁻¹ i) = i ∧ h.1.a i = 0 := by
    intro i hi
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rw [← hk, hmod]
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0, zpow_zero]; simp
    · rw [h1, zpow_one]; simp [x0, s01_inv, (s01_fix_iff i).mpr hi]
    · rw [h2, show x0 ^ (2 : ℤ) = x0 ^ (2 : ℕ) from rfl, x0_sq]; simp
    · have h3eq : x0 ^ (3 : ℤ) = x0 ^ (2 : ℕ) * x0 := by
        change x0 ^ (3 : ℕ) = x0 ^ (2 : ℕ) * x0
        rw [pow_succ]
      rw [h3, h3eq, x0_sq]
      simp [x0, s01_inv, (s01_fix_iff i).mpr hi]
  apply LinearMap.ext; intro v; funext y
  change Wlin h v y = v y
  simp only [Wlin, LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨hσ1, ha1⟩ := hge2 y.1.1 y.2.2.1
  obtain ⟨hσ2, ha2⟩ := hge2 y.1.2 y.2.2.2
  simp [ha1, ha2, wPow_zero, hσ1, hσ2]

/-! ### 5. Simplicity of `V` and `W` -/

private lemma trace_eq_sum_single {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    LinearMap.trace ℂ (ι → ℂ) f = ∑ y : ι, f (Pi.single y 1) y := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) f, Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Matrix.diag]

private lemma perm_apply_inv (σ : Equiv.Perm (Fin 5)) (a : Fin 5) : σ (σ⁻¹ a) = a := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply (σ : Equiv.Perm (Fin 5)) (a : Fin 5) : σ⁻¹ (σ a) = a := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_eq_iff (σ : Equiv.Perm (Fin 5)) (a b : Fin 5) :
    σ⁻¹ a = b ↔ σ b = a := by
  constructor
  · intro h; rw [← h, perm_apply_inv]
  · intro h; rw [← h, perm_inv_apply]

private lemma V_character_eq (g : GElem) :
    V.character g = ∑ y : Pairs5,
      if g.σ y.1.1 = y.1.1 ∧ g.σ y.1.2 = y.1.2 then
        iPow g.c * wPow (g.a y.1.1 + 2 * g.a y.1.2)
      else 0 := by
  change LinearMap.trace ℂ (Pairs5 → ℂ) (Vlin g) = _
  rw [trace_eq_sum_single]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  let y' : Pairs5 := ⟨(g.σ⁻¹ y.1.1, g.σ⁻¹ y.1.2), fun h => y.2 (g.σ⁻¹.injective h)⟩
  have hiff : y' = y ↔ g.σ y.1.1 = y.1.1 ∧ g.σ y.1.2 = y.1.2 := by
    constructor
    · intro h
      have h1 : g.σ⁻¹ y.1.1 = y.1.1 := congrArg (fun z : Pairs5 => z.1.1) h
      have h2 : g.σ⁻¹ y.1.2 = y.1.2 := congrArg (fun z : Pairs5 => z.1.2) h
      exact ⟨(perm_inv_apply_eq_iff g.σ _ _).mp h1, (perm_inv_apply_eq_iff g.σ _ _).mp h2⟩
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      exact Prod.ext ((perm_inv_apply_eq_iff g.σ _ _).mpr h1) ((perm_inv_apply_eq_iff g.σ _ _).mpr h2)
  change iPow g.c * wPow (g.a y.1.1 + 2 * g.a y.1.2) * (if y' = y then 1 else 0) = _
  by_cases hc : g.σ y.1.1 = y.1.1 ∧ g.σ y.1.2 = y.1.2
  · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]

private lemma W_character_eq (h : H) :
    W.character h = ∑ y : Pairs3,
      if h.1.σ y.1.1 = y.1.1 ∧ h.1.σ y.1.2 = y.1.2 then
        wPow (h.1.a y.1.1 + 2 * h.1.a y.1.2)
      else 0 := by
  change LinearMap.trace ℂ (Pairs3 → ℂ) (Wlin h) = _
  rw [trace_eq_sum_single]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Wlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  let y' : Pairs3 := ⟨(h.1.σ⁻¹ y.1.1, h.1.σ⁻¹ y.1.2),
    ⟨fun heq => y.2.1 (h.1.σ⁻¹.injective heq),
     (comm_s01_preserves_ge2 (comm_s01_inv ((mem_H_iff h.1).mp h.2).2) y.1.1).mpr y.2.2.1,
     (comm_s01_preserves_ge2 (comm_s01_inv ((mem_H_iff h.1).mp h.2).2) y.1.2).mpr y.2.2.2⟩⟩
  have hiff : y' = y ↔ h.1.σ y.1.1 = y.1.1 ∧ h.1.σ y.1.2 = y.1.2 := by
    constructor
    · intro heq
      have h1 : h.1.σ⁻¹ y.1.1 = y.1.1 := congrArg (fun z : Pairs3 => z.1.1) heq
      have h2 : h.1.σ⁻¹ y.1.2 = y.1.2 := congrArg (fun z : Pairs3 => z.1.2) heq
      exact ⟨(perm_inv_apply_eq_iff h.1.σ _ _).mp h1, (perm_inv_apply_eq_iff h.1.σ _ _).mp h2⟩
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      exact Prod.ext ((perm_inv_apply_eq_iff h.1.σ _ _).mpr h1) ((perm_inv_apply_eq_iff h.1.σ _ _).mpr h2)
  change wPow (h.1.a y.1.1 + 2 * h.1.a y.1.2) * (if y' = y then 1 else 0) = _
  by_cases hc : h.1.σ y.1.1 = y.1.1 ∧ h.1.σ y.1.2 = y.1.2
  · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]

private lemma V_character_one : V.character 1 = (20 : ℂ) := by
  rw [V_character_eq]
  have h1 : ∀ y : Pairs5,
      (if (1 : GElem).σ y.1.1 = y.1.1 ∧ (1 : GElem).σ y.1.2 = y.1.2 then
        iPow (1 : GElem).c * wPow ((1 : GElem).a y.1.1 + 2 * (1 : GElem).a y.1.2) else 0) = 1 := by
    intro y; simp [iPow_zero, wPow_zero]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, card_Pairs5]
  norm_num

private lemma W_character_one : W.character 1 = (6 : ℂ) := by
  rw [W_character_eq]
  have h1 : ∀ y : Pairs3,
      (if (1 : H).1.σ y.1.1 = y.1.1 ∧ (1 : H).1.σ y.1.2 = y.1.2 then
        wPow ((1 : H).1.a y.1.1 + 2 * (1 : H).1.a y.1.2) else 0) = 1 := by
    intro y; simp [wPow_zero]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, card_Pairs3]
  norm_num

private lemma simple_of_subspace_criterion {G : Type} [Group G] {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Representation ℂ G (ι → ℂ))
    (hsub : ∀ (U : Submodule ℂ (ι → ℂ)),
      (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U ≠ ⊥ → U = ⊤) :
    Simple (FDRep.of ρ) := by
  refine Simple.mk fun {Y} f hf => ?_
  constructor
  · intro hiso hf0
    have hcomp : inv f ≫ f = 0 := by
      have h : inv f ≫ f = inv f ≫ 0 := congrArg (inv f ≫ ·) hf0
      rwa [Limits.comp_zero] at h
    have hid : (𝟙 (FDRep.of ρ) : FDRep.of ρ ⟶ FDRep.of ρ) = 0 := by
      rw [← IsIso.inv_hom_id f, hcomp]
    have h0 : (Pi.single (Classical.arbitrary ι) (1 : ℂ) : ι → ℂ) = 0 := by
      have := congrArg (fun m : FDRep.of ρ ⟶ FDRep.of ρ =>
        m.hom.hom.hom (Pi.single (Classical.arbitrary ι) 1)) hid
      simp at this
    have h1 := congrArg (fun v : ι → ℂ => v (Classical.arbitrary ι)) h0
    simp at h1
  · intro hf0
    let flin : Y →ₗ[ℂ] (ι → ℂ) := f.hom.hom.hom
    have hflin_comm : ∀ g : G, ∀ y : Y, flin (Y.ρ g y) = ρ g (flin y) := by
      intro g y
      exact congrArg (fun m => m.hom.hom y) (f.comm g)
    have hinj : Function.Injective flin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      let K : Submodule ℂ Y := LinearMap.ker flin
      have hK_inv : ∀ g : G, ∀ v ∈ K, Y.ρ g v ∈ K := by
        intro g v hv
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hflin_comm, hv, map_zero]
      let Krep : Representation ℂ G K :=
        { toFun := fun g =>
            { toFun := fun v => ⟨Y.ρ g v.1, hK_inv g v.1 v.2⟩
              map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
              map_smul' := fun r v => Subtype.ext (map_smul _ r v.1) }
          map_one' := by
            apply LinearMap.ext; intro v; apply Subtype.ext
            exact congrArg (fun m => m v.1) Y.ρ.map_one
          map_mul' := fun g h => by
            apply LinearMap.ext; intro v; apply Subtype.ext
            exact congrArg (fun m => m v.1) (Y.ρ.map_mul g h) }
      let i : FDRep.of Krep ⟶ Y :=
        { hom := FGModuleCat.ofHom K.subtype
          comm := fun g => by
            apply InducedCategory.hom_ext
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro v
            rfl }
      have hif : i ≫ f = 0 := by
        apply Action.Hom.ext
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        exact v.2
      have hi0 : i = 0 := (cancel_mono f).mp (by rw [hif, Limits.zero_comp])
      exact congrArg (fun m : FDRep.of Krep ⟶ Y => m.hom.hom.hom ⟨y, hy⟩) hi0
    have hrange_ne : LinearMap.range flin ≠ ⊥ := by
      intro hbot
      apply hf0
      apply Action.Hom.ext
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      have hy : flin y ∈ (⊥ : Submodule ℂ (ι → ℂ)) := hbot ▸ LinearMap.mem_range_self flin y
      exact (Submodule.mem_bot ℂ).mp hy
    have hrange_inv : ∀ g : G, ∀ v ∈ LinearMap.range flin, ρ g v ∈ LinearMap.range flin := by
      rintro g _ ⟨y, rfl⟩
      exact ⟨Y.ρ g y, hflin_comm g y⟩
    have hsurj : Function.Surjective flin := by
      rw [← LinearMap.range_eq_top]
      exact hsub _ hrange_inv hrange_ne
    let e : Y ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.ofBijective flin ⟨hinj, hsurj⟩
    let finv : FDRep.of ρ ⟶ Y :=
      { hom := FGModuleCat.ofHom e.symm.toLinearMap
        comm := fun g => by
          apply InducedCategory.hom_ext
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro v
          apply hinj
          change flin (e.symm (ρ g v)) = flin (Y.ρ g (e.symm v))
          have he1 : flin (e.symm (ρ g v)) = ρ g v := e.apply_symm_apply (ρ g v)
          have he2 : flin (e.symm v) = v := e.apply_symm_apply v
          rw [he1, hflin_comm, he2] }
    refine ⟨⟨finv, ?_, ?_⟩⟩
    · apply Action.Hom.ext; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
      apply LinearMap.ext; intro y
      exact e.symm_apply_apply y
    · apply Action.Hom.ext; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
      apply LinearMap.ext; intro v
      exact e.apply_symm_apply v

private def diagElem (k : Fin 5) (m : ZMod 3) : GElem where
  a := Pi.single k m
  σ := 1
  c := 0
  parity := by simp [signOfZMod4_zero]

private lemma diagElem_mem_H {k : Fin 5} (hk : 2 ≤ k.val) (m : ZMod 3) :
    diagElem k m ∈ H := by
  rw [mem_H_iff]
  refine ⟨?_, by simp [diagElem]⟩
  have h0 : (0 : Fin 5) ≠ k := by intro h; rw [← h] at hk; simp at hk
  have h1 : (1 : Fin 5) ≠ k := by intro h; rw [← h] at hk; simp at hk
  simp [diagElem, h0, h1]

private lemma proj_first_coeff (k a b : Fin 5) (hab : a ≠ b) :
    ((1 : ℂ) + ω ^ 2 * wPow ((Pi.single k (1 : ZMod 3) : Fin 5 → ZMod 3) a +
        2 * (Pi.single k (1 : ZMod 3) : Fin 5 → ZMod 3) b) +
      ω * wPow ((Pi.single k (2 : ZMod 3) : Fin 5 → ZMod 3) a +
        2 * (Pi.single k (2 : ZMod 3) : Fin 5 → ZMod 3) b)) =
    if a = k then 3 else 0 := by
  by_cases ha : a = k
  · subst ha
    have hb : b ≠ a := hab.symm
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb, mul_zero, add_zero, ↓reduceIte, wPow]
    rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl]
    calc 1 + ω ^ 2 * ω ^ 1 + ω * ω ^ 2 = 1 + ω ^ 3 + ω ^ 3 := by ring
      _ = 3 := by rw [ω_cube]; ring
  · by_cases hb : b = k
    · subst hb
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha, zero_add, ha, ↓reduceIte, wPow]
      rw [show (2 * (1 : ZMod 3)).val = 2 from rfl, show (2 * (2 : ZMod 3)).val = 1 from rfl]
      calc 1 + ω ^ 2 * ω ^ 2 + ω * ω ^ 1 = 1 + ω * ω ^ 3 + ω ^ 2 := by ring
        _ = ω ^ 2 + ω + 1 := by rw [ω_cube]; ring
        _ = 0 := ω_sq_add_ω_add_one
    · simp only [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, mul_zero, add_zero, ha, ↓reduceIte,
        wPow_zero, mul_one]
      linear_combination ω_sq_add_ω_add_one

private lemma proj_second_coeff (k a b : Fin 5) (hab : a ≠ b) :
    ((1 : ℂ) + ω * wPow ((Pi.single k (1 : ZMod 3) : Fin 5 → ZMod 3) a +
        2 * (Pi.single k (1 : ZMod 3) : Fin 5 → ZMod 3) b) +
      ω ^ 2 * wPow ((Pi.single k (2 : ZMod 3) : Fin 5 → ZMod 3) a +
        2 * (Pi.single k (2 : ZMod 3) : Fin 5 → ZMod 3) b)) =
    if b = k then 3 else 0 := by
  by_cases hb : b = k
  · subst hb
    have ha : a ≠ b := hab
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha, zero_add, ↓reduceIte, wPow]
    rw [show (2 * (1 : ZMod 3)).val = 2 from rfl, show (2 * (2 : ZMod 3)).val = 1 from rfl]
    calc 1 + ω * ω ^ 2 + ω ^ 2 * ω ^ 1 = 1 + ω ^ 3 + ω ^ 3 := by ring
      _ = 3 := by rw [ω_cube]; ring
  · by_cases ha : a = k
    · subst ha
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb, mul_zero, add_zero, hb, ↓reduceIte, wPow]
      rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl]
      calc 1 + ω * ω ^ 1 + ω ^ 2 * ω ^ 2 = 1 + ω ^ 2 + ω * ω ^ 3 := by ring
        _ = ω ^ 2 + ω + 1 := by rw [ω_cube]; ring
        _ = 0 := ω_sq_add_ω_add_one
    · simp only [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, mul_zero, add_zero, hb, ↓reduceIte,
        wPow_zero, mul_one]
      linear_combination ω_sq_add_ω_add_one

private lemma exists_perm_map_pair5 (p q : Pairs5) :
    ∃ π : Equiv.Perm (Fin 5), π p.1.1 = q.1.1 ∧ π p.1.2 = q.1.2 := by
  let π1 : Equiv.Perm (Fin 5) := Equiv.swap p.1.1 q.1.1
  let b : Fin 5 := π1 p.1.2
  have hb : b ≠ q.1.1 := by
    intro h
    have : π1 p.1.2 = π1 p.1.1 := by
      change b = π1 p.1.1
      rw [h]
      simp [π1]
    exact p.2 (π1.injective this).symm
  let π2 : Equiv.Perm (Fin 5) := Equiv.swap b q.1.2
  refine ⟨π2 * π1, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, π1, Equiv.swap_apply_left, π2]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm q.2
  · simp only [Equiv.Perm.mul_apply]
    change π2 b = q.1.2
    simp [π2]

private lemma swap_comm_s01_of_ge2 {a b : Fin 5} (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) :
    Equiv.swap a b * s01 = s01 * Equiv.swap a b := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have ha1 : a ≠ 1 := by intro h; rw [h] at ha; simp at ha
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have hb1 : b ≠ 1 := by intro h; rw [h] at hb; simp at hb
  by_cases hi0 : i = 0
  · subst hi0
    rw [show s01 0 = 1 by decide, Equiv.swap_apply_of_ne_of_ne ha1.symm hb1.symm,
      Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm, show s01 0 = 1 by decide]
  · by_cases hi1 : i = 1
    · subst hi1
      rw [show s01 1 = 0 by decide, Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm,
        Equiv.swap_apply_of_ne_of_ne ha1.symm hb1.symm, show s01 1 = 0 by decide]
    · have hi2 : 2 ≤ i.val := by omega
      have hsi : s01 i = i := (s01_fix_iff i).mpr hi2
      have hge : 2 ≤ (Equiv.swap a b i).val := by
        by_cases hia : i = a
        · subst hia; simpa using hb
        · by_cases hib : i = b
          · subst hib; simpa using ha
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hi2
      rw [hsi, (s01_fix_iff _).mpr hge]

private lemma exists_perm_map_pair3 (p q : Pairs3) :
    ∃ π : Equiv.Perm (Fin 5), π * s01 = s01 * π ∧ π p.1.1 = q.1.1 ∧ π p.1.2 = q.1.2 := by
  let π1 : Equiv.Perm (Fin 5) := Equiv.swap p.1.1 q.1.1
  have hπ1c : π1 * s01 = s01 * π1 := swap_comm_s01_of_ge2 p.2.2.1 q.2.2.1
  let b : Fin 5 := π1 p.1.2
  have hb_ge2 : 2 ≤ b.val := (comm_s01_preserves_ge2 hπ1c p.1.2).mpr p.2.2.2
  have hb : b ≠ q.1.1 := by
    intro h
    have : π1 p.1.2 = π1 p.1.1 := by
      change b = π1 p.1.1
      rw [h]
      simp [π1]
    exact p.2.1 (π1.injective this).symm
  let π2 : Equiv.Perm (Fin 5) := Equiv.swap b q.1.2
  have hπ2c : π2 * s01 = s01 * π2 := swap_comm_s01_of_ge2 hb_ge2 q.2.2.2
  refine ⟨π2 * π1, ?_, ?_, ?_⟩
  · calc (π2 * π1) * s01 = π2 * (π1 * s01) := by rw [mul_assoc]
      _ = π2 * (s01 * π1) := by rw [hπ1c]
      _ = (π2 * s01) * π1 := by rw [← mul_assoc]
      _ = (s01 * π2) * π1 := by rw [hπ2c]
      _ = s01 * (π2 * π1) := by rw [mul_assoc]
  · simp only [Equiv.Perm.mul_apply, π1, Equiv.swap_apply_left, π2]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm q.2.1
  · simp only [Equiv.Perm.mul_apply]
    change π2 b = q.1.2
    simp [π2]

private def permLift (π : Equiv.Perm (Fin 5)) : GElem where
  a := 0
  σ := π
  c := cOfParity (Equiv.Perm.sign π) false
  parity := (signOfZMod4_cOfParity _ _).symm

private lemma simple_V : Simple V := by
  apply simple_of_subspace_criterion Vrep
  intro U hU hne
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ p : Pairs5, v p ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨p0, hp0⟩ := hex
  let v1 := v + ω ^ 2 • Vrep (diagElem p0.1.1 1) v + ω • Vrep (diagElem p0.1.1 2) v
  have hv1U : v1 ∈ U := U.add_mem (U.add_mem hvU (U.smul_mem _ (hU _ v hvU))) (U.smul_mem _ (hU _ v hvU))
  let v2 := v1 + ω • Vrep (diagElem p0.1.2 1) v1 + ω ^ 2 • Vrep (diagElem p0.1.2 2) v1
  have hv2U : v2 ∈ U := U.add_mem (U.add_mem hv1U (U.smul_mem _ (hU _ v1 hv1U))) (U.smul_mem _ (hU _ v1 hv1U))
  have hv2_eq : v2 = (9 * v p0) • Pi.single p0 1 := by
    funext y
    have hv1y : v1 y = (if y.1.1 = p0.1.1 then (3 : ℂ) else 0) * v y := by
      have h1 := proj_first_coeff p0.1.1 y.1.1 y.1.2 y.2
      simp only [v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Vrep, Vlin,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, diagElem,
        iPow_zero, one_mul, inv_one, Equiv.Perm.one_apply]
      rw [← h1]
      ring
    have hv2y : v2 y = (if y.1.2 = p0.1.2 then (3 : ℂ) else 0) * v1 y := by
      have h2 := proj_second_coeff p0.1.2 y.1.1 y.1.2 y.2
      simp only [v2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Vrep, Vlin,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, diagElem,
        iPow_zero, one_mul, inv_one, Equiv.Perm.one_apply]
      rw [← h2]
      ring
    rw [hv2y, hv1y, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hy : y = p0
    · subst hy; simp; ring
    · have hne' : ¬ (y.1.1 = p0.1.1 ∧ y.1.2 = p0.1.2) := by
        rintro ⟨h1, h2⟩
        exact hy (Subtype.ext (Prod.ext h1 h2))
      by_cases h1 : y.1.1 = p0.1.1
      · have h2 : y.1.2 ≠ p0.1.2 := fun h2 => hne' ⟨h1, h2⟩
        simp [hy, h1, h2]
      · simp [hy, h1]
  have hsingle0 : Pi.single p0 (1 : ℂ) ∈ U := by
    rw [hv2_eq] at hv2U
    have h9 : (9 * v p0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp0
    have hmem := U.smul_mem (9 * v p0)⁻¹ hv2U
    rwa [smul_smul, inv_mul_cancel₀ h9, one_smul] at hmem
  have hall : ∀ q : Pairs5, Pi.single q (1 : ℂ) ∈ U := by
    intro q
    obtain ⟨π, hπ1, hπ2⟩ := exists_perm_map_pair5 p0 q
    let g := permLift π
    have hgU := hU g _ hsingle0
    have hact : Vrep g (Pi.single p0 1) = iPow g.c • Pi.single q 1 := by
      funext y
      simp only [Vrep, Vlin, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        g, permLift, Pi.zero_apply, mul_zero, add_zero, wPow_zero, mul_one,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      let y' : Pairs5 := ⟨(π⁻¹ y.1.1, π⁻¹ y.1.2), fun h => y.2 (π⁻¹.injective h)⟩
      have hiff : y' = p0 ↔ y = q := by
        constructor
        · intro heq
          have h1 : π⁻¹ y.1.1 = p0.1.1 := congrArg (fun z : Pairs5 => z.1.1) heq
          have h2 : π⁻¹ y.1.2 = p0.1.2 := congrArg (fun z : Pairs5 => z.1.2) heq
          apply Subtype.ext
          exact Prod.ext (by rw [← hπ1, (perm_inv_apply_eq_iff π _ _).mp h1])
            (by rw [← hπ2, (perm_inv_apply_eq_iff π _ _).mp h2])
        · rintro rfl
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change π⁻¹ y.1.1 = p0.1.1
            rw [← hπ1, perm_inv_apply]
          · change π⁻¹ y.1.2 = p0.1.2
            rw [← hπ2, perm_inv_apply]
      change iPow _ * (if y' = p0 then 1 else 0) = iPow _ * (if y = q then 1 else 0)
      by_cases hy : y = q
      · rw [if_pos (hiff.mpr hy), if_pos hy]
      · rw [if_neg (mt hiff.mp hy), if_neg hy]
    rw [hact] at hgU
    have hi_ne : iPow g.c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hmem := U.smul_mem (iPow g.c)⁻¹ hgU
    rwa [smul_smul, inv_mul_cancel₀ hi_ne, one_smul] at hmem
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ q : Pairs5, w q • Pi.single q 1 := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact U.sum_mem fun q _ => U.smul_mem (w q) (hall q)

private lemma simple_W : Simple W := by
  apply simple_of_subspace_criterion Wrep
  intro U hU hne
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ p : Pairs3, v p ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨p0, hp0⟩ := hex
  let d1_1 : H := ⟨diagElem p0.1.1 1, diagElem_mem_H p0.2.2.1 1⟩
  let d1_2 : H := ⟨diagElem p0.1.1 2, diagElem_mem_H p0.2.2.1 2⟩
  let d2_1 : H := ⟨diagElem p0.1.2 1, diagElem_mem_H p0.2.2.2 1⟩
  let d2_2 : H := ⟨diagElem p0.1.2 2, diagElem_mem_H p0.2.2.2 2⟩
  let v1 := v + ω ^ 2 • Wrep d1_1 v + ω • Wrep d1_2 v
  have hv1U : v1 ∈ U := U.add_mem (U.add_mem hvU (U.smul_mem _ (hU _ v hvU))) (U.smul_mem _ (hU _ v hvU))
  let v2 := v1 + ω • Wrep d2_1 v1 + ω ^ 2 • Wrep d2_2 v1
  have hv2U : v2 ∈ U := U.add_mem (U.add_mem hv1U (U.smul_mem _ (hU _ v1 hv1U))) (U.smul_mem _ (hU _ v1 hv1U))
  have hv2_eq : v2 = (9 * v p0) • Pi.single p0 1 := by
    funext y
    have hv1y : v1 y = (if y.1.1 = p0.1.1 then (3 : ℂ) else 0) * v y := by
      have h1 := proj_first_coeff p0.1.1 y.1.1 y.1.2 y.2.1
      simp only [v1, d1_1, d1_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Wrep, Wlin,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, diagElem,
        inv_one, Equiv.Perm.one_apply]
      rw [← h1]
      ring
    have hv2y : v2 y = (if y.1.2 = p0.1.2 then (3 : ℂ) else 0) * v1 y := by
      have h2 := proj_second_coeff p0.1.2 y.1.1 y.1.2 y.2.1
      simp only [v2, d2_1, d2_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Wrep, Wlin,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, diagElem,
        inv_one, Equiv.Perm.one_apply]
      rw [← h2]
      ring
    rw [hv2y, hv1y, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hy : y = p0
    · subst hy; simp; ring
    · have hne' : ¬ (y.1.1 = p0.1.1 ∧ y.1.2 = p0.1.2) := by
        rintro ⟨h1, h2⟩
        exact hy (Subtype.ext (Prod.ext h1 h2))
      by_cases h1 : y.1.1 = p0.1.1
      · have h2 : y.1.2 ≠ p0.1.2 := fun h2 => hne' ⟨h1, h2⟩
        simp [hy, h1, h2]
      · simp [hy, h1]
  have hsingle0 : Pi.single p0 (1 : ℂ) ∈ U := by
    rw [hv2_eq] at hv2U
    have h9 : (9 * v p0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp0
    have hmem := U.smul_mem (9 * v p0)⁻¹ hv2U
    rwa [smul_smul, inv_mul_cancel₀ h9, one_smul] at hmem
  have hall : ∀ q : Pairs3, Pi.single q (1 : ℂ) ∈ U := by
    intro q
    obtain ⟨π, hπc, hπ1, hπ2⟩ := exists_perm_map_pair3 p0 q
    let g : H := ⟨permLift π, (mem_H_iff _).mpr ⟨rfl, hπc⟩⟩
    have hgU := hU g _ hsingle0
    have hact : Wrep g (Pi.single p0 1) = Pi.single q 1 := by
      funext y
      simp only [Wrep, Wlin, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        g, permLift, Pi.zero_apply, mul_zero, add_zero, wPow_zero, one_mul, Pi.single_apply]
      let y' : Pairs3 := ⟨(π⁻¹ y.1.1, π⁻¹ y.1.2),
        ⟨fun heq => y.2.1 (π⁻¹.injective heq),
         (comm_s01_preserves_ge2 (comm_s01_inv hπc) y.1.1).mpr y.2.2.1,
         (comm_s01_preserves_ge2 (comm_s01_inv hπc) y.1.2).mpr y.2.2.2⟩⟩
      have hiff : y' = p0 ↔ y = q := by
        constructor
        · intro heq
          have h1 : π⁻¹ y.1.1 = p0.1.1 := congrArg (fun z : Pairs3 => z.1.1) heq
          have h2 : π⁻¹ y.1.2 = p0.1.2 := congrArg (fun z : Pairs3 => z.1.2) heq
          apply Subtype.ext
          exact Prod.ext (by rw [← hπ1, (perm_inv_apply_eq_iff π _ _).mp h1])
            (by rw [← hπ2, (perm_inv_apply_eq_iff π _ _).mp h2])
        · rintro rfl
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change π⁻¹ y.1.1 = p0.1.1
            rw [← hπ1, perm_inv_apply]
          · change π⁻¹ y.1.2 = p0.1.2
            rw [← hπ2, perm_inv_apply]
      change (if y' = p0 then (1 : ℂ) else 0) = if y = q then 1 else 0
      by_cases hy : y = q
      · rw [if_pos (hiff.mpr hy), if_pos hy]
      · rw [if_neg (mt hiff.mp hy), if_neg hy]
    rw [hact] at hgU
    exact hgU
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ q : Pairs3, w q • Pi.single q 1 := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact U.sum_mem fun q _ => U.smul_mem (w q) (hall q)

/-! ### 6. Central character congruence `InInducedBlock P H W V` -/

private lemma isConj_c_eq {g x : GElem} (h : IsConj g x) : x.c = g.c := by
  rw [isConj_iff] at h
  rcases h with ⟨u, hu⟩
  have hc := congrArg GElem.c hu
  simp only [GElem.mul_c, GElem.inv_c] at hc
  rw [← hc]
  abel

private lemma conj_inv_permLift_a (π : Equiv.Perm (Fin 5)) (x : GElem) (i : Fin 5) :
    ((permLift π)⁻¹ * x * permLift π).a i = x.a (π i) := by
  simp [permLift]

private lemma conj_inv_permLift_σ (π : Equiv.Perm (Fin 5)) (x : GElem) (i : Fin 5) :
    ((permLift π)⁻¹ * x * permLift π).σ i = π⁻¹ (x.σ (π i)) := by
  simp [permLift, Equiv.Perm.mul_apply]

private def p34_5 : Pairs5 := ⟨(3, 4), by decide⟩
private def p34_3 : Pairs3 := ⟨(3, 4), by decide⟩

private lemma exists_perm_from_34_5 (p : Pairs5) :
    ∃ π : Equiv.Perm (Fin 5), π 3 = p.1.1 ∧ π 4 = p.1.2 :=
  exists_perm_map_pair5 p34_5 p

private lemma exists_perm_from_34_3 (p : Pairs3) :
    ∃ π : Equiv.Perm (Fin 5), π * s01 = s01 * π ∧ π 3 = p.1.1 ∧ π 4 = p.1.2 :=
  exists_perm_map_pair3 p34_3 p

private noncomputable def clG (g : GElem) : Finset GElem := by
  classical
  exact Finset.univ.filter (fun x : GElem => IsConj g x)

private lemma mem_clG (g x : GElem) : x ∈ clG g ↔ IsConj g x := by
  classical
  simp [clG]

private noncomputable def clH (g : GElem) : Finset H := by
  classical
  exact Finset.univ.filter (fun h : H => IsConj g (h : GElem))

private lemma mem_clH (g : GElem) (h : H) : h ∈ clH g ↔ IsConj g (h : GElem) := by
  classical
  simp [clH]

private lemma omegaG_eq (g : GElem) :
    OMA.S_mo_490165.omegaG V g =
      iPow g.c * ∑ x ∈ (clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4),
        wPow (x.a 3 + 2 * x.a 4) := by
  unfold OMA.S_mo_490165.omegaG
  rw [V_character_one]
  have hcl_sum : ∀ (d : DecidablePred (fun x : GElem => IsConj g x)),
      ∑ x ∈ @Finset.filter _ (fun x : GElem => IsConj g x) d Finset.univ, V.character x =
      ∑ x ∈ clG g, V.character x := by
    intro d
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp [mem_clG]
  have hsum : ∑ x ∈ clG g, V.character x =
      (20 : ℂ) * (iPow g.c * ∑ x ∈ (clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4),
        wPow (x.a 3 + 2 * x.a 4)) := by
    calc ∑ x ∈ clG g, V.character x
        = ∑ x ∈ clG g, ∑ p : Pairs5,
            if x.σ p.1.1 = p.1.1 ∧ x.σ p.1.2 = p.1.2 then
              iPow x.c * wPow (x.a p.1.1 + 2 * x.a p.1.2)
            else 0 := Finset.sum_congr rfl fun x _ => V_character_eq x
      _ = ∑ p : Pairs5, ∑ x ∈ clG g,
            if x.σ p.1.1 = p.1.1 ∧ x.σ p.1.2 = p.1.2 then
              iPow x.c * wPow (x.a p.1.1 + 2 * x.a p.1.2)
            else 0 := Finset.sum_comm
      _ = ∑ _p : Pairs5, (iPow g.c * ∑ x ∈ (clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4),
            wPow (x.a 3 + 2 * x.a 4)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          obtain ⟨π, hπ1, hπ2⟩ := exists_perm_from_34_5 p
          let u := permLift π
          have hbij : ∑ x ∈ clG g,
              (if x.σ p.1.1 = p.1.1 ∧ x.σ p.1.2 = p.1.2 then
                iPow x.c * wPow (x.a p.1.1 + 2 * x.a p.1.2) else 0) =
              ∑ x ∈ clG g,
              (if x.σ 3 = 3 ∧ x.σ 4 = 4 then
                iPow g.c * wPow (x.a 3 + 2 * x.a 4) else 0) := by
            refine Finset.sum_bij (fun x _ => u⁻¹ * x * u) ?_ ?_ ?_ ?_
            · intro x hx
              rw [mem_clG] at hx ⊢
              exact hx.trans (isConj_iff.mpr ⟨u⁻¹, by group⟩)
            · intro x _ y _ hxy
              have : u * (u⁻¹ * x * u) * u⁻¹ = u * (u⁻¹ * y * u) * u⁻¹ := by rw [hxy]
              simpa [mul_assoc] using this
            · intro y hy
              refine ⟨u * y * u⁻¹, ?_, by group⟩
              rw [mem_clG] at hy ⊢
              exact hy.trans (isConj_iff.mpr ⟨u, rfl⟩)
            · intro x hx
              have hxc : x.c = g.c := isConj_c_eq ((mem_clG g x).mp hx)
              have hfix : (u⁻¹ * x * u).σ 3 = 3 ∧ (u⁻¹ * x * u).σ 4 = 4 ↔
                  x.σ p.1.1 = p.1.1 ∧ x.σ p.1.2 = p.1.2 := by
                have h3 : (u⁻¹ * x * u).σ 3 = 3 ↔ x.σ p.1.1 = p.1.1 := by
                  rw [conj_inv_permLift_σ, hπ1, perm_inv_apply_eq_iff, hπ1, eq_comm]
                have h4 : (u⁻¹ * x * u).σ 4 = 4 ↔ x.σ p.1.2 = p.1.2 := by
                  rw [conj_inv_permLift_σ, hπ2, perm_inv_apply_eq_iff, hπ2, eq_comm]
                exact and_congr h3 h4
              have ha3 : (u⁻¹ * x * u).a 3 = x.a p.1.1 := by
                rw [conj_inv_permLift_a, hπ1]
              have ha4 : (u⁻¹ * x * u).a 4 = x.a p.1.2 := by
                rw [conj_inv_permLift_a, hπ2]
              rw [hxc, ha3, ha4]
              by_cases hc : x.σ p.1.1 = p.1.1 ∧ x.σ p.1.2 = p.1.2
              · rw [if_pos hc, if_pos (hfix.mpr hc)]
              · rw [if_neg hc, if_neg (mt hfix.mp hc)]
          rw [hbij, ← Finset.sum_filter, ← Finset.mul_sum]
      _ = (20 : ℂ) * (iPow g.c * ∑ x ∈ (clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4),
            wPow (x.a 3 + 2 * x.a 4)) := by
          rw [Finset.sum_const, Finset.card_univ, card_Pairs5, nsmul_eq_mul]
          norm_num
  rw [hcl_sum _, hsum, mul_div_cancel_left₀ _ (by norm_num : (20 : ℂ) ≠ 0)]

private lemma omegaH_eq (g : GElem) :
    OMA.S_mo_490165.omegaH H W g =
      ∑ x ∈ ((clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4)).filter
          (fun x : GElem => x ∈ H),
        wPow (x.a 3 + 2 * x.a 4) := by
  unfold OMA.S_mo_490165.omegaH
  rw [W_character_one]
  have hclH_sum : ∀ (ft : Fintype H) (d : DecidablePred (fun h : H => IsConj g (h : GElem))),
      ∑ h ∈ @Finset.filter _ (fun h : H => IsConj g (h : GElem)) d (@Finset.univ H ft),
        W.character h =
      ∑ h ∈ clH g, W.character h := by
    intro ft d
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp [mem_clH]
  have hsum : ∑ h ∈ clH g, W.character h =
      (6 : ℂ) * ∑ h ∈ (clH g).filter (fun h : H => h.1.σ 3 = 3 ∧ h.1.σ 4 = 4),
        wPow (h.1.a 3 + 2 * h.1.a 4) := by
    calc ∑ h ∈ clH g, W.character h
        = ∑ h ∈ clH g, ∑ p : Pairs3,
            if h.1.σ p.1.1 = p.1.1 ∧ h.1.σ p.1.2 = p.1.2 then
              wPow (h.1.a p.1.1 + 2 * h.1.a p.1.2)
            else 0 := Finset.sum_congr rfl fun h _ => W_character_eq h
      _ = ∑ p : Pairs3, ∑ h ∈ clH g,
            if h.1.σ p.1.1 = p.1.1 ∧ h.1.σ p.1.2 = p.1.2 then
              wPow (h.1.a p.1.1 + 2 * h.1.a p.1.2)
            else 0 := Finset.sum_comm
      _ = ∑ _p : Pairs3, ∑ h ∈ (clH g).filter (fun h : H => h.1.σ 3 = 3 ∧ h.1.σ 4 = 4),
            wPow (h.1.a 3 + 2 * h.1.a 4) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          obtain ⟨π, hπc, hπ1, hπ2⟩ := exists_perm_from_34_3 p
          let u : H := ⟨permLift π, (mem_H_iff _).mpr ⟨rfl, hπc⟩⟩
          have hbij : ∑ h ∈ clH g,
              (if h.1.σ p.1.1 = p.1.1 ∧ h.1.σ p.1.2 = p.1.2 then
                wPow (h.1.a p.1.1 + 2 * h.1.a p.1.2) else 0) =
              ∑ h ∈ clH g,
              (if h.1.σ 3 = 3 ∧ h.1.σ 4 = 4 then
                wPow (h.1.a 3 + 2 * h.1.a 4) else 0) := by
            refine Finset.sum_bij (fun h _ => u⁻¹ * h * u) ?_ ?_ ?_ ?_
            · intro h hh
              rw [mem_clH] at hh ⊢
              exact hh.trans (isConj_iff.mpr ⟨u.1⁻¹, by simp [mul_assoc]⟩)
            · intro h1 _ h2 _ heq
              have : u * (u⁻¹ * h1 * u) * u⁻¹ = u * (u⁻¹ * h2 * u) * u⁻¹ := by rw [heq]
              simpa [mul_assoc] using this
            · intro y hy
              refine ⟨u * y * u⁻¹, ?_, by group⟩
              rw [mem_clH] at hy ⊢
              exact hy.trans (isConj_iff.mpr ⟨u.1, by simp [mul_assoc]⟩)
            · intro h _
              have hcoe : (u⁻¹ * h * u : H).1 = (permLift π)⁻¹ * h.1 * permLift π := rfl
              have hfix : (u⁻¹ * h * u).1.σ 3 = 3 ∧ (u⁻¹ * h * u).1.σ 4 = 4 ↔
                  h.1.σ p.1.1 = p.1.1 ∧ h.1.σ p.1.2 = p.1.2 := by
                rw [hcoe]
                have h3 : ((permLift π)⁻¹ * h.1 * permLift π).σ 3 = 3 ↔ h.1.σ p.1.1 = p.1.1 := by
                  rw [conj_inv_permLift_σ, hπ1, perm_inv_apply_eq_iff, hπ1, eq_comm]
                have h4 : ((permLift π)⁻¹ * h.1 * permLift π).σ 4 = 4 ↔ h.1.σ p.1.2 = p.1.2 := by
                  rw [conj_inv_permLift_σ, hπ2, perm_inv_apply_eq_iff, hπ2, eq_comm]
                exact and_congr h3 h4
              have ha3 : (u⁻¹ * h * u).1.a 3 = h.1.a p.1.1 := by
                rw [hcoe, conj_inv_permLift_a, hπ1]
              have ha4 : (u⁻¹ * h * u).1.a 4 = h.1.a p.1.2 := by
                rw [hcoe, conj_inv_permLift_a, hπ2]
              rw [ha3, ha4]
              by_cases hc : h.1.σ p.1.1 = p.1.1 ∧ h.1.σ p.1.2 = p.1.2
              · rw [if_pos hc, if_pos (hfix.mpr hc)]
              · rw [if_neg hc, if_neg (mt hfix.mp hc)]
          rw [hbij, ← Finset.sum_filter]
      _ = (6 : ℂ) * ∑ h ∈ (clH g).filter (fun h : H => h.1.σ 3 = 3 ∧ h.1.σ 4 = 4),
            wPow (h.1.a 3 + 2 * h.1.a 4) := by
          rw [Finset.sum_const, Finset.card_univ, card_Pairs3, nsmul_eq_mul]
          norm_num
  rw [hclH_sum _ _, hsum, mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0)]
  refine Finset.sum_bij (fun h _ => h.1) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, mem_clH, mem_clG] at hh ⊢
    exact ⟨⟨hh.1, hh.2⟩, h.2⟩
  · intro h1 _ h2 _ heq
    exact Subtype.ext heq
  · intro x hx
    simp only [Finset.mem_filter, mem_clG] at hx
    refine ⟨⟨x, hx.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_clH]
    exact ⟨hx.1.1, hx.1.2⟩
  · intro _ _; rfl

private lemma sum_two_mul_of_fpf_invol {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (ι : α → α) (f : α → R)
    (hinvol : ∀ x ∈ s, ι (ι x) = x)
    (hmem : ∀ x ∈ s, ι x ∈ s)
    (hne : ∀ x ∈ s, ι x ≠ x)
    (hf : ∀ x ∈ s, f (ι x) = f x) :
    ∃ y : R, ∑ x ∈ s, f x = 2 * y := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s = ∅
    · subst hs; exact ⟨0, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hia : ι a ∈ s := hmem a ha
      have hia_ne : ι a ≠ a := hne a ha
      have hia_mem : ι a ∈ s.erase a := Finset.mem_erase.mpr ⟨hia_ne, hia⟩
      let s' := (s.erase a).erase (ι a)
      have hsub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro heq
          have : a ∈ s' := heq ▸ ha
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
      have hmem' : ∀ x ∈ s', ι x ∈ s' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro heq
          have : x = a := by rw [← hinvol x hx2.2, heq, hinvol a ha]
          exact hx2.1 this
        · intro heq
          have : x = ι a := by rw [← hinvol x hx2.2, heq]
          exact hx1.1 this
      obtain ⟨y', hy'⟩ := ih s' hsub
        (fun x hx => hinvol x (hsub.subset hx))
        hmem'
        (fun x hx => hne x (hsub.subset hx))
        (fun x hx => hf x (hsub.subset hx))
      refine ⟨f a + y', ?_⟩
      have hsum : ∑ x ∈ s, f x = f a + f (ι a) + ∑ x ∈ s', f x := by
        rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hia_mem, add_assoc]
      rw [hsum, hf a ha, hy']
      ring

private lemma conj_x0_a (x : GElem) (i : Fin 5) :
    (x0 * x * x0⁻¹).a i = x.a (s01 i) := by
  simp [x0, s01_inv]

private lemma conj_x0_σ (x : GElem) (i : Fin 5) :
    (x0 * x * x0⁻¹).σ i = s01 (x.σ (s01 i)) := by
  simp [x0, s01_inv, Equiv.Perm.mul_apply]

private lemma inInducedBlock_V {P : Ideal (integralClosure ℤ ℂ)}
    (hPmax : P.IsMaximal) (h2 : (2 : integralClosure ℤ ℂ) ∈ P) :
    OMA.S_mo_490165.InInducedBlock P H W V := by
  intro g
  rw [OMA.S_mo_490165.CongrModP, omegaG_eq, omegaH_eq]
  set SG := (clG g).filter (fun x : GElem => x.σ 3 = 3 ∧ x.σ 4 = 4)
  set SH := SG.filter (fun x : GElem => x ∈ H)
  set Sdiff := SG.filter (fun x : GElem => x ∉ H)
  let fAlg : GElem → integralClosure ℤ ℂ := fun x => wPowAlg (x.a 3 + 2 * x.a 4)
  let ι : GElem → GElem := fun x => x0 * x * x0⁻¹
  have hι_invol : ∀ x ∈ Sdiff, ι (ι x) = x := fun x _ => conj_x0_invol x
  have hι_mem : ∀ x ∈ Sdiff, ι x ∈ Sdiff := by
    intro x hx
    simp only [Sdiff, SG, Finset.mem_filter, mem_clG] at hx ⊢
    refine ⟨⟨hx.1.1.trans (isConj_iff.mpr ⟨x0, rfl⟩), ?_, ?_⟩, ?_⟩
    · have h3 : s01 3 = 3 := by decide
      rw [conj_x0_σ, h3, hx.1.2.1, h3]
    · have h4 : s01 4 = 4 := by decide
      rw [conj_x0_σ, h4, hx.1.2.2, h4]
    · intro hmem
      apply hx.2
      rw [mem_H_iff_comm_x0] at hmem ⊢
      have hmul : x0 * (x0 * x * x0⁻¹) * x0⁻¹ = (x0 * x * x0⁻¹) * x0 * x0⁻¹ := by
        rw [hmem]
      rw [conj_x0_invol] at hmul
      have h2' : x = x0 * x * x0⁻¹ := by simpa [mul_assoc] using hmul
      calc x0 * x = x0 * (x0 * x * x0⁻¹) := by rw [← h2']
        _ = (x0 * (x0 * x * x0⁻¹) * x0⁻¹) * x0 := by group
        _ = x * x0 := by rw [conj_x0_invol]
  have hι_ne : ∀ x ∈ Sdiff, ι x ≠ x := by
    intro x hx heq
    have hxnotH : x ∉ H := (Finset.mem_filter.mp hx).2
    apply hxnotH
    rw [mem_H_iff_comm_x0]
    have : (x0 * x * x0⁻¹) * x0 = x * x0 := congrArg (· * x0) heq
    simpa [mul_assoc] using this
  have hι_f : ∀ x ∈ Sdiff, fAlg (ι x) = fAlg x := by
    intro x _
    have h3 : (ι x).a 3 = x.a 3 := by rw [conj_x0_a, show s01 3 = 3 by decide]
    have h4 : (ι x).a 4 = x.a 4 := by rw [conj_x0_a, show s01 4 = 4 by decide]
    simp only [fAlg, h3, h4]
  obtain ⟨yDiff, hyDiff⟩ := sum_two_mul_of_fpf_invol Sdiff ι fAlg hι_invol hι_mem hι_ne hι_f
  let y : integralClosure ℤ ℂ := (iPowAlg g.c - 1) * (∑ x ∈ SG, fAlg x) + 2 * yDiff
  refine ⟨y, ?_, ?_⟩
  · exact P.add_mem (P.mul_mem_right _ (iPowAlg_sub_one_mem hPmax h2 g.c)) (P.mul_mem_right _ h2)
  · have hcoe_SG : ((∑ x ∈ SG, fAlg x : integralClosure ℤ ℂ) : ℂ) =
        ∑ x ∈ SG, wPow (x.a 3 + 2 * x.a 4) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => coe_wPowAlg _
    have hcoe_Sdiff : ((2 * yDiff : integralClosure ℤ ℂ) : ℂ) =
        ∑ x ∈ Sdiff, wPow (x.a 3 + 2 * x.a 4) := by
      rw [← hyDiff]
      push_cast
      refine Finset.sum_congr rfl fun x _ => coe_wPowAlg _
    have hcoe : (y : ℂ) = (iPow g.c - 1) * (∑ x ∈ SG, wPow (x.a 3 + 2 * x.a 4)) +
        (∑ x ∈ Sdiff, wPow (x.a 3 + 2 * x.a 4)) := by
      have hy_eq : (y : ℂ) = ((iPowAlg g.c - 1 : integralClosure ℤ ℂ) : ℂ) *
          ((∑ x ∈ SG, fAlg x : integralClosure ℤ ℂ) : ℂ) +
          ((2 * yDiff : integralClosure ℤ ℂ) : ℂ) := rfl
      have hi_eq : ((iPowAlg g.c - 1 : integralClosure ℤ ℂ) : ℂ) = iPow g.c - 1 := by
        push_cast
        rw [coe_iPowAlg]
      rw [hy_eq, hi_eq, hcoe_SG, hcoe_Sdiff]
    have hsplitC : (∑ x ∈ SG, wPow (x.a 3 + 2 * x.a 4)) =
        (∑ x ∈ SH, wPow (x.a 3 + 2 * x.a 4)) + (∑ x ∈ Sdiff, wPow (x.a 3 + 2 * x.a 4)) := by
      exact (Finset.sum_filter_add_sum_filter_not SG (fun x => x ∈ H) _).symm
    rw [hcoe, hsplitC]
    ring

/-! ### 7. Exceptionality of `V` on `x₀ ∈ D` -/

private lemma V_character_x0 : V.character x0 = 6 * Complex.I := by
  rw [V_character_eq]
  have h1 : ∀ y : Pairs5,
      (if x0.σ y.1.1 = y.1.1 ∧ x0.σ y.1.2 = y.1.2 then
        iPow x0.c * wPow (x0.a y.1.1 + 2 * x0.a y.1.2) else 0) =
      if 2 ≤ y.1.1.val ∧ 2 ≤ y.1.2.val then Complex.I else 0 := by
    intro y
    simp only [x0, Pi.zero_apply, mul_zero, add_zero, wPow_zero, mul_one, s01_fix_iff, iPow]
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun y : Pairs5 => 2 ≤ y.1.1.val ∧ 2 ≤ y.1.2.val)).card = 6 := by
    decide
  rw [hcard]
  simp

private lemma V_exceptional : ∃ x ∈ D, ∀ q : ℚ, V.character x ≠ (q : ℂ) := by
  refine ⟨x0, Subgroup.mem_zpowers x0, fun q hq => ?_⟩
  rw [V_character_x0] at hq
  have him := congrArg Complex.im hq
  simp at him

end MO490165Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490165.main) := by
  intro hmain
  obtain ⟨P, hPmax, h2⟩ := MO490165Disproof.exists_maximal_ideal_two
  have hdiv := hmain 2 Nat.prime_two MO490165Disproof.GElem P hPmax h2
    MO490165Disproof.D MO490165Disproof.isCyclic_D MO490165Disproof.isPGroup_D
    MO490165Disproof.W MO490165Disproof.simple_W MO490165Disproof.W_trivial_on_D
    (by rw [MO490165Disproof.finrank_W]; exact MO490165Disproof.p_part_div_six)
    MO490165Disproof.V MO490165Disproof.simple_V
    (MO490165Disproof.inInducedBlock_V hPmax h2)
    MO490165Disproof.V_exceptional
  rw [MO490165Disproof.finrank_W, MO490165Disproof.finrank_V] at hdiv
  norm_num at hdiv
