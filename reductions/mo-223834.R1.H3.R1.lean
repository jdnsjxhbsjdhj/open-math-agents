import OMAReductions.R_mo_223834_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_223834 NumberField Polynomial

namespace OMA.R_mo_223834_R1_H3_R1

private lemma eval₂_exp_constantCoeff (f : ℤ[X]) :
    PowerSeries.constantCoeff (f.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)) =
      ((f.eval 1 : ℤ) : ℚ) := by
  have h := Polynomial.hom_eval₂ f (Int.castRingHom (PowerSeries ℚ))
    (PowerSeries.constantCoeff (R := ℚ)) (PowerSeries.exp ℚ)
  rw [h, PowerSeries.constantCoeff_exp]
  have hcomp : (PowerSeries.constantCoeff (R := ℚ)).comp (Int.castRingHom (PowerSeries ℚ)) =
      Int.castRingHom ℚ := RingHom.ext_int _ _
  rw [hcomp]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma kummerLog_one (k : ℕ) : kummerLog 1 k = 0 := by
  unfold kummerLog
  simp only [Polynomial.eval₂_one, PowerSeries.derivative_one, zero_mul, map_zero, mul_zero]

private lemma powerSeries_inv_eq {F G : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F ≠ 0) (hFG : F * G = 1) : F⁻¹ = G := by
  have h1 : F⁻¹ * F = 1 := by rw [mul_comm]; exact PowerSeries.mul_inv_cancel F hF
  calc F⁻¹ = F⁻¹ * 1 := (mul_one _).symm
    _ = F⁻¹ * (F * G) := by rw [hFG]
    _ = (F⁻¹ * F) * G := (mul_assoc _ _ _).symm
    _ = G := by rw [h1, one_mul]

private lemma kummerLog_mul (f₁ f₂ : ℤ[X]) (k : ℕ)
    (h1 : f₁.eval 1 ≠ 0) (h2 : f₂.eval 1 ≠ 0) :
    kummerLog (f₁ * f₂) k = kummerLog f₁ k + kummerLog f₂ k := by
  unfold kummerLog
  set F₁ := f₁.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  set F₂ := f₂.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  have hc1 : PowerSeries.constantCoeff F₁ ≠ 0 := by
    rw [eval₂_exp_constantCoeff]; exact (Int.cast_ne_zero (α := ℚ)).mpr h1
  have hc2 : PowerSeries.constantCoeff F₂ ≠ 0 := by
    rw [eval₂_exp_constantCoeff]; exact (Int.cast_ne_zero (α := ℚ)).mpr h2
  have hc12 : PowerSeries.constantCoeff (F₁ * F₂) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hc1 hc2
  have hmul : (f₁ * f₂).eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ) = F₁ * F₂ :=
    Polynomial.eval₂_mul _ _
  rw [hmul]
  have hinv : (F₁ * F₂)⁻¹ = F₁⁻¹ * F₂⁻¹ := by
    apply powerSeries_inv_eq hc12
    calc (F₁ * F₂) * (F₁⁻¹ * F₂⁻¹) = (F₁ * F₁⁻¹) * (F₂ * F₂⁻¹) := by ring
      _ = 1 := by rw [PowerSeries.mul_inv_cancel F₁ hc1, PowerSeries.mul_inv_cancel F₂ hc2, mul_one]
  have hlog :
      PowerSeries.derivative ℚ (F₁ * F₂) * (F₁ * F₂)⁻¹ =
        PowerSeries.derivative ℚ F₁ * F₁⁻¹ + PowerSeries.derivative ℚ F₂ * F₂⁻¹ := by
    rw [hinv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hF1 : F₁ * F₁⁻¹ = 1 := PowerSeries.mul_inv_cancel F₁ hc1
    have hF2 : F₂ * F₂⁻¹ = 1 := PowerSeries.mul_inv_cancel F₂ hc2
    calc
      (F₁ * PowerSeries.derivative ℚ F₂ + F₂ * PowerSeries.derivative ℚ F₁) * (F₁⁻¹ * F₂⁻¹)
        = (F₁ * F₁⁻¹) * (PowerSeries.derivative ℚ F₂ * F₂⁻¹) +
            (F₂ * F₂⁻¹) * (PowerSeries.derivative ℚ F₁ * F₁⁻¹) := by ring
      _ = PowerSeries.derivative ℚ F₁ * F₁⁻¹ + PowerSeries.derivative ℚ F₂ * F₂⁻¹ := by
          rw [hF1, hF2, one_mul, one_mul, add_comm]
  dsimp only
  rw [hlog, map_add, mul_add]

private lemma kummerLog_pow (f : ℤ[X]) (n k : ℕ) (hf : f.eval 1 ≠ 0) :
    kummerLog (f ^ n) k = (n : ℚ) * kummerLog f k := by
  induction n with
  | zero => simp [kummerLog_one]
  | succ n ih =>
    rw [pow_succ, kummerLog_mul (f ^ n) f k (by rw [Polynomial.eval_pow]; exact pow_ne_zero n hf) hf,
      ih]
    push_cast
    ring

private lemma kummerLog_prod {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (k : ℕ)
    (hF : ∀ i ∈ s, (F i).eval 1 ≠ 0) :
    kummerLog (∏ i ∈ s, F i) k = ∑ i ∈ s, kummerLog (F i) k := by
  classical
  induction s using Finset.induction with
  | empty => simp [kummerLog_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha' : (F a).eval 1 ≠ 0 := hF a (Finset.mem_insert_self a s)
    have hs' : (∏ i ∈ s, F i).eval 1 ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [kummerLog_mul _ _ k ha' hs', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma derivative_rescale (b : ℚ) (G : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (PowerSeries.rescale b G) =
      PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative ℚ G) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
  rw [pow_succ]
  ring

private lemma kummerLog_comp_X_pow (g : ℤ[X]) (b k : ℕ) (hk : 1 ≤ k) (hg : g.eval 1 ≠ 0) :
    kummerLog (g.comp (X ^ b)) k = (b : ℚ) ^ k * kummerLog g k := by
  unfold kummerLog
  set G := g.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  have hcG : PowerSeries.constantCoeff G ≠ 0 := by
    rw [eval₂_exp_constantCoeff]; exact (Int.cast_ne_zero (α := ℚ)).mpr hg
  have hcomp :
      (g.comp (X ^ b)).eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ) =
        PowerSeries.rescale (b : ℚ) G := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, PowerSeries.exp_pow_eq_rescale_exp (A := ℚ)]
    have hhom := Polynomial.hom_eval₂ g (Int.castRingHom (PowerSeries ℚ))
      (PowerSeries.rescale (b : ℚ)) (PowerSeries.exp ℚ)
    rw [hhom]
    congr 1
    exact RingHom.ext_int _ _
  rw [hcomp]
  have hcR : PowerSeries.constantCoeff (PowerSeries.rescale (b : ℚ) G) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hcG
  have hinv : (PowerSeries.rescale (b : ℚ) G)⁻¹ = PowerSeries.rescale (b : ℚ) G⁻¹ := by
    apply powerSeries_inv_eq hcR
    rw [← map_mul, PowerSeries.mul_inv_cancel G hcG, map_one]
  dsimp only
  rw [derivative_rescale, hinv, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale]
  have hexp : (b : ℚ) * ((b : ℚ) ^ (k - 1)) = (b : ℚ) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  calc
    ((k - 1).factorial : ℚ) *
        ((b : ℚ) * ((b : ℚ) ^ (k - 1) *
          PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ G * G⁻¹)))
      = ((b : ℚ) * (b : ℚ) ^ (k - 1)) *
          (((k - 1).factorial : ℚ) * PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ G * G⁻¹)) := by
        ring
    _ = (b : ℚ) ^ k *
          (((k - 1).factorial : ℚ) * PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ G * G⁻¹)) := by
        rw [hexp]

private lemma not_dvd_num_mul_nat {p c : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) {q : ℚ}
    (hq : ¬ (p : ℤ) ∣ q.num) : ¬ (p : ℤ) ∣ ((c : ℚ) * q).num := by
  intro hd
  set r : ℚ := (c : ℚ) * q
  have hr : (r.num : ℚ) / r.den = ((c : ℤ) * q.num : ℚ) / q.den := by
    rw [Rat.num_div_den]
    simp only [r]
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  have hden1 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hden2 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (r.num : ℚ) * q.den = ((c : ℤ) * q.num : ℚ) * r.den :=
    (div_eq_div_iff hden1 hden2).mp hr
  have hmulZ : r.num * (q.den : ℤ) = (c : ℤ) * q.num * (r.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : r.num.natAbs * q.den = (c * q.num.natAbs) * r.den := by
    have := congrArg Int.natAbs hmulZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd_nat : r.num.natAbs ∣ c * q.num.natAbs :=
    r.reduced.dvd_of_dvd_mul_right ⟨q.den, by rw [hmulN]⟩
  have hp_r : p ∣ r.num.natAbs := Int.natCast_dvd.mp hd
  have hp_cq : p ∣ c * q.num.natAbs := hp_r.trans hdvd_nat
  rcases hp.dvd_mul.mp hp_cq with h1 | h2
  · exact hc h1
  · exact hq (Int.natCast_dvd.mpr h2)

/-- Representative invariance of kummerLog modulo p: polynomials representing the same
cyclotomic integer (with constant value at 1 coprime to p) have the same divisibility by p
of their k-th Kummer logarithmic derivative for 1 <= k <= p - 2. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ k : ℕ, 1 ≤ k → k ≤ p - 2 →
  ∀ f₁ f₂ : ℤ[X], aeval ζ f₁ = aeval ζ f₂ →
    ¬ (p : ℤ) ∣ f₁.eval 1 →
    ¬ (p : ℤ) ∣ (kummerLog f₂ k).num →
    ¬ (p : ℤ) ∣ (kummerLog f₁ k).num

/-- Pure Jacobi-sum Iwasawa-Miki reciprocity law in Z[X] and ZMod q:
for a split prime q = 1 (mod p) where the cyclotomic unit is not a p-th power mod q
and weight 1 + a^(p-2i) - (1+a)^(p-2i) != 0 (mod p), the Jacobi sum polynomial g
has (p-2i)-th Kummer logarithmic derivative not divisible by p. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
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
    let g : ℤ[X] := ∑ x ∈ Finset.Icc 2 (q - 1),
      X ^ (charExp (x : ZMod q) + a * charExp (1 - (x : ZMod q)))
    ¬ (p : ℤ) ∣ (kummerLog g (p - 2 * i)).num

theorem main : H1 → H2 → OMA.R_mo_223834_R1.H3 := by
  intro h1 h2 p hp hp_odd ζ hζ i hi1 hi2 q hq hdvd z hz a ha hfa hunit
  dsimp only
  intro f hdeg hf
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.out.two_le; omega
  have hq3 : 3 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd
    omega
  let charExp : ZMod q → ℕ := fun x =>
    if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0
  let g : ℤ[X] := ∑ x ∈ Finset.Icc 2 (q - 1),
    X ^ (charExp (x : ZMod q) + a * charExp (1 - (x : ZMod q)))
  let P : ℤ[X] := ∏ b ∈ Finset.Icc 1 (p - 1),
    (g.comp (X ^ b)) ^ (p - b ^ (2 * i - 1) % p)
  have hg1 : g.eval 1 = ((q - 2 : ℕ) : ℤ) := by
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have : q - 1 + 1 - 2 = q - 2 := by omega
    rw [this]
  have hg1_ne : g.eval 1 ≠ 0 := by rw [hg1]; exact Int.natCast_ne_zero.mpr (by omega)
  have hcomp1_ne : ∀ b : ℕ, (g.comp (X ^ b)).eval 1 ≠ 0 := by
    intro b
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    exact hg1_ne
  have haeval_P : aeval ζ P =
      ∏ b ∈ Finset.Icc 1 (p - 1),
        (∑ x ∈ Finset.Icc 2 (q - 1),
          ζ ^ (b * charExp (x : ZMod q) + a * b * charExp (1 - (x : ZMod q)))) ^
          (p - b ^ (2 * i - 1) % p) := by
    simp only [P, map_prod, map_pow]
    refine Finset.prod_congr rfl fun b _ => ?_
    congr 1
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    simp only [g, map_sum, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_mul]
    congr 1
    ring
  have haeval_eq : aeval ζ f = aeval ζ P := hf.trans haeval_P.symm
  -- Compute kummerLog P (p - 2*i) = C * kummerLog g (p - 2*i)
  let Cnat : ℕ := ∑ b ∈ Finset.Icc 1 (p - 1), (p - b ^ (2 * i - 1) % p) * b ^ (p - 2 * i)
  have hlogP : kummerLog P (p - 2 * i) = (Cnat : ℚ) * kummerLog g (p - 2 * i) := by
    rw [kummerLog_prod _ _ _ (fun b _ => by rw [Polynomial.eval_pow]; exact pow_ne_zero _ (hcomp1_ne b))]
    have hterm : ∀ b ∈ Finset.Icc 1 (p - 1),
        kummerLog ((g.comp (X ^ b)) ^ (p - b ^ (2 * i - 1) % p)) (p - 2 * i) =
          (((p - b ^ (2 * i - 1) % p) * b ^ (p - 2 * i) : ℕ) : ℚ) * kummerLog g (p - 2 * i) := by
      intro b _
      rw [kummerLog_pow _ _ _ (hcomp1_ne b), kummerLog_comp_X_pow g b (p - 2 * i) (by omega) hg1_ne]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  have hC_ndvd : ¬ p ∣ Cnat := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (Cnat : ZMod p) = ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) := by
      simp only [Cnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      have hle : b ^ (2 * i - 1) % p ≤ p := (Nat.mod_lt _ hp.out.pos).le
      rw [Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, neg_mul, ← pow_add,
        show 2 * i - 1 + (p - 2 * i) = p - 1 by omega]
      have hb_ne : (b : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff b p).mp h0)
      rw [ZMod.pow_card_sub_one_eq_one hb_ne]
    rw [hcast, Finset.sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hp1]
    have : (-1 : ZMod p) * -1 = 1 := by ring
    rw [this]
    exact one_ne_zero
  have hlogg : ¬ (p : ℤ) ∣ (kummerLog g (p - 2 * i)).num :=
    h2 p hp_odd i hi1 hi2 q hq hdvd z hz a ha hfa hunit
  have hlogP_ndvd : ¬ (p : ℤ) ∣ (kummerLog P (p - 2 * i)).num := by
    rw [hlogP]
    exact not_dvd_num_mul_nat hp.out hC_ndvd hlogg
  -- Prove ¬ (p : ℤ) ∣ f.eval 1 from aeval ζ f = aeval ζ P
  have hf1_ndvd : ¬ (p : ℤ) ∣ f.eval 1 := by
    have hζK : IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p :=
      hζ.map_of_injective RingOfIntegers.coe_injective
    have hmin : minpoly ℤ (ζ : CyclotomicField p ℚ) = cyclotomic p ℤ :=
      (Polynomial.cyclotomic_eq_minpoly hζK hp.out.pos).symm
    have haeval0 : aeval (ζ : CyclotomicField p ℚ) (f - P) = 0 := by
      have h0 : aeval ζ (f - P) = 0 := by rw [map_sub, haeval_eq, sub_self]
      have h1 := congrArg (IsScalarTower.toAlgHom ℤ (RingOfIntegers (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) h0
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
      exact h1
    have hdvd_poly : cyclotomic p ℤ ∣ (f - P) := by
      rw [← hmin]
      exact minpoly.isIntegrallyClosed_dvd (hζK.isIntegral hp.out.pos) haeval0
    obtain ⟨r, hr⟩ := hdvd_poly
    have hev := congrArg (Polynomial.eval 1) hr
    rw [Polynomial.eval_sub, Polynomial.eval_mul, cyclotomic_prime, Polynomial.eval_finsetSum] at hev
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hev
    intro hpf
    have hpP : (p : ℤ) ∣ P.eval 1 := by
      have : P.eval 1 = f.eval 1 - (p : ℤ) * r.eval 1 := by linarith
      rw [this]
      exact dvd_sub hpf (dvd_mul_right _ _)
    have hP1 : P.eval 1 = ∏ b ∈ Finset.Icc 1 (p - 1), ((q - 2 : ℕ) : ℤ) ^ (p - b ^ (2 * i - 1) % p) := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_comp,
        Polynomial.eval_X, one_pow, hg1]
    rw [hP1] at hpP
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hq2_ndvd : ¬ (p : ℤ) ∣ ((q - 2 : ℕ) : ℤ) := by
      intro h
      have hnat : p ∣ q - 2 := Int.ofNat_dvd.mp h
      have h1 : p ∣ (q - 1) - (q - 2) := Nat.dvd_sub hdvd hnat
      rw [show q - 1 - (q - 2) = 1 by omega] at h1
      exact hp.out.not_dvd_one h1
    have hprod_ndvd : ¬ (p : ℤ) ∣ ∏ b ∈ Finset.Icc 1 (p - 1), ((q - 2 : ℕ) : ℤ) ^ (p - b ^ (2 * i - 1) % p) := by
      intro h
      obtain ⟨b, _, hb⟩ := (hpZ.dvd_finsetProd_iff _).mp h
      exact hq2_ndvd (hpZ.dvd_of_dvd_pow hb)
    exact hprod_ndvd hpP
  exact h1 p hp_odd ζ hζ (p - 2 * i) (by omega) (by omega) f P haeval_eq hf1_ndvd hlogP_ndvd

end OMA.R_mo_223834_R1_H3_R1
