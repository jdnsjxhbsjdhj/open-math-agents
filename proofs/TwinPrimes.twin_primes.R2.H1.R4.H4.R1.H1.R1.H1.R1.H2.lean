import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1
import Mathlib
open Finset Filter Real
open _root_.Nat renaming Prime → P
open _root_.Nat renaming totient → φ
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval

namespace H1Relay18Numeric
private theorem absorb {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]

private theorem cardBound {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    ((range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)).card : ℝ) ≤ (3+1/Real.log 2)*Real.log x := by
  let N := ⌊2*x+2⌋₊-1
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : 0 < N := by
    have hfloor : 2 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx])
    change 0 < ⌊2*x+2⌋₊-1
    omega
  have hUp : (N : ℝ) ≤ 4*x := calc
    _ ≤ (⌊2*x+2⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ 2*x+2 := Nat.floor_le (by positivity)
    _ ≤ 4*x := by linarith
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N)) (hpow.trans hUp)
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hLog : (Nat.log 2 N : ℝ)*Real.log 2 ≤ 2*Real.log 2+Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      hx₀.ne',hlog4] using h
  change ((range (Nat.log 2 N+1)).card : ℝ) ≤ _
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hidx : (Nat.log 2 N : ℝ) ≤ 2+Real.log x/Real.log 2 := calc
    _ ≤ (2*Real.log 2+Real.log x)/Real.log 2 := (le_div_iff₀ hlog2).mpr hLog
    _ = _ := by field_simp [hlog2.ne'] <;> ring
  calc
    _ ≤ 3+Real.log x/Real.log 2 := (add_le_add hidx (le_refl 1)).trans_eq (by ring)
    _ = 3+Real.log x*(Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 3*Real.log x+Real.log x*(Real.log 2)⁻¹ := add_le_add (by linarith only [hlog]) (le_refl _)
    _ = _ := by rw [one_div]; ring

private theorem scalarBudget
    {C K ε δ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) :
    let D := 3+1/Real.log (2 : ℝ)
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ (δ/(4*D))*(x/(Real.log x)^2) →
      D*Real.log x *
        (((C*x/(Real.log x)^3+R)+K*Real.exp (8*(ε⁻¹)^3)*(⌊2*x⌋₊ : ℝ)^(3/4 : ℝ)) /
          Real.log (⌊x⌋₊ : ℝ)) ≤ δ*(x/(Real.log x)^2) := by
  let D : ℝ := 3+1/Real.log 2
  let E := Real.exp (8*(ε⁻¹)^3)
  have hD : 0 < D := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    dsimp only [D]
    positivity
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨P,hP,hPow⟩ := absorb (σ := 1/4) (by norm_num) 3 0
  let M := C+2*K*E*P
  have hM : 0 ≤ M := add_nonneg hC (by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*D*M/δ)] with x hx hLogGrow
  intro R hR hRbound
  let L := Real.log x
  let F := Real.log (⌊x⌋₊ : ℝ)
  let V := K*E*(⌊2*x⌋₊ : ℝ)^(3/4 : ℝ)
  change D*L*((C*x/L^3+R+V)/F) ≤ δ*(x/(Real.log x)^2)
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hL : 0 < L := Real.log_pos (by linarith)
  have hFloor : x-1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hSqrt : Real.sqrt x ≤ (⌊x⌋₊ : ℝ) :=
    ((Real.sqrt_le_left (by linarith : 0 ≤ x-1)).mpr (by nlinarith [sq_nonneg (x-4)])).trans hFloor
  have hhalf : L/2 ≤ F := by
    have h := Real.log_le_log (Real.sqrt_pos_of_pos hx₀) hSqrt
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx₀] at h
    change (1/2 : ℝ)*L ≤ F at h
    linarith only [h]
  have hF : 0 < F := lt_of_lt_of_le (half_pos hL) hhalf
  have hRatio : L/F ≤ 2 := (div_le_iff₀ hF).mpr (by linarith)
  have hPX : x^(3/4 : ℝ) ≤ P*x/L^3 := by
    have h := hPow hx₁
    simp only [pow_zero,mul_one,show (1 : ℝ)-1/4 = 3/4 by norm_num] at h
    have hle : L^3 ≤ (1+L)^3 := pow_le_pow_left₀ hL.le (by linarith) _
    exact h.trans (div_le_div_of_nonneg_left (mul_nonneg hP.le hx₀.le) (pow_pos hL _) hle)
  have hPowFloor : (⌊2*x⌋₊ : ℝ)^(3/4 : ℝ) ≤ 2*(P*x/L^3) := calc
    _ ≤ (2*x)^(3/4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
      (by norm_num)
    _ = (2 : ℝ)^(3/4 : ℝ)*x^(3/4 : ℝ) := Real.mul_rpow (by norm_num) hx₀.le
    _ ≤ (2 : ℝ)^(1 : ℝ)*x^(3/4 : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hx₀.le _)
    _ ≤ _ := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hPX (by norm_num)
  have hV : V ≤ (2*K*E*P)*x/L^3 := by
    calc
      _ ≤ K*E*(2*(P*x/L^3)) := mul_le_mul_of_nonneg_left hPowFloor (mul_nonneg hK hE.le)
      _ = _ := by ring
  have hN : C*x/L^3+R+V ≤ M*x/L^3+R := calc
    _ ≤ C*x/L^3+R+(2*K*E*P)*x/L^3 := add_le_add le_rfl hV
    _ = _ := by dsimp only [M]; ring
  have hN₀ : 0 ≤ M*x/L^3+R := add_nonneg (div_nonneg (mul_nonneg hM hx₀.le) (pow_nonneg hL.le _)) hR
  have hMdiv : M/L ≤ δ/(4*D) := (div_le_div_iff₀ hL (mul_pos (by norm_num) hD)).mpr (by
    calc
      _ = δ*(4*D*M/δ) := by field_simp [hδ.ne'] <;> ring
      _ ≤ δ*L := mul_le_mul_of_nonneg_left hLogGrow hδ.le)
  have hMain : M*x/L^3 ≤ (δ/(4*D))*(x/(Real.log x)^2) := calc
    _ = (M/L)*(x/(Real.log x)^2) := by
      change M*x/L^3 = (M/L)*(x/L^2)
      field_simp [hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hMdiv (div_nonneg hx₀.le (sq_nonneg L))
  calc
    _ = (D*(L/F))*(C*x/L^3+R+V) := by ring
    _ ≤ (2*D)*(M*x/L^3+R) := by
      have hD' : D*(L/F) ≤ 2*D := by
        simpa only [mul_comm 2 D] using mul_le_mul_of_nonneg_left hRatio hD.le
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans
        (mul_le_mul_of_nonneg_right hD' hN₀)
    _ ≤ (2*D)*((δ/(4*D))*(x/(Real.log x)^2)+(δ/(4*D))*(x/(Real.log x)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hMain hRbound) (by positivity)
    _ = _ := by field_simp [hD.ne'] <;> ring

end H1Relay18Numeric

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1.H2 := by
  classical
  intro C D ε hC hD hε
  have hbudget := H1Relay18Numeric.scalarBudget (ε:=0) hC hD hε
  filter_upwards [hbudget,eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hb hx hl
  have hx₁ : 1≤x := by linarith
  have hx₀ : 0≤x := by linarith
  have ht : 0<log (2:ℝ) := log_pos (by norm_num)
  have hu : 0≤(C*x/(log x)^3+D*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ) := by
    apply div_nonneg
    · positivity
    · exact log_nonneg (Nat.one_le_cast.mpr (Nat.le_floor (by simpa using hx₁)))
  have h := hb 0 le_rfl (mul_nonneg (div_nonneg hε.le (by positivity))
    (div_nonneg hx₀ (sq_nonneg _)))
  simp only [inv_zero,zero_pow (by decide:(3:ℕ)≠0),mul_zero,exp_zero,add_zero,mul_one] at h
  exact (mul_le_mul_of_nonneg_right (H1Relay18Numeric.cardBound hx₁ hl) hu).trans h
