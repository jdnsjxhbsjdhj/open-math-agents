import OMAReductions.R_Erdos1003_erdos_1003_R3

/-
Proof of OMA.R_Erdos1003_erdos_1003_R3.H1:
Classical Polya-Vinogradov bound for the Jacobi symbol d |-> jacobiSym (a : ℤ) d
for positive even nonsquare a, with explicit constant C = 24.

Proof outline:
1. Factor a = b^2 * c with b, c > 0 and c squarefree (c >= 2 since a is not a square).
2. Construct the quadratic Dirichlet character chi_c mod (4 * c) realizing d |-> J(c | d)
   on odd integers coprime to c, and prove every odd prime factor of c divides its conductor q,
   so q >= 2 and q | 4 * c.
3. Let psi = chi_c.primitiveCharacter mod q, and let r = prod of primes dividing 2 * b that
   do not divide q. Then r.divisors.card <= 2 * b, and for all d >= 1,
   (J(a | d) : C) = if Nat.Coprime d r then psi d else 0.
4. Apply Mobius inversion over k | r and the Polya-Vinogradov bound for primitive psi mod q,
   proved via ZMod.dft_dft (giving ||gaussSum psi stdAddChar|| = sqrt q), Fourier inversion,
   geometric series norm bound, Real.mul_le_sin, and dyadic harmonic sum <= Nat.log 2 q + 1.
-/

namespace Erdos1003R3H1Proof

open Finset Complex Real ZMod ArithmeticFunction
open scoped Nat ZMod

private lemma exists_sq_mul_squarefree :
    ∀ n : ℕ, 0 < n → ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ Squarefree c ∧ n = b ^ 2 * c := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨1, n, one_pos, hn, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨x, hx_dvd, hx_nu⟩ := hsf
      have hx2 : 2 ≤ x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp at hx_dvd; omega
        · have hx1 : x ≠ 1 := fun h => hx_nu (h ▸ isUnit_one)
          omega
      obtain ⟨m, hm⟩ := hx_dvd
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < n := by
        have h1 : 4 ≤ x * x := by nlinarith
        nlinarith
      obtain ⟨b, c, hb, hc, hcsf, hmeq⟩ := ih m hm_lt hm_pos
      refine ⟨x * b, c, by positivity, hc, hcsf, ?_⟩
      rw [hm, hmeq]
      ring

private lemma norm_exp_two_pi_I_sub_one {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ)) - 1‖ = 2 * Real.sin θ := by
  have hfac : Complex.exp (2 * Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * (θ : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · simp
  have hsin : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    have h1 : (Real.sin θ : ℂ) = Complex.sin (θ : ℂ) := Complex.ofReal_sin θ
    rw [h1, Complex.sin]
    have ha : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    have hb : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
    rw [ha, hb]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) * hI2
  rw [hfac, hsin, norm_mul, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [hexp, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hsin_pos.le]

private lemma geom_sum_Icc_mul (z : ℂ) (M : ℕ) :
    (z - 1) * ∑ t ∈ Finset.Icc 1 M, z ^ t = z ^ (M + 1) - z := by
  induction M with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    ring

private lemma norm_geom_sum_stdAddChar {q : ℕ} [NeZero q] {k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k < q) (M : ℕ) :
    ‖∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖ ≤
      1 / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) := by
  let z : ℂ := ZMod.stdAddChar (k : ZMod q)
  have hpow : ∀ t : ℕ, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q)) = z ^ t := by
    intro t
    have hkt : (k : ZMod q) * (t : ZMod q) = t • (k : ZMod q) := by
      rw [nsmul_eq_mul, mul_comm]
    rw [hkt, AddChar.map_nsmul_eq_pow]
  simp_rw [hpow]
  have hnorm_z : ‖z‖ = 1 := by
    change ‖(ZMod.toCircle (k : ZMod q) : ℂ)‖ = 1
    exact Circle.norm_coe _
  have hmul := geom_sum_Icc_mul z M
  have hnorm_eq : ‖z - 1‖ * ‖∑ t ∈ Finset.Icc 1 M, z ^ t‖ = ‖z ^ (M + 1) - z‖ := by
    rw [← norm_mul, hmul]
  have hnum : ‖z ^ (M + 1) - z‖ ≤ 2 := by
    calc ‖z ^ (M + 1) - z‖
        ≤ ‖z ^ (M + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (M + 1) + ‖z‖ := by rw [norm_pow]
      _ = 2 := by rw [hnorm_z, one_pow]; norm_num
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hθ0 : 0 < Real.pi * (k : ℝ) / (q : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hθpi : Real.pi * (k : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have hkq' : (k : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hkq
    nlinarith [Real.pi_pos]
  have hz_exp : z = Complex.exp (2 * Complex.I * ((Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
    dsimp only [z]
    have hkz : (k : ZMod q) = ((k : ℤ) : ZMod q) := by push_cast; rfl
    rw [hkz, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have hden : ‖z - 1‖ = 2 * Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) := by
    rw [hz_exp]
    exact norm_exp_two_pi_I_sub_one hθ0 hθpi
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  rw [hden] at hnorm_eq
  rw [le_div_iff₀ hsin_pos]
  nlinarith

private lemma harmonic_dyadic (m : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (m + 1) - 1), (1 : ℝ) / (k : ℝ) ≤ (m + 1 : ℝ) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow2 : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ (m + 1) - 1))
        (Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 1 + 1) - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1 + 1) - 1) =
        Finset.Icc (1 : ℕ) (2 ^ (m + 1) - 1) ∪ Finset.Icc (2 ^ (m + 1)) (2 ^ (m + 1 + 1) - 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hblock : ∑ k ∈ Finset.Icc (2 ^ (m + 1) : ℕ) (2 ^ (m + 1 + 1) - 1), (1 : ℝ) / (k : ℝ) ≤ 1 := by
      calc ∑ k ∈ Finset.Icc (2 ^ (m + 1) : ℕ) (2 ^ (m + 1 + 1) - 1), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (2 ^ (m + 1) : ℕ) (2 ^ (m + 1 + 1) - 1),
              (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hk.1)
        _ = ((Finset.Icc (2 ^ (m + 1) : ℕ) (2 ^ (m + 1 + 1) - 1)).card : ℝ) *
              ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hcard : (Finset.Icc (2 ^ (m + 1) : ℕ) (2 ^ (m + 1 + 1) - 1)).card = 2 ^ (m + 1) := by
              rw [Nat.card_Icc]
              have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
              omega
            rw [hcard]
            have hne : ((2 ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast at ih ⊢
    linarith

private lemma harmonic_sum_le_log (q : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) q, (1 : ℝ) / (k : ℝ) ≤ (Nat.log 2 q + 1 : ℝ) := by
  have hle : q ≤ 2 ^ (Nat.log 2 q + 1) - 1 := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
    omega
  have hsub : Finset.Icc (1 : ℕ) q ⊆ Finset.Icc (1 : ℕ) (2 ^ (Nat.log 2 q + 1) - 1) :=
    Finset.Icc_subset_Icc_right hle
  calc ∑ k ∈ Finset.Icc (1 : ℕ) q, (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (Nat.log 2 q + 1) - 1), (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (Nat.log 2 q + 1 : ℝ) := harmonic_dyadic (Nat.log 2 q)

private lemma sum_inv_sin_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) ≤
      (q : ℝ) * (Nat.log 2 q + 1 : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hbound_lo : ∀ k ∈ Finset.Icc 1 (q / 2),
      (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) ≤ (q : ℝ) / (2 * (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hle_half : Real.pi * (k : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
      have h2k : (2 * k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ q)
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin (by positivity) hle_half
    have hsimp : 2 / Real.pi * (Real.pi * (k : ℝ) / (q : ℝ)) = 2 * (k : ℝ) / (q : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp] at hsin
    have hpos_lhs : (0 : ℝ) < 2 * (k : ℝ) / (q : ℝ) := by positivity
    rw [one_div, inv_le_comm₀ (lt_of_lt_of_le hpos_lhs hsin) (by positivity)]
    have hinv : ((q : ℝ) / (2 * (k : ℝ)))⁻¹ = 2 * (k : ℝ) / (q : ℝ) := by
      field_simp
    rwa [hinv]
  have hdisj : Disjoint (Finset.Icc 1 (q / 2)) (Finset.Icc (q / 2 + 1) (q - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 (q - 1) =
      Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) (q - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ Finset.Icc 1 (q / 2),
      (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) ≤
      (q : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 (q / 2), (q : ℝ) / (2 * (k : ℝ)) :=
          Finset.sum_le_sum hbound_lo
      _ = (q : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ (q : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          gcongr
          exact Nat.div_le_self q 2
  have h2 : ∑ k ∈ Finset.Icc (q / 2 + 1) (q - 1),
      (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) ≤
      (q : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
    have hsym : ∑ k ∈ Finset.Icc (q / 2 + 1) (q - 1),
        (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (q - 1 - q / 2),
          (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (q : ℝ)) := by
      refine Finset.sum_bij (fun k _ => q - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨q - j, ?_, by omega⟩
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hcast : ((q - k : ℕ) : ℝ) = (q : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have harg : Real.pi * ((q : ℝ) - (k : ℝ)) / (q : ℝ) =
            Real.pi - Real.pi * (k : ℝ) / (q : ℝ) := by
          field_simp [hq_pos.ne']
        rw [harg, Real.sin_pi_sub]
    rw [hsym]
    have hsub : Finset.Icc 1 (q - 1 - q / 2) ⊆ Finset.Icc 1 (q / 2) :=
      Finset.Icc_subset_Icc_right (by omega)
    calc ∑ j ∈ Finset.Icc 1 (q - 1 - q / 2),
          (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (q : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 (q / 2),
          (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
          simp only [Finset.mem_Icc] at hj
          have hθ0 : 0 < Real.pi * (j : ℝ) / (q : ℝ) := by
            have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            positivity
          have hθpi : Real.pi * (j : ℝ) / (q : ℝ) < Real.pi := by
            rw [div_lt_iff₀ hq_pos]
            have : (j : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : j < q)
            nlinarith [Real.pi_pos]
          exact div_nonneg zero_le_one (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).le
      _ ≤ (q : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := h1
  have hharm := harmonic_sum_le_log q
  nlinarith

private lemma dirichletChar_inv_eq_star {q : ℕ} (ψ : DirichletCharacter ℂ q) (x : ZMod q) :
    ψ⁻¹ x = star (ψ x) := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hnorm : ‖ψ u‖ = 1 := ψ.unit_norm_eq_one u
    have hmul : ψ u * star (ψ u) = 1 := by
      rw [Complex.star_def, Complex.mul_conj]
      norm_cast
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hmul' : ψ u * ψ⁻¹ u = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
    have hne : ψ u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    exact mul_left_cancel₀ hne (hmul'.trans hmul.symm)
  · rw [MulChar.map_nonunit ψ⁻¹ hu, MulChar.map_nonunit ψ hu, star_zero]

private lemma star_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change star ((ZMod.toCircle x : ℂ)) = (ZMod.toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

private lemma norm_gaussSum_eq_sqrt {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum ψ ZMod.stdAddChar‖ = Real.sqrt (q : ℝ) := by
  have hdft := congrFun (ZMod.dft_dft (N := q) (fun x : ZMod q => ψ x)) (-1 : ZMod q)
  simp only [neg_neg, map_one, smul_eq_mul, mul_one] at hdft
  have hlhs : (𝓕 (𝓕 (fun x : ZMod q => ψ x)) (-1 : ZMod q)) =
      gaussSum ψ ZMod.stdAddChar * star (gaussSum ψ ZMod.stdAddChar) := by
    rw [ZMod.dft_apply]
    simp_rw [smul_eq_mul, hψ.fourierTransform_eq_inv_mul_gaussSum]
    have h1 : ∀ k : ZMod q,
        ZMod.stdAddChar (-(k * -1)) * (ψ⁻¹ (-k) * gaussSum ψ ZMod.stdAddChar) =
          gaussSum ψ ZMod.stdAddChar * (ψ⁻¹ (-k) * ZMod.stdAddChar k) := by
      intro k
      have hk : -(k * -1) = k := by ring
      rw [hk]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hneg : ∑ k : ZMod q, ψ⁻¹ (-k) * ZMod.stdAddChar k =
        ∑ k : ZMod q, ψ⁻¹ k * ZMod.stdAddChar (-k) := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun k => ?_
      simp
    rw [hneg, gaussSum, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, mul_comm, dirichletChar_inv_eq_star, star_stdAddChar]
  have hprod : gaussSum ψ ZMod.stdAddChar * star (gaussSum ψ ZMod.stdAddChar) = (q : ℂ) :=
    hlhs.symm.trans hdft
  have hsq : ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    have h := congrArg Complex.re hprod
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    simpa [← Complex.ofReal_pow] using h
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma polya_vinogradov_primitive {q : ℕ} (hq : 2 ≤ q) {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) (M : ℕ) :
    ‖∑ t ∈ Finset.Icc 1 M, ψ (t : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hstar : ‖∑ t ∈ Finset.Icc 1 M, ψ (t : ZMod q)‖ =
      ‖∑ t ∈ Finset.Icc 1 M, ψ⁻¹ (t : ZMod q)‖ := by
    rw [← norm_star, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (dirichletChar_inv_eq_star ψ (t : ZMod q)).symm
  rw [hstar]
  have hinv : ∀ t : ℕ,
      ψ⁻¹ (t : ZMod q) * gaussSum ψ ZMod.stdAddChar =
        ∑ x : ZMod q, ψ x * ZMod.stdAddChar (x * (t : ZMod q)) := by
    intro t
    have hf := hψ.fourierTransform_eq_inv_mul_gaussSum (-(t : ZMod q))
    rw [neg_neg, ZMod.dft_apply] at hf
    rw [← hf]
    refine Finset.sum_congr rfl fun x _ => ?_
    have harg : -(x * -(t : ZMod q)) = x * (t : ZMod q) := by ring
    rw [harg, smul_eq_mul, mul_comm]
  have hsum_eq :
      (∑ t ∈ Finset.Icc 1 M, ψ⁻¹ (t : ZMod q)) * gaussSum ψ ZMod.stdAddChar =
        ∑ x : ZMod q, ψ x * ∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar (x * (t : ZMod q)) := by
    rw [Finset.sum_mul]
    simp_rw [hinv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hψ0 : ψ (0 : ZMod q) = 0 := by
    refine MulChar.map_nonunit ψ ?_
    intro hu
    have : Fact (1 < q) := ⟨by omega⟩
    exact not_isUnit_zero hu
  have hdrop :
      ∑ x : ZMod q, ψ x * ∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar (x * (t : ZMod q)) =
        ∑ k ∈ Finset.Icc 1 (q - 1),
          ψ (k : ZMod q) * ∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), hψ0, zero_mul, zero_add]
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
      have hlt : x.val < q := ZMod.val_lt x
      simp only [Finset.mem_Icc]
      omega
    · intro x1 _ x2 _ heq
      exact ZMod.val_injective q heq
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨(k : ZMod q), ?_, ZMod.val_natCast_of_lt (by omega)⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · intro x _
      rw [ZMod.natCast_zmod_val]
  have hnorm_prod :
      ‖∑ t ∈ Finset.Icc 1 M, ψ⁻¹ (t : ZMod q)‖ * Real.sqrt (q : ℝ) ≤
        (q : ℝ) * (Nat.log 2 q + 1 : ℝ) := by
    rw [← norm_gaussSum_eq_sqrt hψ, ← norm_mul, hsum_eq, hdrop]
    calc ‖∑ k ∈ Finset.Icc 1 (q - 1),
            ψ (k : ZMod q) *
              ∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖
        ≤ ∑ k ∈ Finset.Icc 1 (q - 1),
            ‖ψ (k : ZMod q) *
              ∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (q - 1),
            (1 : ℝ) / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          rw [norm_mul]
          calc ‖ψ (k : ZMod q)‖ *
                ‖∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖
              ≤ 1 * ‖∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖ :=
                mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)
            _ = ‖∑ t ∈ Finset.Icc 1 M, ZMod.stdAddChar ((k : ZMod q) * (t : ZMod q))‖ := one_mul _
            _ ≤ 1 / Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) :=
                norm_geom_sum_stdAddChar hk.1 (by omega) M
      _ ≤ (q : ℝ) * (Nat.log 2 q + 1 : ℝ) := sum_inv_sin_le hq
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  nlinarith

private lemma odd_of_coprime_four_mul {n c : ℕ} (hcop : Nat.Coprime n (4 * c)) : Odd n := by
  have h2 : Nat.Coprime n 2 := hcop.coprime_dvd_right ⟨2 * c, by ring⟩
  rw [Nat.odd_iff]
  by_contra h
  have hmod : n % 2 = 0 := by omega
  have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have h1 : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd h2d (dvd_refl 2)
  rw [h2.gcd_eq_one] at h1
  omega

private noncomputable def jacobiChar (c : ℕ) (hc : 0 < c) : DirichletCharacter ℂ (4 * c) :=
  have : NeZero (4 * c) := ⟨by omega⟩
  MulChar.ofUnitHom
    { toFun := fun u =>
        Units.mk0 (jacobiSym (c : ℤ) u.val.val : ℂ) (by
          have hcop : Nat.Coprime u.val.val (4 * c) :=
            (ZMod.isUnit_iff_coprime u.val.val (4 * c)).mp (by simp [u.isUnit])
          have hcop_c : Nat.Coprime u.val.val c := hcop.coprime_dvd_right (dvd_mul_left c 4)
          have hne : jacobiSym (c : ℤ) u.val.val ≠ 0 :=
            jacobiSym.ne_zero (by rw [Int.gcd_natCast_natCast]; exact hcop_c.symm.gcd_eq_one)
          exact Int.cast_ne_zero.mpr hne)
      map_one' := by
        ext
        have h1 : (1 : ZMod (4 * c)).val = 1 := ZMod.val_one'' (by omega)
        simp only [Units.val_mk0, Units.val_one, h1, jacobiSym.one_right, Int.cast_one]
      map_mul' := fun u v => by
        ext
        have hcop_u : Nat.Coprime u.val.val (4 * c) :=
          (ZMod.isUnit_iff_coprime u.val.val (4 * c)).mp (by simp [u.isUnit])
        have hcop_v : Nat.Coprime v.val.val (4 * c) :=
          (ZMod.isUnit_iff_coprime v.val.val (4 * c)).mp (by simp [v.isUnit])
        have hodd_u : Odd u.val.val := odd_of_coprime_four_mul hcop_u
        have hodd_v : Odd v.val.val := odd_of_coprime_four_mul hcop_v
        have hu0 : u.val.val ≠ 0 := fun h0 => by
          rw [h0] at hodd_u; exact Nat.not_odd_zero hodd_u
        have hv0 : v.val.val ≠ 0 := fun h0 => by
          rw [h0] at hodd_v; exact Nat.not_odd_zero hodd_v
        have huv_val : (u.val * v.val).val = (u.val.val * v.val.val) % (4 * c) :=
          ZMod.val_mul u.val v.val
        simp only [Units.val_mul, Units.val_mk0]
        rw [huv_val, ← jacobiSym.mod_right' c (hodd_u.mul hodd_v),
          jacobiSym.mul_right' (c : ℤ) hu0 hv0, Int.cast_mul] }

private lemma jacobiChar_apply_nat {c : ℕ} (hc : 0 < c) (d : ℕ) :
    jacobiChar c hc (d : ZMod (4 * c)) =
      if Nat.Coprime d (4 * c) then (jacobiSym (c : ℤ) d : ℂ) else 0 := by
  have : NeZero (4 * c) := ⟨by omega⟩
  by_cases hcop : Nat.Coprime d (4 * c)
  · rw [if_pos hcop]
    have hu : IsUnit (d : ZMod (4 * c)) := (ZMod.isUnit_iff_coprime d (4 * c)).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq, jacobiChar, MulChar.ofUnitHom_coe]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    have hval : u.val.val = d % (4 * c) := by
      rw [hu_eq, ZMod.val_natCast]
    have hodd : Odd d := odd_of_coprime_four_mul hcop
    rw [hval, ← jacobiSym.mod_right' c hodd]
  · rw [if_neg hcop]
    refine MulChar.map_nonunit _ ?_
    rwa [ZMod.isUnit_iff_coprime]

private lemma odd_prime_dvd_conductor {c p : ℕ} (hc : 0 < c) (hcsf : Squarefree c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : p ∣ c) :
    p ∣ (jacobiChar c hc).conductor := by
  have : NeZero (4 * c) := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c', hc'⟩ := hpc
  have hc'_pos : 0 < c' := by
    by_contra h
    have : c' = 0 := by omega
    rw [this, mul_zero] at hc'
    omega
  have hp_not_dvd : ¬ p ∣ c' := by
    intro hdv
    have hsq : p * p ∣ c := by
      obtain ⟨k, hk⟩ := hdv
      exact ⟨k, by rw [hc', hk]; ring⟩
    exact hp.not_isUnit (hcsf p hsq)
  have hcop_pc' : Nat.Coprime p c' := (hp.coprime_iff_not_dvd).mpr hp_not_dvd
  have hcop_p4c' : Nat.Coprime p (4 * c') := by
    refine Nat.Coprime.mul_right ?_ hcop_pc'
    have h2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact h2.pow_right 2
  have hringChar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨r0, hr0⟩ := quadraticChar_exists_neg_one (F := ZMod p) hringChar
  have hr0_ne : r0 ≠ 0 := by
    intro h0
    rw [h0, MulChar.map_zero] at hr0
    norm_num at hr0
  let r : ℕ := r0.val
  have hr_cop : Nat.Coprime r p := by
    have hlt : r < p := ZMod.val_lt r0
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => hr0_ne ((ZMod.val_eq_zero r0).mp h))
    exact (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hr_pos hlt) |>.symm
  let cr := Nat.chineseRemainder hcop_p4c' r 1
  let d : ℕ := cr.val
  have hd_mod_p_nat : d % p = r := by
    have h1 : d % p = r % p := cr.property.1
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt r0)] at h1
  have hd_mod_4c'_nat : d % (4 * c') = 1 := by
    have h2 : d % (4 * c') = 1 % (4 * c') := cr.property.2
    rwa [Nat.mod_eq_of_lt (by omega : 1 < 4 * c')] at h2
  have hd_mod_p : (d : ZMod p) = r0 := by
    rw [← ZMod.natCast_mod, hd_mod_p_nat]
    exact ZMod.natCast_zmod_val r0
  have hd_mod_4c' : (d : ZMod (4 * c')) = 1 := by
    rw [← ZMod.natCast_mod, hd_mod_4c'_nat, Nat.cast_one]
  have hd_mod_4 : d % 4 = 1 := by
    have h4 : 4 ∣ 4 * c' := ⟨c', rfl⟩
    have := Nat.mod_mod_of_dvd d h4
    omega
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have hd_cop_p : Nat.Coprime d p := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hd_mod_p_nat]
    exact hr_cop.gcd_eq_one
  have hd_cop_4c' : Nat.Coprime d (4 * c') := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hd_mod_4c'_nat]
    simp
  have h4c_eq : 4 * c = p * (4 * c') := by rw [hc']; ring
  have hd_cop_4c : Nat.Coprime d (4 * c) := by
    rw [h4c_eq]
    exact hd_cop_p.mul_right hd_cop_4c'
  have hJp : jacobiSym (p : ℤ) d = -1 := by
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hd_mod_4,
      ← jacobiSym.legendreSym.to_jacobiSym p (d : ℤ), legendreSym]
    change quadraticChar (ZMod p) ((d : ℤ) : ZMod p) = -1
    rw [Int.cast_natCast, hd_mod_p]
    exact hr0
  have hJc' : jacobiSym (c' : ℤ) d = 1 := by
    by_cases hev : Even c'
    · obtain ⟨c'', hc''⟩ := hev
      have hc''_odd : Odd c'' := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨k, hk⟩ := hnot
        have h4dvd : 2 * 2 ∣ c := ⟨p * k, by rw [hc', hc'', hk]; ring⟩
        exact Nat.prime_two.not_isUnit (hcsf 2 h4dvd)
      have h8 : 8 ∣ 4 * c' := ⟨c'', by rw [hc'']; ring⟩
      have hd_mod_8 : d % 8 = 1 := by
        have := Nat.mod_mod_of_dvd d h8
        omega
      have hJ2 : jacobiSym (2 : ℤ) d = 1 := by
        have hd_mod_2 : d % 2 = 1 := by omega
        rw [jacobiSym.at_two hd_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hd_mod_8, hd_mod_2]
      have hJc'' : jacobiSym (c'' : ℤ) d = 1 := by
        by_cases hc''1 : c'' = 1
        · subst hc''1; simp
        · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hc''_odd hd_mod_4,
            jacobiSym.mod_left]
          have hdvd : c'' ∣ 4 * c' := ⟨8, by rw [hc'']; ring⟩
          have hd_mod_c'' : (d : ℤ) % (c'' : ℤ) = 1 := by
            have h1 : d % c'' = 1 % c'' := by
              rw [← Nat.mod_mod_of_dvd d hdvd, hd_mod_4c'_nat]
            have hc''_gt : 1 < c'' := by
              have : c'' ≠ 0 := by
                intro h0; rw [h0] at hc''; omega
              omega
            rw [Nat.mod_eq_of_lt hc''_gt] at h1
            exact_mod_cast h1
          rw [hd_mod_c'', jacobiSym.one_left]
      have hmul : (c' : ℤ) = (2 : ℤ) * (c'' : ℤ) := by omega
      rw [hmul, jacobiSym.mul_left, hJ2, hJc'', mul_one]
    · have hc'_odd : Odd c' := Nat.not_even_iff_odd.mp hev
      by_cases hc'1 : c' = 1
      · subst hc'1; simp
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hc'_odd hd_mod_4,
          jacobiSym.mod_left]
        have hdvd : c' ∣ 4 * c' := ⟨4, by ring⟩
        have hd_mod_c' : (d : ℤ) % (c' : ℤ) = 1 := by
          have h1 : d % c' = 1 % c' := by
            rw [← Nat.mod_mod_of_dvd d hdvd, hd_mod_4c'_nat]
          have hc'_gt : 1 < c' := by omega
          rw [Nat.mod_eq_of_lt hc'_gt] at h1
          exact_mod_cast h1
        rw [hd_mod_c', jacobiSym.one_left]
  have hchi_d : jacobiChar c hc (d : ZMod (4 * c)) = -1 := by
    rw [jacobiChar_apply_nat hc d, if_pos hd_cop_4c]
    have hmul : (c : ℤ) = (p : ℤ) * (c' : ℤ) := by exact_mod_cast hc'
    rw [hmul, jacobiSym.mul_left, hJp, hJc']
    norm_num
  by_contra hp_ndvd
  let q := (jacobiChar c hc).conductor
  have hq_dvd : q ∣ p * (4 * c') := by
    rw [← h4c_eq]
    exact (jacobiChar c hc).conductor_dvd_level
  have hcop_pq : Nat.Coprime p q :=
    (hp.coprime_iff_not_dvd).mpr hp_ndvd
  have hq_dvd_4c' : q ∣ 4 * c' := hcop_pq.symm.dvd_of_dvd_mul_left hq_dvd
  have hdvd4c' : 4 * c' ∣ 4 * c := by rw [h4c_eq]; exact dvd_mul_left _ _
  have hfac : (jacobiChar c hc).FactorsThrough (4 * c') :=
    ((jacobiChar c hc).mem_conductorSet_iff_conductor_dvd hdvd4c').mpr hq_dvd_4c'
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := jacobiChar c hc) hdvd4c').mp hfac
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d (4 * c)).mpr hd_cop_4c
  have hu_map : u ∈ (ZMod.unitsMap hdvd4c').ker := by
    rw [MonoidHom.mem_ker]
    ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, Units.val_one]
    rw [hu, map_natCast, hd_mod_4c']
  have hchi_one : jacobiChar c hc u = 1 := by
    have hmem : u ∈ (jacobiChar c hc).toUnitHom.ker := hker hu_map
    rw [MonoidHom.mem_ker] at hmem
    have hval := congrArg Units.val hmem
    simpa [MulChar.toUnitHom_eq] using hval
  rw [hu, hchi_d] at hchi_one
  norm_num at hchi_one

private lemma jacobiChar_ne_one {c : ℕ} (hc2 : 2 ≤ c) (hcsf : Squarefree c) :
    jacobiChar c (by omega) ≠ 1 := by
  have : NeZero (4 * c) := ⟨by omega⟩
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ c
  · obtain ⟨p, hp, hp2, hpc⟩ := hodd
    have hpdvd := odd_prime_dvd_conductor (by omega) hcsf hp hp2 hpc
    intro h1
    have hcond : (jacobiChar c (by omega)).conductor = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
    rw [hcond] at hpdvd
    exact hp.ne_one (Nat.dvd_one.mp hpdvd)
  · push Not at hodd
    have hc_eq : c = 2 := by
      have h2dvd : 2 ∣ c := by
        obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
        by_contra h2
        exact hodd p hp (fun he => h2 (he ▸ hpc)) hpc
      obtain ⟨k, hk⟩ := h2dvd
      by_cases hk1 : k = 1
      · omega
      · exfalso
        have hk0 : k ≠ 0 := fun h0 => by rw [h0] at hk; omega
        obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
        have hpc : p ∣ c := dvd_trans hpk ⟨2, by omega⟩
        by_cases hp2 : p = 2
        · subst hp2
          obtain ⟨m, hm⟩ := hpk
          exact Nat.prime_two.not_isUnit (hcsf 2 ⟨m, by rw [hk, hm]; ring⟩)
        · exact hodd p hp hp2 hpc
    subst hc_eq
    intro h1
    have h3 : jacobiChar 2 (by norm_num) ((3 : ℕ) : ZMod (4 * 2)) = 1 := by
      rw [h1]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 (4 * 2)).mpr (by decide))
    rw [jacobiChar_apply_nat (by norm_num) 3, if_pos (by decide : Nat.Coprime 3 (4 * 2))] at h3
    have hJ : jacobiSym ((2 : ℕ) : ℤ) 3 = -1 := by
      rw [Nat.cast_ofNat, jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    rw [hJ] at h3
    norm_num at h3

private lemma sum_moebius_divisors_eq (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℂ) = if n = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h1
  have hsum :
      ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then 0 else 1 : ℕ) : ℤ) =
      ∑ k ∈ n.divisors, ArithmeticFunction.moebius k := by
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.moebius a * ((if b = 0 then 0 else 1 : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    have hk_le : k ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hk)
    have hdiv_ne : n / k ≠ 0 := (Nat.div_pos hk_le hk_pos).ne'
    simp [hdiv_ne]
  rw [hsum] at h1
  have hcast := congrArg (Int.cast (R := ℂ)) h1
  simpa using hcast

private lemma moebius_coprime_sum {q r : ℕ} (hr : 0 < r) (ψ : DirichletCharacter ℂ q) (Y : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (if Nat.Coprime d r then ψ (d : ZMod q) else 0) =
      ∑ k ∈ r.divisors,
        (ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
          ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q) := by
  have hstep1 :
      ∑ d ∈ Finset.Icc 1 Y, (if Nat.Coprime d r then ψ (d : ZMod q) else 0) =
        ∑ d ∈ Finset.Icc 1 Y,
          ∑ k ∈ r.divisors,
            if k ∣ d then (ArithmeticFunction.moebius k : ℂ) * ψ (d : ZMod q) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hgcd_pos : 0 < Nat.gcd d r := Nat.gcd_pos_of_pos_right d hr
    have hfilt : r.divisors.filter (fun k => k ∣ d) = (Nat.gcd d r).divisors := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hkr, _⟩, hkd⟩
        exact ⟨Nat.dvd_gcd hkd hkr, hgcd_pos.ne'⟩
      · rintro ⟨hkg, _⟩
        exact ⟨⟨dvd_trans hkg (Nat.gcd_dvd_right d r), hr.ne'⟩,
          dvd_trans hkg (Nat.gcd_dvd_left d r)⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_moebius_divisors_eq _ hgcd_pos]
    by_cases hcop : Nat.Coprime d r
    · rw [if_pos hcop, if_pos hcop.gcd_eq_one, one_mul]
    · rw [if_neg hcop, if_neg (fun h => hcop h), zero_mul]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => d / k) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    have hkle : k ≤ d := Nat.le_of_dvd (by omega) hd.2
    exact ⟨Nat.div_pos hkle hk_pos, Nat.div_le_div_right hd.1.2⟩
  · intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
    have h1 := Nat.mul_div_cancel' hd1.2
    have h2 := Nat.mul_div_cancel' hd2.2
    rw [← h1, ← h2, heq]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    refine ⟨k * t, ?_, Nat.mul_div_cancel_left t hk_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right k t⟩
    calc k * t ≤ k * (Y / k) := Nat.mul_le_mul_left k ht.2
      _ ≤ Y := Nat.mul_div_le Y k
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hmul : (d : ZMod q) = (k : ZMod q) * ((d / k : ℕ) : ZMod q) := by
      have := Nat.mul_div_cancel' hd.2
      conv_lhs => rw [← this]
      push_cast
      rfl
    rw [hmul, map_mul]
    ring

private lemma divisors_card_prod_primes_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors.card ≤ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun he => hps (he ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm]
    have h2p : 2 ≤ p := hp.two_le
    exact Nat.mul_le_mul h2p (ih hs)

private lemma nat_log_four_mul_le (a : ℕ) (ha : 0 < a) :
    Nat.log 2 (4 * a) + 1 ≤ 3 * (Nat.log 2 a + 1) := by
  have h4 : 4 * a = a * 2 * 2 := by ring
  rw [h4, Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)]
  omega

private lemma real_sqrt_le_two_nat_sqrt (a : ℕ) (ha : 0 < a) :
    Real.sqrt (a : ℝ) ≤ 2 * (Nat.sqrt a : ℝ) := by
  have hs_pos : 1 ≤ Nat.sqrt a := Nat.sqrt_pos.mpr ha
  have hlt : a < (Nat.sqrt a + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt a
  have hle : a ≤ (2 * Nat.sqrt a) ^ 2 := by nlinarith
  have hle_r : (a : ℝ) ≤ ((2 * Nat.sqrt a : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
  calc Real.sqrt (a : ℝ)
      ≤ Real.sqrt (((2 * Nat.sqrt a : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_r
    _ = ((2 * Nat.sqrt a : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    _ = 2 * (Nat.sqrt a : ℝ) := by push_cast; ring

end Erdos1003R3H1Proof

open Erdos1003R3H1Proof

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R3.H1 := by
  refine ⟨24, ?_⟩
  intro a Y ha heven hns
  obtain ⟨b, c, hb_pos, hc_pos, hcsf, ha_eq⟩ := exists_sq_mul_squarefree a ha
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by omega
    rw [hc1, mul_one, sq] at ha_eq
    exact hns ⟨b, ha_eq⟩
  have : NeZero (4 * c) := ⟨by omega⟩
  let χ := jacobiChar c hc_pos
  have hχ_ne : χ ≠ 1 := jacobiChar_ne_one hc2 hcsf
  let q := χ.conductor
  have hq_dvd : q ∣ 4 * c := χ.conductor_dvd_level
  have hq_ne0 : q ≠ 0 := χ.conductor_ne_zero
  have hq_ne1 : q ≠ 1 := fun h1 => hχ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hq2 : 2 ≤ q := by omega
  have : NeZero q := ⟨hq_ne0⟩
  let ψ : DirichletCharacter ℂ q := χ.primitiveCharacter
  have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let Sb : Finset ℕ := (2 * b).primeFactors.filter (fun p => ¬ p ∣ q)
  let r : ℕ := ∏ p ∈ Sb, p
  have hSb_prime : ∀ p ∈ Sb, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (hSb_prime p hp).pos
  have hr_dvd_2b : r ∣ 2 * b := by
    have hsub : Sb ⊆ (2 * b).primeFactors := Finset.filter_subset _ _
    have h1 : ∏ p ∈ Sb, p ∣ ∏ p ∈ (2 * b).primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact dvd_trans h1 (Nat.prod_primeFactors_dvd (2 * b))
  have hr_div_le : r.divisors.card ≤ 2 * b :=
    (divisors_card_prod_primes_le hSb_prime).trans (Nat.le_of_dvd (by omega) hr_dvd_2b)
  have hpoint : ∀ d ∈ Finset.Icc 1 Y,
      (jacobiSym (a : ℤ) d : ℂ) = if Nat.Coprime d r then ψ (d : ZMod q) else 0 := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hd_ne0 : d ≠ 0 := by omega
    have : NeZero d := ⟨hd_ne0⟩
    by_cases hcop_4cb : Nat.Coprime d (4 * c * b)
    · have hcop_4c : Nat.Coprime d (4 * c) := hcop_4cb.coprime_dvd_right (dvd_mul_right _ _)
      have hcop_b : Nat.Coprime d b := hcop_4cb.coprime_dvd_right (dvd_mul_left _ _)
      have hcop_2b : Nat.Coprime d (2 * b) := by
        have h2 : Nat.Coprime d 2 := hcop_4c.coprime_dvd_right ⟨2 * c, by ring⟩
        exact h2.mul_right hcop_b
      have hcop_r : Nat.Coprime d r := hcop_2b.coprime_dvd_right hr_dvd_2b
      rw [if_pos hcop_r]
      have hJac : jacobiSym (a : ℤ) d = jacobiSym (c : ℤ) d := by
        have ha_z : (a : ℤ) = (b : ℤ) ^ 2 * (c : ℤ) := by exact_mod_cast ha_eq
        rw [ha_z, jacobiSym.mul_left, jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop_b.symm.gcd_eq_one), one_mul]
      rw [hJac]
      have hχd : χ (d : ZMod (4 * c)) = (jacobiSym (c : ℤ) d : ℂ) := by
        rw [jacobiChar_apply_nat hc_pos d, if_pos hcop_4c]
      rw [← hχd]
      have hcop_int : IsCoprime (d : ℤ) ((4 * c : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
        exact hcop_4c
      simpa using (χ.primitiveCharacter_apply_of_isCoprime hcop_int).symm
    · have hJ0 : jacobiSym (a : ℤ) d = 0 := by
        rw [jacobiSym.eq_zero_iff_not_coprime]
        intro hg
        have hcop_a : Nat.Coprime d a := by
          have hg' : a.gcd d = 1 := by simpa [Int.gcd_natCast_natCast] using hg
          exact (Nat.coprime_iff_gcd_eq_one.mpr hg').symm
        have h2a : 2 ∣ a := even_iff_two_dvd.mp heven
        have hcop_2 : Nat.Coprime d 2 := hcop_a.coprime_dvd_right h2a
        have hcop_c : Nat.Coprime d c := hcop_a.coprime_dvd_right ⟨b ^ 2, by rw [ha_eq]; ring⟩
        have hcop_b : Nat.Coprime d b := hcop_a.coprime_dvd_right ⟨b * c, by rw [ha_eq]; ring⟩
        have hcop_4 : Nat.Coprime d 4 := hcop_2.pow_right 2
        exact hcop_4cb ((hcop_4.mul_right hcop_c).mul_right hcop_b)
      rw [hJ0, Int.cast_zero]
      by_cases hcop_r : Nat.Coprime d r
      · rw [if_pos hcop_r]
        suffices hnotq : ¬ Nat.Coprime d q by
          symm
          refine MulChar.map_nonunit ψ ?_
          rwa [ZMod.isUnit_iff_coprime]
        intro hcop_q
        apply hcop_4cb
        refine Nat.coprime_of_dvd fun p hp hpd hp4cb => ?_
        by_cases hpq : p ∣ q
        · exact hp.not_dvd_one (hcop_q ▸ Nat.dvd_gcd hpd hpq)
        · have hp2b : p ∣ 2 * b := by
            rcases hp.dvd_mul.mp hp4cb with hp4c | hpb
            · rcases hp.dvd_mul.mp hp4c with hp4 | hpc
              · have hp4' : p ∣ 2 ^ 2 := by simpa using hp4
                have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                  (hp.dvd_of_dvd_pow hp4')
                exact hp2 ▸ dvd_mul_right 2 b
              · by_cases hp2 : p = 2
                · exact hp2 ▸ dvd_mul_right 2 b
                · exact absurd (odd_prime_dvd_conductor hc_pos hcsf hp hp2 hpc) hpq
            · exact dvd_mul_of_dvd_right hpb 2
          have hp_mem : p ∈ Sb := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, hp2b, by omega⟩, hpq⟩
          have hpr : p ∣ r := Finset.dvd_prod_of_mem _ hp_mem
          exact hp.not_dvd_one (hcop_r ▸ Nat.dvd_gcd hpd hpr)
      · rw [if_neg hcop_r]
  have hsum_c :
      ((∑ d ∈ Finset.Icc 1 Y, jacobiSym (a : ℤ) d : ℤ) : ℂ) =
        ∑ k ∈ r.divisors,
          (ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
            ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q) := by
    rw [Int.cast_sum, Finset.sum_congr rfl hpoint, moebius_coprime_sum hr_pos ψ Y]
  have hnorm_bound :
      ‖((∑ d ∈ Finset.Icc 1 Y, jacobiSym (a : ℤ) d : ℤ) : ℂ)‖ ≤
        ((24 * Nat.sqrt a * (Nat.log 2 a + 1) : ℕ) : ℝ) := by
    rw [hsum_c]
    have hq_le_4c : q ≤ 4 * c := Nat.le_of_dvd (by omega) hq_dvd
    have hq_le_4a : q ≤ 4 * a := by
      have hc_le_a : c ≤ a := by
        rw [ha_eq]
        exact Nat.le_mul_of_pos_left c (by positivity)
      omega
    have hlog_q : Nat.log 2 q + 1 ≤ 3 * (Nat.log 2 a + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right hq_le_4a) 1).trans (nat_log_four_mul_le a ha)
    have hsqrt_q : Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (c : ℝ) := by
      calc Real.sqrt (q : ℝ)
          ≤ Real.sqrt ((4 * c : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hq_le_4c)
        _ = Real.sqrt (4 : ℝ) * Real.sqrt (c : ℝ) := by
            push_cast
            exact Real.sqrt_mul (by norm_num) (c : ℝ)
        _ = 2 * Real.sqrt (c : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_a : (b : ℝ) * Real.sqrt (c : ℝ) = Real.sqrt (a : ℝ) := by
      rw [ha_eq]
      push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hstep :
        ‖∑ k ∈ r.divisors,
            (ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
              ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖ ≤
          (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) := by
      calc ‖∑ k ∈ r.divisors,
              (ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
                ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖
          ≤ ∑ k ∈ r.divisors,
              ‖(ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
                ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ r.divisors, (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul]
            have hμ : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
            have hψk : ‖ψ (k : ZMod q)‖ ≤ 1 := ψ.norm_le_one _
            have hmul1 : ‖(ArithmeticFunction.moebius k : ℂ)‖ * ‖ψ (k : ZMod q)‖ ≤ 1 := by
              nlinarith [norm_nonneg (ArithmeticFunction.moebius k : ℂ), norm_nonneg (ψ (k : ZMod q))]
            calc ‖(ArithmeticFunction.moebius k : ℂ)‖ * ‖ψ (k : ZMod q)‖ *
                  ‖∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖
                ≤ 1 * ‖∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖ :=
                  mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _)
              _ = ‖∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖ := one_mul _
              _ ≤ Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ) :=
                  polya_vinogradov_primitive hq2 hψ_prim (Y / k)
        _ = (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (r.divisors.card : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hr_div_le
    have hlog_r : (Nat.log 2 q + 1 : ℝ) ≤ 3 * (Nat.log 2 a + 1 : ℝ) := by exact_mod_cast hlog_q
    have hsqrt_na := real_sqrt_le_two_nat_sqrt a ha
    have hcomb :
        (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) ≤
          24 * (Nat.sqrt a : ℝ) * (Nat.log 2 a + 1 : ℝ) := by
      have h1 : (r.divisors.card : ℝ) * Real.sqrt (q : ℝ) ≤ 4 * Real.sqrt (a : ℝ) := by
        have h0 : (r.divisors.card : ℝ) * Real.sqrt (q : ℝ) ≤ (2 * (b : ℝ)) * (2 * Real.sqrt (c : ℝ)) :=
          mul_le_mul hcard_r hsqrt_q (Real.sqrt_nonneg _) (by positivity)
        linarith
      have h2 : (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) ≤
          (4 * Real.sqrt (a : ℝ)) * (3 * (Nat.log 2 a + 1 : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul h1 hlog_r (by positivity) (by positivity)
      have h3 : (4 * Real.sqrt (a : ℝ)) * (3 * (Nat.log 2 a + 1 : ℝ)) ≤
          24 * (Nat.sqrt a : ℝ) * (Nat.log 2 a + 1 : ℝ) := by
        have hpos : (0 : ℝ) ≤ (Nat.log 2 a + 1 : ℝ) := by positivity
        nlinarith
      exact h2.trans h3
    calc ‖∑ k ∈ r.divisors,
            (ArithmeticFunction.moebius k : ℂ) * ψ (k : ZMod q) *
              ∑ t ∈ Finset.Icc 1 (Y / k), ψ (t : ZMod q)‖
        ≤ (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (Nat.log 2 q + 1 : ℝ)) := hstep
      _ ≤ 24 * (Nat.sqrt a : ℝ) * (Nat.log 2 a + 1 : ℝ) := hcomb
      _ = ((24 * Nat.sqrt a * (Nat.log 2 a + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [Complex.norm_intCast] at hnorm_bound
  exact_mod_cast hnorm_bound
