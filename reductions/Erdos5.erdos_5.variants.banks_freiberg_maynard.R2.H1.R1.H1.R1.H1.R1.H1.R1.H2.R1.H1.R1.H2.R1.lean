import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- of step Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2
-- Source: Davenport, Multiplicative Number Theory, Chapter 28 (the small conductors in the
-- proof of the Bombieri-Vinogradov theorem).
-- Credit: @bigdegenenergy

/-!
The step bounds the nonprincipal characters of conductor at most `T = (log N) ^ B` over the
moduli `q > T` with `q₀ ∣ q`. It splits into three parts.

* `H1` is the Siegel-Walfisz theorem in class form. It is word for word the hypothesis `H1` of
  reduction `...R1.H1.R2.H1.R1.H1.R1`, which is proved, so this leaf ports by rename.
* `H2` is the character bound for one modulus. A character of conductor `d ≤ T` is induced by
  a primitive character mod `d` (at most `T ^ 2` choices). The primitive character is
  nonprincipal, so its sum of `ψ(x; d, a)` is a sum of the class errors (at most `T E`). The
  induced character differs only at the prime powers dividing `q` (at most `q log x`).
* `H3` is the bound `∑_{q₀ ∣ q < M} 1 / φ(q) ≤ (1 + log M) ^ 2 / φ(q₀)`, from
  `φ(q₀ m) ≥ φ(q₀) φ(m)` and `m / φ(m) ≤ τ(m)`.

`main` applies `H1` with `A = 3 B + 2 + ⌈C⌉`. The term `T ^ 3 E` sums by `H3` to
`27 K N / (φ(q₀) (log N) ^ C)`. The term `T ^ 2 q log x` sums to at most
`M ^ 2 T ^ 2 log x / φ(q₀)` with `M ≤ 2 N ^ (1/2 - δ)`, which is at most
`N / (φ(q₀) (log N) ^ C)` once `8 (log N) ^ (2 B + 1 + C) ≤ N ^ (2 δ)`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-- Siegel-Walfisz: for moduli `q ≤ (log x) ^ A` the primes weighted by the von Mangoldt
function are equidistributed in the reduced classes up to `K x / (log x) ^ A`. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ (K : ℝ) (x₀ : ℕ), ∀ x : ℕ, x₀ ≤ x → ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ log (x : ℝ) ^ A → ∀ a : ℕ, Nat.Coprime a q →
      |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
          ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
        ≤ K * (x : ℝ) / log (x : ℝ) ^ A

open scoped Classical in
/-- One modulus: the nonprincipal characters of conductor at most `T`, given the class errors
`E` for all moduli `d ≤ T`. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ x : ℕ, ∀ T E : ℝ, 1 ≤ T → 0 ≤ E →
    (∀ d : ℕ, 0 < d → (d : ℝ) ≤ T → ∀ a : ℕ, Nat.Coprime a d →
      |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a % d),
          ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (d.totient : ℝ)| ≤ E) →
    (∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
        fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)),
      ‖∑ n ∈ Finset.Icc 1 x,
        χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) ≤
      T ^ 3 * E + T ^ 2 * ((q : ℝ) * log (x : ℝ))

/-- The reciprocal totients of the multiples of `q₀` below `M`. -/
def H3 : Prop :=
  ∀ q₀ : ℕ, 0 < q₀ → ∀ M : ℕ, 0 < M →
    (∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
        (1 : ℝ) / (q.totient : ℝ)) ≤
      (1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ)

lemma eventually_logpow (r δ : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 8 * log (N : ℝ) ^ r ≤ (N : ℝ) ^ (2 * δ) := by
  have h := (isLittleO_log_rpow_rpow_atTop r (by linarith : (0 : ℝ) < 2 * δ)).def
    (by norm_num : (0 : ℝ) < 1 / 8)
  have h2 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (h.and h2))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h3, h4⟩ := hN₁ N hN
  have hL : 0 ≤ log (N : ℝ) := Real.log_nonneg h4
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h3
  linarith

/-- The Siegel-Walfisz term. -/
lemma term_one (L Lx K X N lm CC : ℝ) (B c : ℕ) (hL : 1 ≤ L) (hLx : L ≤ Lx) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hX3 : X ≤ 3 * N) (hlm0 : 0 ≤ lm) (hlm : lm ≤ 3 * L) (hCC : 0 < CC)
    (hCCc : CC ≤ L ^ c) :
    (L ^ B) ^ 3 * (K * X / Lx ^ (B + B + B + 2 + c)) * lm ^ 2 ≤ 27 * K * N / CC := by
  have hL0 : 0 < L := by linarith
  have hLx0 : 0 < Lx := by linarith
  have hN : 0 ≤ N := by linarith
  have hA : L ^ (B + B + B + 2 + c) ≤ Lx ^ (B + B + B + 2 + c) :=
    pow_le_pow_left₀ hL0.le hLx _
  have hApos : 0 < L ^ (B + B + B + 2 + c) := pow_pos hL0 _
  have h1 : K * X / Lx ^ (B + B + B + 2 + c) ≤ K * (3 * N) / L ^ (B + B + B + 2 + c) :=
    div_le_div₀ (mul_nonneg hK (by linarith)) (mul_le_mul_of_nonneg_left hX3 hK) hApos hA
  have h2 : lm ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hlm0 hlm 2
  have hLB : 0 ≤ (L ^ B) ^ 3 := by positivity
  have hq1 : 0 ≤ K * X / Lx ^ (B + B + B + 2 + c) :=
    div_nonneg (mul_nonneg hK hX) (pow_nonneg hLx0.le _)
  have h3 : (L ^ B) ^ 3 * (K * X / Lx ^ (B + B + B + 2 + c)) * lm ^ 2 ≤
      (L ^ B) ^ 3 * (K * (3 * N) / L ^ (B + B + B + 2 + c)) * (3 * L) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hLB) h2 (pow_nonneg hlm0 2)
      (mul_nonneg hLB (div_nonneg (mul_nonneg hK (by linarith)) hApos.le))
  have hc : 0 < L ^ c := pow_pos hL0 c
  have h4 : (L ^ B) ^ 3 * (K * (3 * N) / L ^ (B + B + B + 2 + c)) * (3 * L) ^ 2 =
      27 * K * N / L ^ c := by
    rw [pow_add]
    field_simp
    ring
  have h5 : 27 * K * N / L ^ c ≤ 27 * K * N / CC :=
    div_le_div_of_nonneg_left (by positivity) hCC hCCc
  linarith

/-- The prime powers that divide the moduli. -/
lemma term_two (M R L Lx CC W N : ℝ) (B : ℕ) (hM0 : 0 ≤ M) (hMR : M ≤ 2 * R) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hLx0 : 0 ≤ Lx) (hLx : Lx ≤ 2 * L) (hCC : 0 < CC)
    (hW : 8 * L ^ (2 * B + 1) * CC ≤ W) (hRW : R * R * W = N) :
    M * ((L ^ B) ^ 2 * (M * Lx)) ≤ N / CC := by
  rw [le_div_iff₀ hCC]
  have hL0 : 0 < L := by linarith
  have hM2 : M * M ≤ (2 * R) * (2 * R) := mul_le_mul hMR hMR hM0 (by linarith)
  have hT : 0 ≤ (L ^ B) ^ 2 := by positivity
  have hb : (L ^ B) ^ 2 * Lx * CC ≤ (L ^ B) ^ 2 * (2 * L) * CC := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLx hT) hCC.le
  calc M * ((L ^ B) ^ 2 * (M * Lx)) * CC = (M * M) * ((L ^ B) ^ 2 * Lx * CC) := by ring
    _ ≤ ((2 * R) * (2 * R)) * ((L ^ B) ^ 2 * (2 * L) * CC) :=
        mul_le_mul hM2 hb (by positivity) (by positivity)
    _ = R * R * (8 * L ^ (2 * B + 1) * CC) := by ring
    _ ≤ R * R * W := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = N := hRW

open scoped Classical in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3
  intro δ hδ hδ2 C hC B ε hε
  obtain ⟨K₁, x₀, hsw⟩ := h1 (B + B + B + 2 + ⌈C⌉₊)
  obtain ⟨N₁, hN₁⟩ := eventually_logpow (((2 * B + 1 : ℕ) : ℝ) + C) δ hδ
  refine ⟨27 * max K₁ 0 + 1, max N₁ (max x₀ 3),
    fun N hN Z q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hx0 : x₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hL1 : 1 ≤ log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hxr : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx3 : (x : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hx2
  have hLx : log (N : ℝ) ≤ log (x : ℝ) := Real.log_le_log (by linarith) hxr
  have hLx2 : log (x : ℝ) ≤ 2 * log (N : ℝ) := by
    have h := Real.log_le_log (by linarith) hx3
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have h3 : log (3 : ℝ) ≤ log (N : ℝ) := Real.log_le_log (by norm_num) hN3r
    linarith
  have hLx0 : 0 ≤ log (x : ℝ) := by linarith
  have hK0 : 0 ≤ max K₁ 0 := le_max_right _ _
  have hT1 : (1 : ℝ) ≤ log (N : ℝ) ^ B := one_le_pow₀ hL1
  have hE0 : 0 ≤ max K₁ 0 * (x : ℝ) / log (x : ℝ) ^ (B + B + B + 2 + ⌈C⌉₊) :=
    div_nonneg (mul_nonneg hK0 (Nat.cast_nonneg _)) (pow_nonneg hLx0 _)
  have hSW : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ log (N : ℝ) ^ B → ∀ a : ℕ, Nat.Coprime a d →
      |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a % d),
          ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (d.totient : ℝ)| ≤
        max K₁ 0 * (x : ℝ) / log (x : ℝ) ^ (B + B + B + 2 + ⌈C⌉₊) := by
    intro d hd hdT a ha
    have hdA : (d : ℝ) ≤ log (x : ℝ) ^ (B + B + B + 2 + ⌈C⌉₊) := by
      calc (d : ℝ) ≤ log (N : ℝ) ^ B := hdT
        _ ≤ log (x : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hLx B
        _ ≤ log (x : ℝ) ^ (B + B + B + 2 + ⌈C⌉₊) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    refine le_trans (hsw x (le_trans hx0 hx1) d hd hdA a ha) ?_
    apply div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg x))
    exact pow_nonneg hLx0 _
  have hRpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2 - δ) := Real.rpow_pos_of_pos (by linarith) _
  have hMpos : 0 < ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ := Nat.ceil_pos.mpr hRpos
  have hR1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hMR : (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
    have := Nat.ceil_lt_add_one hRpos.le
    linarith
  have hRN : (N : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (N : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (N : ℝ))
      (by linarith : (1 : ℝ) / 2 - δ ≤ 1)
    rwa [Real.rpow_one] at this
  have hM1 : (0 : ℝ) < (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ) := by exact_mod_cast hMpos
  have hlogM : 1 + log (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ) ≤ 3 * log (N : ℝ) := by
    have h := Real.log_le_log hM1 (le_trans hMR (by linarith :
      2 * (N : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ 2 * (N : ℝ)))
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have : log (2 : ℝ) < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlogM0 : 0 ≤ 1 + log (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hMpos : (1 : ℝ) ≤ (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ))
    linarith
  have hq0 : 0 < q₀ := Nat.pos_of_ne_zero hq₀.ne_zero
  have hP : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hCC : 0 < log (N : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) C
  have hCCc : log (N : ℝ) ^ C ≤ log (N : ℝ) ^ ⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil C)
  have hW : 8 * log (N : ℝ) ^ (2 * B + 1) * log (N : ℝ) ^ C ≤ (N : ℝ) ^ (2 * δ) := by
    have h := hN₁ N hN1
    rw [Real.rpow_add (by linarith), Real.rpow_natCast] at h
    linarith
  have hRW : (N : ℝ) ^ ((1 : ℝ) / 2 - δ) * (N : ℝ) ^ ((1 : ℝ) / 2 - δ) *
      (N : ℝ) ^ (2 * δ) = (N : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
      show (1 : ℝ) / 2 - δ + ((1 : ℝ) / 2 - δ) + 2 * δ = 1 by ring, Real.rpow_one]
  have t1 := term_one (log (N : ℝ)) (log (x : ℝ)) (max K₁ 0) (x : ℝ) (N : ℝ)
    (1 + log (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ)) (log (N : ℝ) ^ C) B ⌈C⌉₊
    hL1 hLx hK0 (Nat.cast_nonneg _) hx3 hlogM0 hlogM hCC hCCc
  have t2 := term_two (⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℝ) ((N : ℝ) ^ ((1 : ℝ) / 2 - δ))
    (log (N : ℝ)) (log (x : ℝ)) (log (N : ℝ) ^ C) ((N : ℝ) ^ (2 * δ)) (N : ℝ) B
    hM1.le hMR hRpos.le hL1 hLx0 hLx2 hCC hW hRW
  set M := ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ with hMdef
  set T := log (N : ℝ) ^ B with hTdef
  set E := max K₁ 0 * (x : ℝ) / log (x : ℝ) ^ (B + B + B + 2 + ⌈C⌉₊) with hEdef
  have hsub : ((Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
      (fun q : ℕ => T < (q : ℝ)) ⊆ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q) := by
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩
  have hT0 : 0 ≤ T := by linarith
  calc _ ≤ ∑ q ∈ ((Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
          (fun q : ℕ => T < (q : ℝ)),
          (T ^ 3 * E + T ^ 2 * ((q : ℝ) * log (x : ℝ))) / (q.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        exact div_le_div_of_nonneg_right (h2 q hq'.1 x T E hT1 hE0 hSW) (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
          (T ^ 3 * E + T ^ 2 * ((q : ℝ) * log (x : ℝ))) / (q.totient : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro q _ _
        exact div_nonneg (add_nonneg (mul_nonneg (pow_nonneg hT0 3) hE0)
          (mul_nonneg (pow_nonneg hT0 2) (mul_nonneg (Nat.cast_nonneg _) hLx0)))
          (Nat.cast_nonneg _)
    _ = T ^ 3 * E * ∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
          (1 : ℝ) / (q.totient : ℝ) +
        ∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
          T ^ 2 * ((q : ℝ) * log (x : ℝ)) / (q.totient : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [add_div]
        ring
    _ ≤ T ^ 3 * E * ((1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ)) +
        ∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
          T ^ 2 * ((M : ℝ) * log (x : ℝ)) / (q₀.totient : ℝ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left (h3 q₀ hq0 M hMpos)
          (mul_nonneg (pow_nonneg hT0 3) hE0))
        apply Finset.sum_le_sum
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        obtain ⟨hqM, hqpos, hqdvd⟩ := hq
        have hφ : (q₀.totient : ℝ) ≤ (q.totient : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hqpos) (Nat.totient_dvd_of_dvd hqdvd)
        have hqM' : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM.le
        apply div_le_div₀ (mul_nonneg (pow_nonneg hT0 2) (mul_nonneg (Nat.cast_nonneg _) hLx0))
          ?_ hP hφ
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqM' hLx0) (pow_nonneg hT0 2)
    _ ≤ T ^ 3 * E * ((1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ)) +
        (M : ℝ) * (T ^ 2 * ((M : ℝ) * log (x : ℝ)) / (q₀.totient : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine add_le_add le_rfl ?_
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg (pow_nonneg hT0 2)
          (mul_nonneg (Nat.cast_nonneg _) hLx0)) hP.le)
        have hc : ((Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q)).card ≤ M := by
          have := Finset.card_filter_le (Finset.range M) (fun q : ℕ => 0 < q ∧ q₀ ∣ q)
          rwa [Finset.card_range] at this
        exact_mod_cast hc
    _ = (T ^ 3 * E * (1 + log (M : ℝ)) ^ 2 + (M : ℝ) * (T ^ 2 * ((M : ℝ) * log (x : ℝ)))) /
          (q₀.totient : ℝ) := by ring
    _ ≤ (27 * max K₁ 0 * (N : ℝ) / log (N : ℝ) ^ C + (N : ℝ) / log (N : ℝ) ^ C) /
          (q₀.totient : ℝ) := div_le_div_of_nonneg_right (add_le_add t1 t2) hP.le
    _ = (27 * max K₁ 0 + 1) * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by
        field_simp

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
