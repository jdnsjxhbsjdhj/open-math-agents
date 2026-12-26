import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Theorem 4.2; the passage from moduli to primitive moduli as in Davenport, Multiplicative
-- Number Theory, Ch. 28.
-- Credit: @bigdegenenergy

/-!
The step is the large-conductor range `cond χ > N ^ (2 ε)` of the primitive core. It sums
`‖ψ(x, χ*)‖ / φ(q)` over the moduli `q` (multiples of `q₀`, coprime to `Z`) and the characters
`χ` mod `q`. Every character `χ` mod `q` of conductor `d` is `changeLevel` of exactly one
primitive character mod `d`, and `χ*` is that character. So the sum is a sum over primitive
characters `ψ` mod `d`, with the weight `∑ 1 / φ(q)` over the multiples `q < M` of
`lcm(d, q₀)`. This file makes that step.

* `H1` (primitive moduli) is the estimate for
  `∑_{d} (∑_{ψ primitive mod d} ‖ψ(x, ψ)‖) / φ(lcm(d, q₀))` over the
  `d > max((log N) ^ B, N ^ (2 ε))` with `lcm(d, q₀) < M` coprime to `Z`. This is the form in
  which the multiplicative large sieve applies.
* `H2` is the elementary bound `∑_{q < M, m ∣ q} 1 / φ(q) ≤ (1 + log M) ^ 2 / φ(m)`.

`main` applies `H1` with `C + 2` and uses `(1 + log M) ^ 2 ≤ 9 (log N) ^ 2`.
`H1` is not stronger than the step: the term `q = lcm(d, q₀)` of the step already contains
every primitive `ψ` mod `d` (as `changeLevel ψ`), and distinct `(d, ψ)` give distinct `χ`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped Classical in
/-- Large-conductor Bombieri-Vinogradov over primitive moduli, for every `B` and `Z`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ B Z : ℕ,
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun d : ℕ => 0 < d ∧ Nat.lcm d q₀ < ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ ∧
                      Nat.Coprime (Nat.lcm d q₀) Z ∧ log (N : ℝ) ^ B < (d : ℝ) ∧
                      (N : ℝ) ^ (2 * ε) < (d : ℝ)),
                  (∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    ((Nat.lcm d q₀).totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

/-- The reciprocal totients of the multiples of `q₀` below `M`. -/
def H2 : Prop :=
  ∀ q₀ : ℕ, 0 < q₀ → ∀ M : ℕ, 0 < M →
    (∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
        (1 : ℝ) / (q.totient : ℝ)) ≤
      (1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ)

lemma prim_apply {d : ℕ} (ψ : DirichletCharacter ℂ d) (hψ : ψ.IsPrimitive) (a : ℤ) :
    ψ.primitiveCharacter (a : ZMod ψ.conductor) = ψ (a : ZMod d) := by
  by_cases ha : IsCoprime a (d : ℤ)
  · exact DirichletCharacter.primitiveCharacter_apply_of_isCoprime ψ ha
  · rw [(DirichletCharacter.apply_eq_zero_iff ψ a).mpr ha]
    apply (DirichletCharacter.apply_eq_zero_iff _ a).mpr
    rw [(DirichletCharacter.isPrimitive_def ψ).mp hψ]
    exact ha

lemma g_changeLevel {d q : ℕ} [NeZero q] (hdq : d ∣ q) (ψ : DirichletCharacter ℂ d)
    (hψ : ψ.IsPrimitive) (x : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 x,
        (DirichletCharacter.changeLevel hdq ψ).primitiveCharacter
          (n : ZMod (DirichletCharacter.changeLevel hdq ψ).conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ =
      ‖∑ n ∈ Finset.Icc 1 x, ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := by
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  have h1 := DirichletCharacter.primitiveCharacter_changeLevel_apply hdq ψ (n : ℤ)
  have h2 := prim_apply ψ hψ (n : ℤ)
  simp only [Int.cast_natCast] at h1 h2
  rw [h1, h2]

open scoped Classical in
lemma fiber_le {q d : ℕ} [NeZero q] (hdq : d ∣ q) (F : Finset (DirichletCharacter ℂ q))
    (x : ℕ) :
    ∑ χ ∈ F.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
      ‖∑ n ∈ Finset.Icc 1 x, χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
    ∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 x, ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := by
  have : NeZero d := ⟨fun h => by
    subst h
    exact NeZero.ne q (Nat.eq_zero_of_zero_dvd hdq)⟩
  have hsub : F.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d) ⊆
      (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive).image
        (DirichletCharacter.changeLevel (R := ℂ) hdq) := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    have h : χ.FactorsThrough d := by
      rw [← hχ.2]
      exact DirichletCharacter.factorsThrough_conductor χ
    have h4 : DirichletCharacter.changeLevel hdq h.χ₀ = χ := h.eq_changeLevel.symm
    refine Finset.mem_image.mpr ⟨h.χ₀, ?_, h4⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h3 := DirichletCharacter.conductor_changeLevel (χ := h.χ₀) hdq
    rw [h4] at h3
    rw [DirichletCharacter.isPrimitive_def, ← h3, hχ.2]
  calc _ ≤ ∑ χ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive).image
          (DirichletCharacter.changeLevel (R := ℂ) hdq),
        ‖∑ n ∈ Finset.Icc 1 x, χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_image (fun a _ b _ hab => DirichletCharacter.changeLevel_injective hdq hab)]
        apply Finset.sum_congr rfl
        intro ψ hψ
        exact g_changeLevel hdq ψ (Finset.mem_filter.mp hψ).2 x

open scoped Classical in
lemma core (h2 : H2) (q₀ : ℕ) (hq₀ : 0 < q₀) (Z x M : ℕ) (hM : 0 < M) (T U : ℝ) :
    (∑ q ∈ ((Finset.range M).filter
          (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
          (fun q : ℕ => T < (q : ℝ)),
        (∑ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
            fun χ : DirichletCharacter ℂ q => T < (χ.conductor : ℝ)).filter
            fun χ : DirichletCharacter ℂ q => U < (χ.conductor : ℝ)),
          ‖∑ n ∈ Finset.Icc 1 x,
            χ.primitiveCharacter (n : ZMod χ.conductor) *
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
          (q.totient : ℝ)) ≤
      (1 + log (M : ℝ)) ^ 2 *
        ∑ d ∈ (Finset.range M).filter
            (fun d : ℕ => 0 < d ∧ Nat.lcm d q₀ < M ∧
              Nat.Coprime (Nat.lcm d q₀) Z ∧ T < (d : ℝ) ∧ U < (d : ℝ)),
          (∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 x,
              ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
            ((Nat.lcm d q₀).totient : ℝ) := by
  set D := (Finset.range M).filter
      (fun d : ℕ => 0 < d ∧ Nat.lcm d q₀ < M ∧ Nat.Coprime (Nat.lcm d q₀) Z ∧ T < (d : ℝ) ∧
        U < (d : ℝ)) with hD
  set S := ((Finset.range M).filter
      (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter (fun q : ℕ => T < (q : ℝ))
    with hS
  set G : ℕ → ℝ := fun d => ∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d =>
      ψ.IsPrimitive), ‖∑ n ∈ Finset.Icc 1 x,
        ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ with hG
  have hG0 : ∀ d, 0 ≤ G d := fun d => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hper : ∀ q ∈ S,
      (∑ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
          fun χ : DirichletCharacter ℂ q => T < (χ.conductor : ℝ)).filter
          fun χ : DirichletCharacter ℂ q => U < (χ.conductor : ℝ)),
        ‖∑ n ∈ Finset.Icc 1 x,
          χ.primitiveCharacter (n : ZMod χ.conductor) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) ≤
      ∑ d ∈ D.filter (fun d => d ∣ q), G d := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq1 := Finset.mem_filter.mp hq'.1
    have hqM : q < M := Finset.mem_range.mp hq1.1
    have hqpos : 0 < q := hq1.2.1
    have : NeZero q := ⟨hqpos.ne'⟩
    have hmaps : ∀ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
        fun χ : DirichletCharacter ℂ q => T < (χ.conductor : ℝ)).filter
        fun χ : DirichletCharacter ℂ q => U < (χ.conductor : ℝ)),
        χ.conductor ∈ D.filter (fun d => d ∣ q) := by
      intro χ hχ
      have hχU := (Finset.mem_filter.mp hχ).2
      have hχT := (Finset.mem_filter.mp (Finset.mem_filter.mp hχ).1).2
      have hdq : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
      have hlcm : Nat.lcm χ.conductor q₀ ∣ q := Nat.lcm_dvd hdq hq1.2.2.1
      have hlcmle : Nat.lcm χ.conductor q₀ ≤ q := Nat.le_of_dvd hqpos hlcm
      have hdle : χ.conductor ≤ q := Nat.le_of_dvd hqpos hdq
      rw [Finset.mem_filter, hD, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, Nat.pos_of_dvd_of_pos hdq hqpos, by omega,
        Nat.Coprime.coprime_dvd_left hlcm hq1.2.2.2, hχT, hχU⟩, hdq⟩
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps
      (fun χ : DirichletCharacter ℂ q => ‖∑ n ∈ Finset.Icc 1 x,
          χ.primitiveCharacter (n : ZMod χ.conductor) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖)
    have key := (le_of_eq hfib.symm).trans
      (Finset.sum_le_sum (fun d hd => fiber_le (Finset.mem_filter.mp hd).2 _ x))
    convert key using 2 <;> first | rfl | (ext; simp only [Finset.mem_filter])
  have hstep1 : (∑ q ∈ S,
        (∑ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
            fun χ : DirichletCharacter ℂ q => T < (χ.conductor : ℝ)).filter
            fun χ : DirichletCharacter ℂ q => U < (χ.conductor : ℝ)),
          ‖∑ n ∈ Finset.Icc 1 x,
            χ.primitiveCharacter (n : ZMod χ.conductor) *
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
          (q.totient : ℝ)) ≤
      ∑ q ∈ S, (∑ d ∈ D.filter (fun d => d ∣ q), G d) / (q.totient : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact div_le_div_of_nonneg_right (hper q hq) (Nat.cast_nonneg _)
  refine le_trans hstep1 ?_
  have hswap : ∑ q ∈ S, (∑ d ∈ D.filter (fun d => d ∣ q), G d) / (q.totient : ℝ) =
      ∑ d ∈ D, G d * ∑ q ∈ S.filter (fun q => d ∣ q), (1 : ℝ) / (q.totient : ℝ) := by
    have e1 : ∀ q ∈ S, (∑ d ∈ D.filter (fun d => d ∣ q), G d) / (q.totient : ℝ) =
        ∑ d ∈ D, (if d ∣ q then G d * ((1 : ℝ) / (q.totient : ℝ)) else 0) := by
      intro q _
      rw [Finset.sum_div, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs
      · ring
      · simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    exact (Finset.sum_filter _ _).symm
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  have hdpos : 0 < d := hd'.2.1
  have hlpos : 0 < Nat.lcm d q₀ := Nat.lcm_pos hdpos hq₀
  have hsub : S.filter (fun q => d ∣ q) ⊆
      (Finset.range M).filter (fun q : ℕ => 0 < q ∧ Nat.lcm d q₀ ∣ q) := by
    intro q hq
    have h3 := Finset.mem_filter.mp hq
    have h4 := Finset.mem_filter.mp (Finset.mem_filter.mp h3.1).1
    rw [Finset.mem_filter]
    exact ⟨h4.1, h4.2.1, Nat.lcm_dvd h3.2 h4.2.2.1⟩
  have hb : ∑ q ∈ S.filter (fun q => d ∣ q), (1 : ℝ) / (q.totient : ℝ) ≤
      (1 + log (M : ℝ)) ^ 2 / ((Nat.lcm d q₀).totient : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))) (h2 _ hlpos M hM)
  have hmul := mul_le_mul_of_nonneg_left hb (hG0 d)
  calc G d * ∑ q ∈ S.filter (fun q => d ∣ q), (1 : ℝ) / (q.totient : ℝ)
      ≤ G d * ((1 + log (M : ℝ)) ^ 2 / ((Nat.lcm d q₀).totient : ℝ)) := hmul
    _ = (1 + log (M : ℝ)) ^ 2 * (G d / ((Nat.lcm d q₀).totient : ℝ)) := by ring

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 δ hδ hδ2 C hC
  obtain ⟨ε₁, hε₁, h1⟩ := h1 δ hδ hδ2 (C + 2) (by linarith)
  refine ⟨ε₁, hε₁, fun ε hε hεlt => ?_⟩
  obtain ⟨K, N₀, h1⟩ := h1 ε hε hεlt
  refine ⟨9 * K, max N₀ 3, fun N hN B Z q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hsum := h1 N hN0 B Z q₀ hq₀ hq₀N hq₀p x hx1 hx2
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero hq₀.ne_zero
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN0r : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hQpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2 - δ) := Real.rpow_pos_of_pos hN0r _
  have hMpos : 0 < ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ := Nat.ceil_pos.mpr hQpos
  have hcore := core h2 q₀ hq₀pos Z x ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ hMpos
    (log (N : ℝ) ^ B) ((N : ℝ) ^ (2 * ε))
  refine le_trans hcore ?_
  have hQN : (N : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (N : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (N : ℝ))
      (by linarith : (1 : ℝ) / 2 - δ ≤ 1)
    rwa [Real.rpow_one] at this
  have hMle : ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have := Nat.ceil_lt_add_one hQpos.le
    linarith
  have hM1 : (1 : ℝ) ≤ ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ) := by exact_mod_cast hMpos
  have hlogM0 : 0 ≤ log ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ) := Real.log_nonneg hM1
  have hlogM : log ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ) ≤ 2 * log (N : ℝ) := by
    have h3 := Real.log_le_log (by linarith) hMle
    rw [Real.log_mul (by norm_num) (by linarith)] at h3
    have h4 : log (2 : ℝ) ≤ log (N : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsq : (1 + log ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ)) ^ 2 ≤
      9 * log (N : ℝ) ^ 2 := by
    have h5 : 1 + log ((⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ : ℕ) : ℝ) ≤ 3 * log (N : ℝ) := by
      linarith
    nlinarith
  have hA0 : 0 ≤ ∑ d ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
        (fun d : ℕ => 0 < d ∧ Nat.lcm d q₀ < ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ ∧
          Nat.Coprime (Nat.lcm d q₀) Z ∧ log (N : ℝ) ^ B < (d : ℝ) ∧
          (N : ℝ) ^ (2 * ε) < (d : ℝ)),
        (∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 x,
            ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
          ((Nat.lcm d q₀).totient : ℝ) :=
    Finset.sum_nonneg (fun d _ => div_nonneg
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₀pos
  have hL0 : (0 : ℝ) < log (N : ℝ) := by linarith
  have hLC : 0 < log (N : ℝ) ^ C := Real.rpow_pos_of_pos hL0 C
  have hLC2 : log (N : ℝ) ^ (C + 2) = log (N : ℝ) ^ C * log (N : ℝ) ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  rw [hLC2] at hsum
  have hR : K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ) ^ C * log (N : ℝ) ^ 2)) *
      (9 * log (N : ℝ) ^ 2) = 9 * K * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by
    have e1 : (q₀.totient : ℝ) * (log (N : ℝ) ^ C * log (N : ℝ) ^ 2) ≠ 0 :=
      (mul_pos hP (mul_pos hLC (pow_pos hL0 2))).ne'
    have e2 : (q₀.totient : ℝ) * log (N : ℝ) ^ C ≠ 0 := (mul_pos hP hLC).ne'
    rw [div_mul_eq_mul_div, div_eq_div_iff e1 e2]
    ring
  rw [← hR]
  calc _ ≤ (9 * log (N : ℝ) ^ 2) * (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
        (fun d : ℕ => 0 < d ∧ Nat.lcm d q₀ < ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊ ∧
          Nat.Coprime (Nat.lcm d q₀) Z ∧ log (N : ℝ) ^ B < (d : ℝ) ∧
          (N : ℝ) ^ (2 * ε) < (d : ℝ)),
        (∑ ψ ∈ (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 x,
            ψ (n : ZMod d) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
          ((Nat.lcm d q₀).totient : ℝ)) := mul_le_mul_of_nonneg_right hsq hA0
    _ ≤ (9 * log (N : ℝ) ^ 2) *
        (K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ) ^ C * log (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
