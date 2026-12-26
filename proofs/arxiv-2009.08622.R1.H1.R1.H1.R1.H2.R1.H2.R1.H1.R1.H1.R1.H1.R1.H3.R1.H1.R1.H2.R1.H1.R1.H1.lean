import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Rank one factor: `x ε = a(x) ε` with `a(x) ∈ K = ℚ(T)`.  Multiply everything by `ε`:
`q₁ = a(e) a(v)²`, `a(e) a(e') = 1`, and `b a(e)`, `b a(e')` are integral over `ℤ[T]`, so lie in
`ℤ[T]` (integrally closed).  Gauss lemma for contents gives the parity. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

open Polynomial
open OMA.S_arxiv_2009_08622

lemma cont_ne {F : ℤ[X]} (h : F ≠ 0) : F.content ≠ 0 := by
  rwa [Ne, Polynomial.content_eq_zero_iff]

lemma pval_cont_zero (p : ℕ) (b : ℤ[X]) (hb : b.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ¬ (p : ℤ) ∣ b.content := by
  intro hd
  apply hb
  rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff] at hd
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd i

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp [Polynomial.smul_eq_C_mul]


lemma nat_val (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem gauss_parity : ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 → ∀ f b : ℤ[X],
    f.map (Int.castRingHom (ZMod p)) ≠ 0 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ h : RatFunc ℚ,
      h ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 3 =
        (q : RatFunc ℚ) ^ 3 * (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) →
      Even (padicValRat p q) := by
  intro p hp q hq f b hf hb h heq
  have := Fact.mk hp
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  set N := h.num with hNdef
  set D := h.denom with hDdef
  set B := b.map (Int.castRingHom ℚ) with hBdef
  set F := f.map (Int.castRingHom ℚ) with hFdef
  have hD : D ≠ 0 := RatFunc.denom_ne_zero h
  have haD : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := by
    intro h0; exact hD (hinj (h0.trans (map_zero _).symm))
  have hh : h = algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D :=
    (RatFunc.num_div_denom h).symm
  have hqC : (q : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (C q) := by
    rw [RatFunc.algebraMap_C]; exact (eq_ratCast RatFunc.C q).symm
  have hx : (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 *
      algebraMap ℚ[X] (RatFunc ℚ) D ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) N ^ 2 := by
    field_simp
  have heq2 : algebraMap ℚ[X] (RatFunc ℚ) (N ^ 2 * B ^ 3) =
      algebraMap ℚ[X] (RatFunc ℚ) (C q ^ 3 * F * D ^ 2) := by
    rw [hh, hqC] at heq
    simp only [map_mul, map_pow]
    linear_combination (algebraMap ℚ[X] (RatFunc ℚ) D ^ 2) * heq -
      (algebraMap ℚ[X] (RatFunc ℚ) B ^ 3) * hx
  have heq3 : N ^ 2 * B ^ 3 = C q ^ 3 * F * D ^ 2 := hinj heq2
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (Polynomial.map_zero _)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (Polynomial.map_zero _)
  have hF0 : F ≠ 0 := fun h0 => hf0 (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    (h0.trans (Polynomial.map_zero _).symm))
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at heq3
    have : C q ^ 3 * F * D ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by rwa [Ne, Polynomial.C_eq_zero])) hF0)
        (pow_ne_zero _ hD)
    exact this heq3.symm
  obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear N
  obtain ⟨m₂, hm₂, D₀, hD₀⟩ := clear D
  have key : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hZ : C (m₂ ^ 2 * (q.den : ℤ) ^ 3) * N₀ ^ 2 * b ^ 3 =
      C (m₁ ^ 2 * q.num ^ 3) * f * D₀ ^ 2 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hN₀, hD₀,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hBdef, ← hFdef, key]
    simp only [map_mul, map_pow]
    linear_combination (C (m₁ : ℚ) ^ 2 * C (m₂ : ℚ) ^ 2 * C (q.den : ℚ) ^ 3) * heq3
  have hN₀0 : N₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hN₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hN0 hN₀.symm
  have hD₀0 : D₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hD₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hD hD₀.symm
  have hc := congrArg (fun P => (Polynomial.content P).natAbs) hZ
  simp only [Polynomial.content_mul, Polynomial.content_C_mul, Polynomial.content_C, pow_succ, pow_zero,
    one_mul, Int.natAbs_mul, ← Int.abs_eq_normalize, Int.natAbs_abs] at hc
  have hden0 : (q.den : ℤ).natAbs ≠ 0 := by simp [q.den_nz]
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have h1 : m₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₁
  have h2 : m₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₂
  have c1 : N₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hN₀0)
  have c2 : D₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hD₀0)
  have c3 : b.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hb0)
  have c4 : f.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hf0)
  have v3 : padicValNat p b.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p b hb (Int.ofNat_dvd_left.mpr hd))
  have v4 : padicValNat p f.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p f hf (Int.ofNat_dvd_left.mpr hd))
  have hv := congrArg (padicValNat p) hc
  have hden1 : q.den ≠ 0 := q.den_nz
  have hm₁' : m₁.natAbs ≠ 0 := h1
  simp only [Int.natAbs_natCast] at hv hden0
  repeat rw [padicValNat.mul (by first | positivity | assumption | simp [*]) (by first | positivity | assumption | simp [*])] at hv
  have hr : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hr, nat_val]
  rw [v3, v4] at hv
  rw [Int.even_iff]
  omega

lemma iota_inj : Function.Injective
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma frac (alg : Algebra ℤ[X] (RatFunc ℚ))
    (halg : algebraMap ℤ[X] (RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :
    IsFractionRing ℤ[X] (RatFunc ℚ) where
  map_units y := by
    rw [halg]
    exact IsUnit.mk0 _ (fun h0 => nonZeroDivisors.ne_zero y.2 (iota_inj (h0.trans (map_zero _).symm)))
  surj z := by
    obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear z.num
    obtain ⟨m₂, hm₂, D₀, hD₀'⟩ := clear z.denom
    have hD : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hD₀ : C (m₁ : ℤ) * D₀ ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
      rw [Polynomial.map_mul, Polynomial.map_C, hD₀', Polynomial.map_zero] at this
      simp only [eq_intCast] at this
      rcases mul_eq_zero.mp this with h | h
      · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₁ h
      · rcases mul_eq_zero.mp h with h | h
        · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₂ h
        · exact hD h
    refine ⟨⟨C m₂ * N₀, ⟨C m₁ * D₀, mem_nonZeroDivisors_of_ne_zero hD₀⟩⟩, ?_⟩
    have hDa : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 := by
      intro h0; exact hD (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
    simp only [halg, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hN₀, hD₀', Int.coe_castRingHom, map_mul]
    nth_rewrite 1 [← RatFunc.num_div_denom z]
    field_simp
  exists_of_eq {x y} h := ⟨1, by rw [halg] at h; simp [iota_inj h]⟩

lemma eval_eps {R K L : Type*} [CommRing R] [CommRing K] [CommRing L] (ι : K →+* L)
    (ψ : R →+* K) (ε z : L) (a : K) (hz : z * ε = ι a * ε) (Q : R[X]) :
    Q.eval₂ (ι.comp ψ) z * ε = ι (Q.eval₂ ψ a) * ε := by
  have hpow : ∀ n : ℕ, z ^ n * ε = ι a ^ n * ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc z ^ (n + 1) * ε = z * (z ^ n * ε) := by ring
        _ = z * (ι a ^ n * ε) := by rw [ih]
        _ = ι a ^ n * (z * ε) := by ring
        _ = ι a ^ (n + 1) * ε := by rw [hz]; ring
  rw [Polynomial.hom_eval₂]
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval₂_add, add_mul, add_mul, hp, hq]
  | monomial n c =>
    rw [eval₂_monomial, eval₂_monomial, mul_assoc, hpow, ← mul_assoc]

lemma cancel {K L : Type*} [Field K] [CommRing L] (ι : K →+* L) (ε : L) (hε0 : ε ≠ 0)
    (a : K) (h : ι a * ε = 0) : a = 0 := by
  by_contra ha
  apply hε0
  have h2 := congrArg (fun y => ι a⁻¹ * y) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, mul_zero] at h2
  exact h2

theorem rank_one : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro P hP g hcard φ p hp ε hε hε0 hε1 hk q₁ q₂ hq₁ hq₂ e e' v b hee hb hi hi' hc
  have hfact := Fact.mk hp
  let ι : RatFunc ℚ →+* AdjoinRoot g := AdjoinRoot.of g
  let ψ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hφ : φ = ι.comp ψ := rfl
  have hk' : ∀ x : AdjoinRoot g, ∃ a : RatFunc ℚ, x * ε = ι a * ε := by
    intro x
    obtain ⟨a, ha⟩ := hk x
    exact ⟨a, by rw [ha, AdjoinRoot.algebraMap_eq]⟩
  obtain ⟨ae, hae⟩ := hk' e
  obtain ⟨ae', hae'⟩ := hk' e'
  obtain ⟨av, hav⟩ := hk' v
  have hqr : ∀ r : ℚ, algebraMap ℚ (AdjoinRoot g) r = ι (r : RatFunc ℚ) := by
    intro r
    rw [show algebraMap ℚ (AdjoinRoot g) = ι.comp (Rat.castHom (RatFunc ℚ)) from
      RingHom.ext_rat _ _]
    rfl
  letI alg1 : Algebra ℤ[X] (RatFunc ℚ) := ψ.toAlgebra
  haveI := frac alg1 rfl
  -- integrality of b a(e) and b a(e')
  have hint : ∀ (z : AdjoinRoot g) (a : RatFunc ℚ), z * ε = ι a * ε → φ.IsIntegralElem z →
      ∃ f : ℤ[X], ψ f = a := by
    intro z a hz hzi
    obtain ⟨Q, hQm, hQ⟩ := hzi
    have h1 := eval_eps ι ψ ε z a hz Q
    rw [← hφ, hQ, zero_mul] at h1
    have h2 := cancel ι ε hε0 _ h1.symm
    have hia : IsIntegral ℤ[X] a := ⟨Q, hQm, h2⟩
    obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hia
    exact ⟨f, hf⟩
  have hbe : φ b * e * ε = ι (ψ b * ae) * ε := by
    rw [mul_assoc, hae, map_mul, hφ]; simp only [RingHom.comp_apply]; ring
  have hbe' : φ b * e' * ε = ι (ψ b * ae') * ε := by
    rw [mul_assoc, hae', map_mul, hφ]; simp only [RingHom.comp_apply]; ring
  obtain ⟨f₁, hf₁⟩ := hint _ _ hbe hi
  obtain ⟨f₂, hf₂⟩ := hint _ _ hbe' hi'
  -- a(e) a(e') = 1
  have hinv : ae * ae' = 1 := by
    have h : ι (ae * ae' - 1) * ε = 0 := by
      rw [map_sub, map_mul, map_one]
      linear_combination (-(ι ae')) * hae - e * hae' + ε * hee
    exact sub_eq_zero.mp (cancel ι ε hε0 _ h)
  -- q₁ = a(e) a(v)²
  have hv2 : v ^ 2 * ε = ι av ^ 2 * ε := by linear_combination (v + ι av) * hav
  have hrhs : e * v ^ 2 * ε = ι ae * ι av ^ 2 * ε := by
    linear_combination e * hv2 + ι av ^ 2 * hae
  have hq : (q₁ : RatFunc ℚ) = ae * av ^ 2 := by
    rw [hqr, hqr] at hc
    have h : ι ((q₁ : RatFunc ℚ) - ae * av ^ 2) * ε = 0 := by
      rw [map_sub, map_mul, map_pow]
      linear_combination ε * hc - (ι (q₁ : RatFunc ℚ) - ι (q₂ : RatFunc ℚ)) * hε + hrhs
    exact sub_eq_zero.mp (cancel ι ε hε0 _ h)
  -- b² = f₁ f₂, so f₂ is nonzero modulo p
  have hψinj : Function.Injective ψ := iota_inj
  have hbb : b ^ 2 = f₁ * f₂ := by
    apply hψinj
    rw [map_pow, map_mul, hf₁, hf₂]
    linear_combination (-(ψ b) ^ 2) * hinv
  have hf₂p : f₂.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    apply hb
    have h3 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hbb
    rw [Polynomial.map_pow, Polynomial.map_mul, h0, mul_zero] at h3
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  have hfp : (f₂ * b ^ 2).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_mul, Polynomial.map_pow]
    exact mul_ne_zero hf₂p (pow_ne_zero _ hb)
  apply gauss_parity p hp q₁ hq₁ (f₂ * b ^ 2) b hfp hb ((q₁ : RatFunc ℚ) * av)
  have hB : (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) = ψ b := rfl
  have hF : (algebraMap ℚ[X] (RatFunc ℚ)) ((f₂ * b ^ 2).map (Int.castRingHom ℚ)) =
      ψ f₂ * ψ b ^ 2 := by
    rw [← map_pow, ← map_mul]; rfl
  rw [hB, hF]
  linear_combination (-((q₁ : RatFunc ℚ) ^ 3) * ψ b ^ 2) * hf₂ -
    ((q₁ : RatFunc ℚ) ^ 2 * ψ b ^ 3 * ae') * hq -
    ((q₁ : RatFunc ℚ) ^ 2 * ψ b ^ 3 * av ^ 2) * hinv

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1.rank_one
