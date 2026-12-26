import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2`
(Hecke 1926 modularity of definite binary theta series for imaginary quadratic fields) to four
independent, classical pillars:

1. `H1`: Ideal-class and ray-class decomposition of the ideal-norm sum
   `a_n(χ) = ∑_{N(J) = n} χ(J)` into a finite linear combination of representation counts of
   positive-definite integral binary quadratic forms `Q_i(u, v) = a_i u² + b_i u v + c_i v²` of
   discriminant `discr F < 0` with `(ℤ/mℤ)ˣ`-equivariant congruence weights modulo `m = N(𝔣)`.
2. `H2`: Central-character extension via Dirichlet's theorem on primes in arithmetic progressions
   and quadratic reciprocity: for every `d : ℤ` coprime to `12 * |discr F| * N(𝔣)`,
   `sgn(d) * jacobiSym (discr F) |d| * χ((d)) = χ_{-3}(d)`.
3. `H3`: Weight-1 modularity and `Γ₀(4 |D| m²)` transformation law (via 2D Poisson summation) of
   congruence binary theta series `θ_{Q, h, m}` for positive-definite integral binary quadratic
   forms `Q(u, v) = a u² + b u v + c v²` (`a > 0`, `D = b² - 4ac < 0`).
4. `H4`: Hecke (1926) cuspidality criterion: a weight-1 modular form on `Γ₁(K)` whose `q`-expansion
   equals the theta series of a non-self-conjugate finite-order ray class character (`χ ≠ χ ∘ σ_O`)
   of an imaginary quadratic field vanishes at every cusp of `Γ₁(K)`.

Unconditionally in `main`, we:
- lift each congruence binary theta series from `Γ₁(4 |D| m²)` to `Γ₁(12 |D| m²)`;
- assemble `f₁` as the weighted linear combination over ideal classes and residue classes mod `m`;
- prove the exact `Γ₀(12 |D| m²)` nebentypus `χ_{-3}(γ 1 1)` by reindexing `h ↦ (γ 0 0) • h` on
  `ZMod m × ZMod m`, applying `H1`'s equivariance and `H2`'s central-character cancellation;
- verify the exact `q`-expansion coefficient identity via linearity of `ModularForm.qExpansionAddHom`
  and `ModularForm.qExpansion_smul`;
- promote `f₁` from `ModularForm` to `CuspForm` using `H4`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Real CongruenceSubgroup Matrix.SpecialLinearGroup NumberField UpperHalfPlane
open scoped Classical ModularForm MatrixGroups

section Helpers

private lemma gamma1_le_of_dvd {K₀ K : ℕ} (h : K₀ ∣ K) : Gamma1 K ≤ Gamma1 K₀ := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨ha, hd, hc⟩ := hγ
  have hmap : ∀ x : ℤ, (x : ZMod K) = 1 → (x : ZMod K₀) = 1 := by
    intro x hx
    have h1 := congrArg (ZMod.castHom h (ZMod K₀)) hx
    simpa [map_intCast, map_one] using h1
  have hmap0 : ∀ x : ℤ, (x : ZMod K) = 0 → (x : ZMod K₀) = 0 := by
    intro x hx
    have h0 := congrArg (ZMod.castHom h (ZMod K₀)) hx
    simpa [map_intCast, map_zero] using h0
  exact ⟨hmap _ ha, hmap _ hd, hmap0 _ hc⟩

private lemma gamma0_le_of_dvd {K₀ K : ℕ} (h : K₀ ∣ K) : Gamma0 K ≤ Gamma0 K₀ := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  have h0 := congrArg (ZMod.castHom h (ZMod K₀)) hγ
  simpa [map_intCast, map_zero] using h0

private def liftGamma1 {K₀ K : ℕ} [NeZero K₀] [NeZero K] (h : K₀ ∣ K)
    (f : ModularForm ((Gamma1 K₀).map (mapGL ℝ)) 1) :
    ModularForm ((Gamma1 K).map (mapGL ℝ)) 1 where
  toFun := f
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    exact f.slash_action_eq' (mapGL ℝ γ) ⟨γ, gamma1_le_of_dvd h hγ, rfl⟩
  holo' := f.holo'
  bdd_at_cusps' {c} hc := by
    have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    have hc0 : IsCusp c ((Gamma1 K₀).map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hcSL
    exact f.bdd_at_cusps' hc0

private lemma liftGamma1_coe {K₀ K : ℕ} [NeZero K₀] [NeZero K] (h : K₀ ∣ K)
    (f : ModularForm ((Gamma1 K₀).map (mapGL ℝ)) 1) :
    ((liftGamma1 h f : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1) : ℍ → ℂ) = (f : ℍ → ℂ) :=
  rfl

private lemma slash_SL_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun z : ℍ => ∑ i ∈ s, F i z) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ∑ i ∈ s, ((F i ∣[(1 : ℤ)] mapGL ℝ γ) τ) := by
  change ((fun z : ℍ => ∑ i ∈ s, F i z) ∣[(1 : ℤ)] γ) τ = ∑ i ∈ s, ((F i ∣[(1 : ℤ)] γ) τ)
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul]

private lemma slash_SL_smul (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun z : ℍ => c * f z) ∣[(1 : ℤ)] mapGL ℝ γ) τ = c * ((f ∣[(1 : ℤ)] mapGL ℝ γ) τ) := by
  change ((fun z : ℍ => c * f z) ∣[(1 : ℤ)] γ) τ = c * ((f ∣[(1 : ℤ)] γ) τ)
  simp only [ModularForm.SL_slash_apply, mul_assoc]

private lemma coe_finset_sum_modularForm {Γ : Subgroup (GL (Fin 2) ℝ)} {ι : Type*}
    (s : Finset ι) (F : ι → ModularForm Γ 1) (τ : ℍ) :
    ((∑ i ∈ s, F i : ModularForm Γ 1) : ℍ → ℂ) τ = ∑ i ∈ s, (F i : ℍ → ℂ) τ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ModularForm.add_apply, ih]

private lemma gamma0_mul_mod_eq_one {K m : ℕ} (hmK : m ∣ K) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 K) :
    (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m) = 1 := by
  have hcK : (γ 1 0 : ZMod K) = 0 := Gamma0_mem.mp hγ
  have hcm : (γ 1 0 : ZMod m) = 0 := by
    have h0 := congrArg (ZMod.castHom hmK (ZMod m)) hcK
    simpa [map_intCast, map_zero] using h0
  have hdet : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod m) = 1 := by
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    rw [h]
    simp
  push_cast at hdet
  simpa [hcm] using hdet

private lemma gamma0_gcd_d_eq_one {K M : ℕ} (hMK : M ∣ K) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 K) :
    Int.gcd (γ 1 1) M = 1 := by
  have hcK : ((K : ℤ) ∣ γ 1 0) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) K).mp (Gamma0_mem.mp hγ)
  have hcM : ((M : ℤ) ∣ γ 1 0) := dvd_trans (Int.ofNat_dvd.mpr hMK) hcK
  obtain ⟨q, hq⟩ := hcM
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have hcop : IsCoprime (γ 1 1) (M : ℤ) :=
    ⟨γ 0 0, -(γ 0 1 * q), by linear_combination hdet + γ 0 1 * hq⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

end Helpers

section Hypotheses

/-- Pillar 1 (Ray-class ideal-to-quadratic-form decomposition): for any imaginary quadratic field
`F` with nontrivial automorphism `σ_F`, `σ_O`-invariant nonzero ideal `𝔣` of norm `m`, and
non-self-conjugate finite-order ray class character `χ` modulo `𝔣`, the ideal norm sum
`∑_{N(J)=n} χ(J)` decomposes into a finite weighted sum of congruence representation counts of
positive-definite integral binary quadratic forms of discriminant `discr F < 0` with
`(ℤ/mℤ)ˣ`-equivariant weights. -/
def H1 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ∀ (h𝔣_bot : 𝔣 ≠ ⊥),
      𝔣.map σ_O = 𝔣 → χ ⊤ = 1 → χ ⊥ = 0 →
      (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
      (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
      (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1) →
      (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
      (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) →
      let m : ℕ := Ideal.absNorm 𝔣
      letI : NeZero m := ⟨mt Ideal.absNorm_eq_zero_iff.mp h𝔣_bot⟩
      ∃ (k : ℕ) (a b c : Fin k → ℤ) (w : Fin k → ZMod m × ZMod m → ℂ),
        (∀ i : Fin k, 0 < a i ∧ b i ^ 2 - 4 * a i * c i = discr F ∧
          b i ^ 2 - 4 * a i * c i < 0) ∧
        (∀ (i : Fin k) (d : ℤ), d ≠ 0 → Int.gcd d m = 1 → ∀ h : ZMod m × ZMod m,
          w i ((d : ZMod m) * h.1, (d : ZMod m) * h.2) =
            χ (Ideal.span {(d : 𝓞 F)}) * w i h) ∧
        (∀ n : ℕ,
          (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) =
            ∑ i : Fin k, ∑ h : ZMod m × ZMod m,
              w i h * (Nat.card {v : ℤ × ℤ //
                (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
                a i * v.1 ^ 2 + b i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ))

/-- Pillar 2 (Central-character extension from primes to all coprime integers via Dirichlet's
theorem and quadratic reciprocity): if a ray class character `χ` modulo `𝔣` of an imaginary
quadratic field `F` satisfies `χ((p)) = χ_F(p) * χ_{-3}(p)` at all primes `p ∤ 3 |discr F| N(𝔣)`,
then `sgn(d) * jacobiSym (discr F) |d| * χ((d)) = χ_{-3}(d)` for every integer `d` coprime to
`12 * |discr F| * N(𝔣)`. -/
def H2 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F]
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) →
    𝔣 ≠ ⊥ → χ ⊤ = 1 → χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1)) →
    ∀ d : ℤ, Int.gcd d (12 * (discr F).natAbs * Ideal.absNorm 𝔣) = 1 →
      ((if 0 < d then (1 : ℂ) else -1) * (jacobiSym (discr F) d.natAbs : ℂ)) *
        χ (Ideal.span {(d : 𝓞 F)}) =
        if d % 3 = 1 then (1 : ℂ) else -1

/-- Pillar 3 (Modularity of positive-definite binary congruence theta series): for any
positive-definite integral binary quadratic form `Q(u, v) = a u² + b u v + c v²` (`a > 0`,
`D = b² - 4ac < 0`) and modulus `m > 0`, the congruence theta series
`θ_h(τ) = ∑_{v ≡ h (mod m)} q^{Q(v)}` define weight-1 modular forms on `Γ₁(4 |D| m²)` transforming
under `γ ∈ Γ₀(4 |D| m²)` by `sgn(γ 1 1) * jacobiSym D |γ 1 1| * θ_{(γ 0 0) h}`. -/
def H3 : Prop :=
  ∀ (a b c : ℤ), 0 < a → b ^ 2 - 4 * a * c < 0 →
    ∀ (m : ℕ), 0 < m →
      let D : ℤ := b ^ 2 - 4 * a * c
      let K₀ : ℕ := 4 * D.natAbs * m ^ 2
      ∃ θ : ZMod m × ZMod m → ModularForm ((Gamma1 K₀).map (mapGL ℝ)) 1,
        (∀ (h : ZMod m × ZMod m) (γ : SL(2, ℤ)), γ ∈ Gamma0 K₀ → ∀ τ : ℍ,
          ((θ h : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym D (γ 1 1).natAbs : ℂ)) *
              θ ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2) τ) ∧
        (∀ (h : ZMod m × ZMod m) (n : ℕ),
          (UpperHalfPlane.qExpansion 1 (θ h)).coeff n =
            (Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a * v.1 ^ 2 + b * v.1 * v.2 + c * v.2 ^ 2 = (n : ℤ)} : ℂ))

/-- Pillar 4 (Hecke 1926 cuspidality criterion): if a weight-1 modular form on `Γ₁(K)` has
`q`-expansion equal to the theta series `∑_J χ(J) q^{N(J)}` of a non-self-conjugate finite-order
ray class character `χ` (`χ ≠ χ ∘ σ_O`) of an imaginary quadratic field `F`, then it vanishes at
every cusp of `Γ₁(K)`. -/
def H4 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    𝔣 ≠ ⊥ → 𝔣.map σ_O = 𝔣 → χ ⊤ = 1 → χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) →
    ∀ (K : ℕ), 0 < K →
      ∀ (f₁ : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1),
        (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁).coeff n =
          ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) →
        ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 K).map (mapGL ℝ)) → c.IsZeroAt f₁ 1

end Hypotheses

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 F _ σ_F 𝔣 χ hrank himag hσ_ne σ_O h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp
    hχ_root hχ_nsc hχ_ray hχ_cent
  set m : ℕ := Ideal.absNorm 𝔣 with hm_def
  have hm_ne : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔣_bot
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  haveI : NeZero m := ⟨hm_ne⟩
  obtain ⟨k, a, b, c, w, hforms, hweq, hcoeff_decomp⟩ :=
    h1 F σ_F 𝔣 χ hrank himag hσ_ne h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_nsc
      hχ_ray
  have hD_neg : discr F < 0 := by
    by_cases hk : k = 0
    · exfalso
      have h1_sum := hcoeff_decomp 1
      have hfin0 : IsEmpty (Fin k) := hk ▸ Fin.isEmpty
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1_sum
      have htop_unique :
          (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = 1}, χ J.1) = 1 := by
        letI : Unique {J : Ideal (𝓞 F) // Ideal.absNorm J = 1} :=
          { default := ⟨⊤, Ideal.absNorm_top⟩
            uniq := fun ⟨J, hJ⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hJ) }
        rw [tsum_fintype, Fintype.sum_unique]
        exact hχ_top
      rw [htop_unique] at h1_sum
      exact one_ne_zero h1_sum
    · have hi : 0 < k := Nat.pos_of_ne_zero hk
      have h0 := hforms ⟨0, hi⟩
      rw [← h0.2.1]
      exact h0.2.2
  have hD_pos : 0 < (discr F).natAbs := Int.natAbs_pos.mpr hD_neg.ne
  set K₀ : ℕ := 4 * (discr F).natAbs * m ^ 2 with hK₀_def
  set K : ℕ := 12 * (discr F).natAbs * m ^ 2 with hK_def
  have hK₀_pos : 0 < K₀ := by positivity
  have hK_pos : 0 < K := by positivity
  haveI : NeZero K₀ := ⟨hK₀_pos.ne'⟩
  haveI : NeZero K := ⟨hK_pos.ne'⟩
  have hK₀K : K₀ ∣ K := ⟨3, by rw [hK₀_def, hK_def]; ring⟩
  have hdivK : (3 * (discr F).natAbs * m) ∣ K := ⟨4 * m, by rw [hK_def]; ring⟩
  have h12divK : (12 * (discr F).natAbs * m) ∣ K := ⟨m, by rw [hK_def]; ring⟩
  have hmK : m ∣ K := ⟨12 * (discr F).natAbs * m, by rw [hK_def]; ring⟩
  have hθ_all : ∀ i : Fin k,
      ∃ θ : ZMod m × ZMod m → ModularForm ((Gamma1 K₀).map (mapGL ℝ)) 1,
        (∀ (h : ZMod m × ZMod m) (γ : SL(2, ℤ)), γ ∈ Gamma0 K₀ → ∀ τ : ℍ,
          ((θ h : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym (discr F) (γ 1 1).natAbs : ℂ)) *
              θ ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2) τ) ∧
        (∀ (h : ZMod m × ZMod m) (n : ℕ),
          (UpperHalfPlane.qExpansion 1 (θ h)).coeff n =
            (Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + b i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ)) := by
    intro i
    obtain ⟨ha, hdisc, hneg⟩ := hforms i
    have haux : ∀ (D : ℤ), b i ^ 2 - 4 * a i * c i = D →
        ∃ θ : ZMod m × ZMod m → ModularForm ((Gamma1 (4 * D.natAbs * m ^ 2)).map (mapGL ℝ)) 1,
          (∀ (h : ZMod m × ZMod m) (γ : SL(2, ℤ)), γ ∈ Gamma0 (4 * D.natAbs * m ^ 2) → ∀ τ : ℍ,
            ((θ h : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
              ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym D (γ 1 1).natAbs : ℂ)) *
                θ ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2) τ) ∧
          (∀ (h : ZMod m × ZMod m) (n : ℕ),
            (UpperHalfPlane.qExpansion 1 (θ h)).coeff n =
              (Nat.card {v : ℤ × ℤ //
                (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
                a i * v.1 ^ 2 + b i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ)) := by
      intro D hD
      subst hD
      exact h3 (a i) (b i) (c i) ha hneg m hm_pos
    exact haux (discr F) hdisc
  choose θ hθ_trans hθ_q using hθ_all
  let f₁_mod : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1 :=
    ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h • liftGamma1 hK₀K (θ i h)
  have hf₁_apply : ∀ τ : ℍ,
      (f₁_mod : ℍ → ℂ) τ = ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) τ := by
    intro τ
    dsimp only [f₁_mod]
    rw [coe_finset_sum_modularForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_finset_sum_modularForm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ModularForm.smul_apply, smul_eq_mul, liftGamma1_coe]
  have hf₁_slash : ∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
      ((f₁_mod : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁_mod τ := by
    intro γ hγ τ
    have hγ₀ : γ ∈ Gamma0 K₀ := gamma0_le_of_dvd hK₀K hγ
    have hmul_mod : (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m) = 1 := gamma0_mul_mod_eq_one hmK hγ
    have hgcd_m : Int.gcd (γ 1 1) m = 1 := gamma0_gcd_d_eq_one hmK hγ
    have hgcd_12 : Int.gcd (γ 1 1) (12 * (discr F).natAbs * m) = 1 :=
      gamma0_gcd_d_eq_one h12divK hγ
    have hγd_ne : γ 1 1 ≠ 0 := by
      intro h0
      rw [h0, Int.gcd_zero_left] at hgcd_12
      have h1 : 12 * (discr F).natAbs * m = 1 := by
        simpa [Int.natAbs_mul] using hgcd_12
      have hge : 12 ≤ 12 * (discr F).natAbs * m := by nlinarith
      omega
    have hcent := h2 F 𝔣 χ hrank himag h𝔣_bot hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_ray
      hχ_cent (γ 1 1) hgcd_12
    have hfun_eq : (f₁_mod : ℍ → ℂ) =
        fun z : ℍ => ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) z :=
      funext hf₁_apply
    rw [hfun_eq, slash_SL_sum]
    have hinner : ∀ i : Fin k,
        ((fun z : ℍ => ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) z) ∣[(1 : ℤ)]
          mapGL ℝ γ) τ =
          (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) *
            ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) τ := by
      intro i
      rw [slash_SL_sum]
      have hterm : ∀ h : ZMod m × ZMod m,
          ((fun z : ℍ => w i h * (θ i h : ℍ → ℂ) z) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym (discr F) (γ 1 1).natAbs : ℂ)) *
              (w i h * (θ i ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2) : ℍ → ℂ) τ) := by
        intro h
        rw [slash_SL_smul, hθ_trans i h γ hγ₀ τ]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
        { toFun := fun h => ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2)
          invFun := fun h => ((γ 1 1 : ZMod m) * h.1, (γ 1 1 : ZMod m) * h.2)
          left_inv := fun h => by
            ext <;> dsimp <;> rw [← mul_assoc, mul_comm (γ 1 1 : ZMod m), hmul_mod, one_mul]
          right_inv := fun h => by
            ext <;> dsimp <;> rw [← mul_assoc, hmul_mod, one_mul] }
      have hreindex :
          (∑ h : ZMod m × ZMod m, w i h * (θ i (e h) : ℍ → ℂ) τ) =
            ∑ h' : ZMod m × ZMod m, w i (e.symm h') * (θ i h' : ℍ → ℂ) τ := by
        refine Finset.sum_equiv e (by simp) fun h _ => ?_
        rw [e.symm_apply_apply]
      change ((if 0 < γ 1 1 then (1 : ℂ) else -1) * (jacobiSym (discr F) (γ 1 1).natAbs : ℂ)) *
          (∑ h : ZMod m × ZMod m, w i h * (θ i (e h) : ℍ → ℂ) τ) = _
      rw [hreindex]
      have hweq_sum :
          (∑ h' : ZMod m × ZMod m, w i (e.symm h') * (θ i h' : ℍ → ℂ) τ) =
            χ (Ideal.span {(γ 1 1 : 𝓞 F)}) *
              ∑ h' : ZMod m × ZMod m, w i h' * (θ i h' : ℍ → ℂ) τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        change w i ((γ 1 1 : ZMod m) * h'.1, (γ 1 1 : ZMod m) * h'.2) * (θ i h' : ℍ → ℂ) τ = _
        rw [hweq i (γ 1 1) hγd_ne hgcd_m h', mul_assoc]
      rw [hweq_sum, ← mul_assoc, hcent]
    simp_rw [hinner, ← Finset.mul_sum]
  have h1K : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 K]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  have hf₁_q : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁_mod).coeff n =
      ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1 := by
    intro n
    rw [hcoeff_decomp n]
    have hadd : UpperHalfPlane.qExpansion 1 f₁_mod =
        ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h • UpperHalfPlane.qExpansion 1 (θ i h) := by
      let φ := ModularForm.qExpansionAddHom (Γ := (Gamma1 K).map (mapGL ℝ)) (h := 1)
        zero_lt_one h1K 1
      change φ f₁_mod = _
      dsimp only [f₁_mod]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change UpperHalfPlane.qExpansion 1 (w i h • liftGamma1 hK₀K (θ i h)) = _
      rw [ModularForm.qExpansion_smul zero_lt_one h1K]
      rfl
    rw [hadd]
    change (PowerSeries.coeff n) (∑ i : Fin k, ∑ h : ZMod m × ZMod m,
        w i h • UpperHalfPlane.qExpansion 1 (θ i h)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, hθ_q]
  have hf₁_cusps : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 K).map (mapGL ℝ)) →
      c.IsZeroAt f₁_mod 1 :=
    h4 F σ_F 𝔣 χ hrank himag hσ_ne h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_nsc
      hχ_ray K hK_pos f₁_mod hf₁_q
  let f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1 :=
    { toFun := f₁_mod
      slash_action_eq' := f₁_mod.slash_action_eq'
      holo' := f₁_mod.holo'
      zero_at_cusps' := fun hc => hf₁_cusps hc }
  refine ⟨K, hK_pos, hdivK, f₁, fun γ hγ τ => ?_, fun n => ?_⟩
  · exact hf₁_slash γ hγ τ
  · exact hf₁_q n

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
