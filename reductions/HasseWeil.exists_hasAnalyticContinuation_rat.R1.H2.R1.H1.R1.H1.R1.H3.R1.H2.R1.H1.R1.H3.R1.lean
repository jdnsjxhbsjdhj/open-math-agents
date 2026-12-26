import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Integral weight-one forms from imprimitive Artin series

Remove all primes in a finite set containing three and the ramified
primes. Choose one Frobenius at each remaining prime. Its characteristic
roots give the local factors of the series. A finite image gives integral
roots, so every coefficient of this series is integral.

The image of order 48 is solvable and complex conjugation has determinant
minus one. The determinant at a good prime is the quadratic character
modulo three. Conjugacy and trivial inertia recover the required trace
for every choice of prime and Frobenius.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/887e081818c0f66a085c9e2d3ff317ea2d53f32c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/182724c6a8fdb11ac08d5ce2e2eda79a7ed0c1b0/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.lean

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

open NumberField
noncomputable section

lemma dp_odd (L : Subfield ℂ) (c : L ≃ₐ[ℚ] L)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ))
    (hs : Complex.I * (Real.sqrt 3 : ℂ) ∈ L)
    (hact : ∀ σ : L ≃ₐ[ℚ] L, (σ ⟨Complex.I * (Real.sqrt 3 : ℂ),hs⟩ : ℂ) =
      Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) :
    Matrix.det (ρ c).1 = -1 := by
  have ht := hact c
  rw [hc] at ht
  change starRingEnd ℂ (Complex.I * (Real.sqrt 3 : ℂ)) = _ at ht
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at ht
  have hn := mul_ne_zero Complex.I_ne_zero (show (Real.sqrt 3 : ℂ) ≠ 0 by norm_num)
  apply mul_right_cancel₀ hn
  rw [neg_one_mul]
  exact ht.symm

private lemma dp_perm_small (X : Type) [Finite X] (h : Nat.card X ≤ 3) :
    Group.IsSolvable (Equiv.Perm X) := by
  classical
  letI := Fintype.ofFinite X
  letI : Group.IsSolvable (alternatingGroup X) :=
    Group.isSolvable_of_comm (alternatingGroup.isMulCommutative_of_card_le_three h).is_comm.comm
  refine Group.isSolvable_of_ker_le_range (alternatingGroup X).subtype Equiv.Perm.sign ?_
  exact (Subgroup.range_subtype (alternatingGroup X)).ge

-- The kernel of the action on the three left cosets of a Sylow 2-subgroup
-- is contained in that subgroup, which is nilpotent.
private lemma dp_order_fortyeight (G : Type) [Group G] [Finite G] (h : Nat.card G = 48) :
    Group.IsSolvable G := by
  have hd : 2 ^ 4 ∣ Nat.card G := by rw [h]; decide
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  letI : Group.IsNilpotent P := (IsPGroup.of_card hP).isNilpotent
  have hc : Nat.card (G ⧸ P) ≤ 3 := by
    rw [← P.index_eq_card]
    have he := P.index_mul_card
    rw [hP, h] at he
    norm_num at he
    omega
  letI : Group.IsSolvable (Equiv.Perm (G ⧸ P)) := dp_perm_small _ hc
  refine Group.isSolvable_of_ker_le_range P.subtype (MulAction.toPermHom G (G ⧸ P)) ?_
  rw [P.range_subtype, ← P.normalCore_eq_ker]
  exact P.normalCore_le

lemma dp_solvable : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  apply dp_order_fortyeight
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  decide

private lemma oct_roots (t d : ℂ) : ∃ a b : ℂ, a+b = t ∧ a*b = d := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4*d) (by decide : 0 < (2 : ℕ))
  refine ⟨(t+z)/2, (t-z)/2, by ring, ?_⟩
  linear_combination -hz / 4

open scoped Pointwise in
lemma oct_conj (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) (P Q : Ideal (integralClosure ℤ L))
    (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (hpP : ((p : ℤ) : integralClosure ℤ L) ∈ P)
    (hpQ : ((p : ℤ) : integralClosure ℤ L) ∈ Q)
    (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
      (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) :
    ∃ g : L ≃ₐ[ℚ] L, ∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
      (y : L) = (g * σ * g⁻¹) (x : L) ∧ y - x ^ p ∈ Q := by
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  letI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (integralClosure ℤ L) :=
    inferInstanceAs (IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L))
  have hi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI : P.IsPrime := hP.isPrime
  haveI : Q.IsPrime := hQ.isPrime
  haveI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hP.ne_top hi).mpr hpP
  haveI : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hQ.ne_top hi).mpr hpQ
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : ℤ)}) P Q (L ≃ₐ[ℚ] L)
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨y, hy, hyP⟩ := hσ (g⁻¹ • x)
  refine ⟨g • y, ?_, ?_⟩
  · exact congrArg g hy
  · have h := Ideal.smul_mem_pointwise_smul g _ P hyP
    rw [hg, smul_sub, smul_pow', smul_inv_smul] at h
    exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88e2d7119b5adda209eeac822a775957b15d5e36/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.lean
private lemma oct_sign (L : Subfield ℂ) [NumberField L] (P : Ideal (𝓞 L))
    (hP : P.IsMaximal) (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpP : (p : 𝓞 L) ∈ P)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ^ p ∈ P)
    (s : L) (hs : s ^ 2 = -3) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (ha : g s = (δ : L) * s) :
    δ = if p % 3 = 1 then 1 else -1 := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hPI : P.LiesOver I :=
    (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hpP)
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hPI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have h3P : (3 : 𝓞 L) ∉ P := by
    intro h
    have h' : (3 : ℤ) ∈ P.under ℤ := by simpa [Ideal.under] using h
    rw [← hPI.over] at h'
    have hd : p ∣ 3 := by
      change (3 : ℤ) ∈ Ideal.span {(p : ℤ)} at h'
      rw [Ideal.mem_span_singleton] at h'
      exact_mod_cast h'
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one)
  let φ := (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toIntAlgHom
  have hφ : φ.IsArithFrobAt P := by
    intro x
    obtain ⟨y, hy, hyP⟩ := hg x
    have he : φ x = y := Subtype.ext hy.symm
    rw [hcard, he]
    exact hyP
  let ζ : L := (-1 + s) / 2
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    dsimp [ζ]
    linear_combination hs / 4
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let z : 𝓞 L := ⟨ζ, IsIntegral.of_pow (R := ℤ) (by decide : 0 < (3 : ℕ))
    (hζ3 ▸ isIntegral_one)⟩
  have hz3 : z ^ 3 = 1 := Subtype.ext hζ3
  have hroot := hφ.apply_of_pow_eq_one hz3 (m := 3) (by simpa using h3P)
  rw [hcard] at hroot
  have hact : g ζ = ζ ^ p := congrArg Subtype.val hroot
  have hg_pos (h : δ = 1) : g ζ = ζ := by
    simp only [ζ, map_div₀, map_add, map_neg, map_one, map_ofNat, ha, h, Int.cast_one, one_mul]
  have hg_neg (h : δ = -1) : g ζ = ζ ^ 2 := by
    simp only [ζ, map_div₀, map_add, map_neg, map_one, map_ofNat, ha, h, Int.cast_neg, Int.cast_one]
    dsimp [ζ] at hζ
    linear_combination -hζ
  have hne : ζ ≠ ζ ^ 2 := by
    intro h
    have hz1 : ζ = 1 := by
      calc
        ζ = ζ * ζ ^ 3 := by rw [hζ3, mul_one]
        _ = ζ ^ 2 * ζ ^ 2 := by ring
        _ = ζ * ζ ^ 2 := by rw [← h]
        _ = 1 := by linear_combination hζ3
    norm_num [hz1] at hζ
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p :=
      fun hd => hp3 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
    have hn : p % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hl := Nat.mod_lt p (by decide : 0 < 3)
    omega
  have hpmod : ζ ^ p = ζ ^ (p % 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hζ3, one_pow, mul_one]
  rw [hpmod] at hact
  rcases hmod with hm | hm
  · rw [if_pos hm]
    rw [hm, pow_one] at hact
    rcases hδ with h | h
    · exact h
    · exact (hne (hact.symm.trans (hg_neg h))).elim
  · rw [if_neg (by omega)]
    rcases hδ with h | h
    · exact (hne ((hg_pos h).symm.trans (hm ▸ hact))).elim
    · exact h

private lemma oct_det (L : Subfield ℂ) [NumberField L] (P : Ideal (𝓞 L))
    (hP : P.IsMaximal) (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpP : (p : 𝓞 L) ∈ P)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ^ p ∈ P)
    (h : Complex.I * (Real.sqrt 3 : ℂ) ∈ L) (z : ℂ)
    (hz : (g ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩ : ℂ) = z * (Complex.I * (Real.sqrt 3 : ℂ))) :
    z = if p % 3 = 1 then 1 else -1 := by
  let s : L := ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩
  have hs : s ^ 2 = -3 := by
    apply Subtype.ext
    change (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -(3 : ℂ)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have he : (g s) ^ 2 = s ^ 2 := by rw [← map_pow, hs, map_neg, map_ofNat]
  have hδ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ g s = (δ : L) * s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
    · exact ⟨1, .inl rfl, by rw [Int.cast_one, one_mul, e]⟩
    · exact ⟨-1, .inr rfl, by rw [Int.cast_neg, Int.cast_one, neg_one_mul, e]⟩
  obtain ⟨δ,hd,hg'⟩ := hδ
  have h' := oct_sign L P hP p hp hp3 hpP g hg s hs δ hd hg'
  have hn : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by norm_num)
  apply mul_right_cancel₀ hn
  rw [← hz]
  change (g s : ℂ) = _
  rw [hg']
  have hcast : (δ : ℂ) = if p % 3 = 1 then 1 else -1 := by
    rw [h']
    split <;> simp
  rw [← hcast]
  exact congrArg (fun t : ℂ => t * (s : ℂ)) (map_intCast L.subtype δ)

private lemma oct_unique (L : Subfield ℂ) (p : ℕ)
    (Q : Ideal (integralClosure ℤ L))
    (hi : ∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
      ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ Q) → τ = 1)
    (g k : L ≃ₐ[ℚ] L)
    (hg : ∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
      (y : L) = g (x : L) ∧ y - x ^ p ∈ Q)
    (hk : ∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
      (y : L) = k (x : L) ∧ y - x ^ p ∈ Q) : g = k := by
  apply mul_inv_eq_one.mp
  apply hi
  intro x
  obtain ⟨u,hu,huQ⟩ := hg (k⁻¹ • x)
  obtain ⟨v,hv,hvQ⟩ := hk (k⁻¹ • x)
  have h : v = x := by
    apply Subtype.ext
    exact hv.trans (k.apply_symm_apply _)
  refine ⟨u,hu,?_⟩
  simpa only [h, sub_sub_sub_cancel_right] using Q.sub_mem huQ hvQ

private lemma oct_frobenius :
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ h : Complex.I * (Real.sqrt 3 : ℂ) ∈ L, ∀ g : L ≃ₐ[ℚ] L,
      (g ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩ : ℂ) =
        (ρ g).1.det * (Complex.I * (Real.sqrt 3 : ℂ))) →
    ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ P : Ideal (integralClosure ℤ L), P.IsMaximal →
      ((p : ℤ) : integralClosure ℤ L) ∈ P →
      ∃ σ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
          (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
        (ρ σ).1.det = (if p % 3 = 1 then (1 : ℂ) else -1) ∧
        ∀ Q : Ideal (integralClosure ℤ L), Q.IsMaximal →
          ((p : ℤ) : integralClosure ℤ L) ∈ Q →
          (∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
            ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ Q) → τ = 1) →
          ∀ g : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
            ∃ y : integralClosure ℤ L, (y : L) = g (x : L) ∧ y - x ^ p ∈ Q) →
            (ρ σ).1.trace = (ρ g).1.trace := by
  intro L _ _ ρ hroot p hp hp3 P hP hpP
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let R : Ideal (𝓞 L) := P
  have hR : R.IsMaximal := hP
  have hpR : (p : 𝓞 L) ∈ R := by
    rw [Int.cast_natCast] at hpP
    exact hpP
  have hI : R.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hR.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hpR)
  have hn : Nat.card (ℤ ⧸ R.under ℤ) = p := by
    rw [← hI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) R
  have hf (x : 𝓞 L) : ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ R := by
    refine ⟨σ • x,rfl,?_⟩
    have h : σ • x - x ^ Nat.card (ℤ ⧸ R.under ℤ) ∈ R := hσ x
    rwa [hn] at h
  obtain ⟨t,ht⟩ := hroot
  refine ⟨σ,hf,oct_det L R hR p hp hp3 hpR σ hf t _ (ht σ),?_⟩
  intro Q hQ hpQ hi g hg
  obtain ⟨u,hu⟩ := oct_conj L p hp P Q hP hQ hpP hpQ σ hf
  rw [oct_unique L p Q hi g _ hg hu, map_mul, map_mul, map_inv]
  exact (Matrix.trace_units_conj (ρ u) (ρ σ).1).symm

/-- Solvable Artin modularity in terms of the imprimitive Euler series.
The two roots need only be specified using one prime above each p. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    (∃ h : Complex.I * (Real.sqrt 3 : ℂ) ∈ L, ∀ g : L ≃ₐ[ℚ] L,
      (g ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩ : ℂ) =
        (ρ g).1.det * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ g, ∀ z : ℂ, (ρ g).1.mulVec v ≠ z • v) →
    (ρ c).1.det = -1 → Group.IsSolvable ρ.range →
    ∀ (S : ℕ), 0 < S → 3 ∣ S → ∀ a b : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ¬ p ∣ S →
      ∃ (P : Ideal (integralClosure ℤ L)) (g : L ≃ₐ[ℚ] L),
        P.IsMaximal ∧ ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        (∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
        (∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
          (y : L) = g (x : L) ∧ y - x ^ p ∈ P) ∧
        a p + b p = (ρ g).1.trace ∧ a p * b p = (ρ g).1.det) →
    ∃ K : ℕ, 0 < K ∧ S ∣ K ∧
      ∃ f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f τ) ∧
        ∀ n : ℕ, (qExpansion 1 f).coeff n =
          if n.Coprime S then ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
            a p ^ j * b p ^ (n.factorization p - j) else 0

/-- Outside finitely many primes there is a place with trivial inertia. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L],
    ∃ S : ℕ, 0 < S ∧ 3 ∣ S ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S →
      ∃ P : Ideal (integralClosure ℤ L), P.IsMaximal ∧
        ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        ∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1

/-- Integrality of both local parameters of a finite group representation. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g : G) (a b : ℂ), a+b = (ρ g).1.trace → a*b = (ρ g).1.det →
      IsIntegral ℤ a ∧ IsIntegral ℤ b

/-- The Hecke identity for a weight-one form with imprimitive Euler coefficients. -/
def H4 : Prop :=
  ∀ (S K : ℕ), 3 ∣ S → 0 < K → S ∣ K → ∀ (a b : ℕ → ℂ)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1),
    (∀ n : ℕ, (qExpansion 1 f).coeff n =
      if n.Coprime S then ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
        a p ^ j * b p ^ (n.factorization p - j) else 0) →
    ∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
      (a p * b p) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          (a p + b p) * f τ

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro hmod hram hint hrec L _ _ c ρ hc hζ hirr hi
  obtain ⟨S,hS,h3,hu⟩ := hram L
  obtain ⟨e⟩ := hi
  haveI : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := dp_solvable
  have hsol : Group.IsSolvable (MonoidHom.range ρ) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hodd : (ρ c).1.det = -1 := by
    obtain ⟨t,ht⟩ := hζ
    exact dp_odd L c ρ hc t ht
  choose! P hP hpP hin using hu
  have hne (p : ℕ) (h : ¬ p ∣ S) : p ≠ 3 := by rintro rfl; exact h h3
  choose! σ hσ hdet ht using (fun (p : ℕ) (hp : p.Prime) (hd : ¬ p ∣ S) =>
    oct_frobenius L ρ hζ p hp (hne p hd) (P p) (hP p hp hd) (hpP p hp hd))
  choose a b hadd hmul using (fun p => oct_roots (ρ (σ p)).1.trace (ρ (σ p)).1.det)
  obtain ⟨K,hK,hsup,f,hchar,hcoeff⟩ := hmod L c ρ hc hζ hirr hodd hsol S hS h3 a b
    (fun p hp hd => ⟨P p,σ p,hP p hp hd,hpP p hp hd,hin p hp hd,hσ p hp hd,hadd p,hmul p⟩)
  have away (p : ℕ) (hd : ¬ p ∣ K) : ¬ p ∣ S := fun h => hd (dvd_trans h hsup)
  refine ⟨K,hK,dvd_trans h3 hsup,f,fun p => a p+b p,hchar,?_,?_,?_,?_⟩
  · intro n
    rw [hcoeff]
    split
    · refine IsIntegral.prod _ fun p _ => ?_
      obtain ⟨ha,hb⟩ := hint (L ≃ₐ[ℚ] L) ρ (σ p) (a p) (b p) (hadd p) (hmul p)
      exact IsIntegral.sum _ fun _ _ => (ha.pow _).mul (hb.pow _)
    · exact isIntegral_zero
  · simp [hcoeff]
  · intro p hp hd τ
    have h := hrec S K h3 hK hsup a b f hcoeff p hp hd τ
    rwa [hmul p,hdet p hp (away p hd)] at h
  · intro p hp hd Q hQ hpQ huQ g hg
    exact (hadd p).trans (ht p hp (away p hd) Q hQ hpQ huQ g hg)

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
