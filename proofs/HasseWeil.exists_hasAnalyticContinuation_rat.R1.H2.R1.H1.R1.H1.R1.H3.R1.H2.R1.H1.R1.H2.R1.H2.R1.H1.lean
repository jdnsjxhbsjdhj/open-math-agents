import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1`:
for any imaginary quadratic field `F : Subfield ℂ` with nontrivial automorphism `σ_F`,
`σ_O`-invariant nonzero ideal `𝔣` of norm `m = Ideal.absNorm 𝔣`, and non-self-conjugate
finite-order ray class character `χ` modulo `𝔣`, the ideal norm sum
`∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1` decomposes into a finite weighted sum of
congruence representation counts of positive-definite integral binary quadratic forms
`a i * u² + b i * u * v + c i * v²` of discriminant `discr F < 0` with `(ℤ/mℤ)ˣ`-equivariant
weights `w i : ZMod m × ZMod m → ℂ`.

Proof outline:
1. Construct a `ℤ`-basis `{1, ω}` of `𝓞 F` (`ω² = s ω + t`, `discr F = s² + 4 t < 0`) with
   explicit positive-definite norm `Algebra.norm ℤ (x + y ω) = x² + s x y - t y²`, and deduce
   finiteness of `(𝓞 F)ˣ` (`w_F = Nat.card (𝓞 F)ˣ > 0`).
2. Using `IsDedekindDomain.exists_forall_sub_mem_ideal` and `ClassGroup.mk0_eq_mk0_inv_iff`,
   choose an integral ideal representative `A i` coprime to `𝔣` for each class in `ClassGroup (𝓞 F)`.
3. For each `A i`, use `Ideal.exists_smith_normal_form` and `Ideal.natAbs_det_basis_change` to
   obtain a `ℤ`-basis `{e₀, e₁}` of `A i` whose normalized norm form
   `Q_i(u, v) = Algebra.norm ℤ (u e₀ + v e₁) / N(A i) = a i * u² + b i * u * v + c i * v²`
   satisfies `0 < a i` and `b i ^ 2 - 4 * a i * c i = discr F < 0`.
4. Prove ray-class periodicity `χ((α)) = χ((β))` whenever `α - β ∈ 𝔣` (extending to the non-coprime
   case as `0 = 0`), define `(ℤ/mℤ)ˣ`-equivariant weights `w i h`, and verify the exact fiber-counting identity
   over `(𝓞 F)ˣ`-orbits for every `n : ℕ`.
-/

namespace RayClassDecomp

open NumberField
open scoped Classical nonZeroDivisors

set_option maxHeartbeats 1200000 in
private lemma exists_imag_quad_basis (F : Subfield ℂ) [NumberField F]
    (hrank : Module.finrank ℚ F = 2)
    (himag : ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) :
    ∃ (b : Module.Basis (Fin 2) ℤ (𝓞 F)) (s t : ℤ),
      b 0 = 1 ∧ (b 1) ^ 2 = s • b 1 + t • 1 ∧
      NumberField.discr F = s ^ 2 + 4 * t ∧
      NumberField.discr F < 0 ∧
      ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
  let b0 := NumberField.RingOfIntegers.basis F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hrank]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let B : Module.Basis (Fin 2) ℤ (𝓞 F) := b0.reindex e
  let r0 : ℤ := B.repr 1 0
  let r1 : ℤ := B.repr 1 1
  have h1_eq : (1 : 𝓞 F) = r0 • B 0 + r1 • B 1 := by
    have hsum := (B.sum_repr 1).symm
    rwa [Fin.sum_univ_two] at hsum
  have hgcd : Int.gcd r0 r1 = 1 := by
    set g : ℕ := Int.gcd r0 r1
    obtain ⟨q0, hq0⟩ := Int.gcd_dvd_left r0 r1
    obtain ⟨q1, hq1⟩ := Int.gcd_dvd_right r0 r1
    let y : 𝓞 F := q0 • B 0 + q1 • B 1
    have h1y : (g : 𝓞 F) * y = 1 := by
      have hsmul : (g : ℤ) • y = 1 := by
        calc
          (g : ℤ) • y = ((g : ℤ) * q0) • B 0 + ((g : ℤ) * q1) • B 1 := by
            simp only [y, smul_add, smul_smul]
          _ = r0 • B 0 + r1 • B 1 := by rw [← hq0, ← hq1]
          _ = 1 := h1_eq.symm
      simpa [zsmul_eq_mul] using hsmul
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at h1y
      exact zero_ne_one h1y
    have h1_coe : ((g : ℤ) : F) * (y : F) = 1 := by exact_mod_cast h1y
    have hy_eq : (y : F) = ((g : ℤ) : F)⁻¹ := eq_inv_of_mul_eq_one_right h1_coe
    have hint_inv : IsIntegral ℤ (((g : ℚ)⁻¹ : ℚ)) := by
      have hy_int : IsIntegral ℤ (y : F) := y.2
      rw [hy_eq] at hy_int
      have hmap : algebraMap ℚ F ((g : ℚ)⁻¹) = ((g : ℤ) : F)⁻¹ := by simp [map_inv₀]
      rw [← hmap] at hy_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hy_int
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    have hgk : (g : ℤ) * k = 1 := by
      have hq : ((g : ℤ) : ℚ) * (k : ℚ) = 1 := by
        change (k : ℚ) = (g : ℚ)⁻¹ at hk
        rw [hk, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)]
      exact_mod_cast hq
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp ⟨k, hgk.symm⟩)
  have hbez : r0 * Int.gcdA r0 r1 + r1 * Int.gcdB r0 r1 = 1 := by
    have h := Int.gcd_eq_gcd_ab r0 r1
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let u : ℤ := -(Int.gcdB r0 r1)
  let v : ℤ := Int.gcdA r0 r1
  have hdet : r0 * v - r1 * u = 1 := by dsimp only [u, v]; linear_combination hbez
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![r0, u; r1, v]
  have hPdet : P.det = 1 := by rw [Matrix.det_fin_two]; simpa [P, mul_comm u r1] using hdet
  let b : Module.Basis (Fin 2) ℤ (𝓞 F) :=
    B.map (Matrix.toLinearEquiv B P (by rw [hPdet]; exact isUnit_one))
  have hb0 : b 0 = 1 := by
    change Matrix.toLin B B P (B 0) = 1
    rw [Matrix.toLin_self, Fin.sum_univ_two]
    exact h1_eq.symm
  let s : ℤ := b.repr ((b 1) ^ 2) 1
  let t : ℤ := b.repr ((b 1) ^ 2) 0
  have hω2 : (b 1) ^ 2 = s • b 1 + t • 1 := by
    have hsum := (b.sum_repr ((b 1) ^ 2)).symm
    rw [Fin.sum_univ_two, hb0, add_comm] at hsum
    exact hsum
  have hentry (x y : ℤ) :
      Algebra.leftMulMatrix b (x • b 0 + y • b 1) = !![x, t * y; y, x + s * y] := by
    let z := x • b 0 + y • b 1
    have hz0 : z * b 0 = x • b 0 + y • b 1 := by
      change z * b 0 = z
      rw [hb0, mul_one]
    have hz1 : z * b 1 = (t * y) • b 0 + (x + s * y) • b 1 := by
      dsimp only [z]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hb0, one_mul, ← sq, hω2]
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
      ring
    change Algebra.leftMulMatrix b z = _
    ext i j
    simp only [Algebra.leftMulMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.toMatrix_apply,
      LinearMap.mul_apply']
    fin_cases i <;> fin_cases j <;> simp
    all_goals
      first | rw [hz0] | rw [hz1]
      rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self]
      simp [Finsupp.single_apply]
  have hnorm : ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
    intro x y
    rw [Algebra.norm_eq_matrix_det b, hentry, Matrix.det_fin_two_of]
    ring
  have hdiscr : NumberField.discr F = s ^ 2 + 4 * t := by
    have htr (x y : ℤ) : Algebra.trace ℤ (𝓞 F) (x • b 0 + y • b 1) = x + (x + s * y) := by
      rw [Algebra.trace_eq_matrix_trace b, hentry, Matrix.trace_fin_two_of]
    have htr1 : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
      simpa [hb0] using htr 1 0
    have htrω : Algebra.trace ℤ (𝓞 F) (b 1) = s := by
      simpa using htr 0 1
    have htrω2 : Algebra.trace ℤ (𝓞 F) (b 1 * b 1) = s ^ 2 + 2 * t := by
      rw [← sq, hω2, map_add, map_smul, map_smul, htr1, htrω]
      simp only [smul_eq_mul]
      ring
    rw [← NumberField.discr_eq_discr F b, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, one_mul,
      mul_one, htr1, htrω, htrω2]
    ring
  have hD_neg : NumberField.discr F < 0 := by
    have hn : InfinitePlace.nrComplexPlaces F ≠ 0 := by
      intro h0
      haveI : IsTotallyReal F := nrComplexPlaces_eq_zero_iff.mp h0
      obtain ⟨x, hx⟩ := himag
      apply hx
      exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
        (IsTotallyReal.complexEmbedding_isReal F.subtype)) x
    have heq := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hn1 : InfinitePlace.nrComplexPlaces F = 1 := by omega
    have h := NumberField.sign_discr F
    rw [hn1, pow_one] at h
    rcases lt_trichotomy (NumberField.discr F) 0 with hlt | h0 | hpos
    · exact hlt
    · simp [h0] at h
    · rw [Int.sign_eq_one_of_pos hpos] at h
      contradiction
  exact ⟨b, s, t, hb0, hω2, hdiscr, hD_neg, hnorm⟩

set_option maxHeartbeats 800000 in
private lemma finite_units_of_imag_quad {F : Subfield ℂ} [NumberField F]
    {b : Module.Basis (Fin 2) ℤ (𝓞 F)} {s t : ℤ}
    (hD_neg : s ^ 2 + 4 * t < 0)
    (hnorm : ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2) :
    Finite (𝓞 F)ˣ := by
  let B : ℤ := 2 + 2 * |s|
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-2 : ℤ) 2
  refine Finite.of_injective (f := fun u : (𝓞 F)ˣ =>
      (⟨(b.repr (u : 𝓞 F) 0, b.repr (u : 𝓞 F) 1), ?_⟩ : box)) ?_
  · set x : ℤ := b.repr (u : 𝓞 F) 0
    set y : ℤ := b.repr (u : 𝓞 F) 1
    have hu_eq : (u : 𝓞 F) = x • b 0 + y • b 1 := by
      have := (b.sum_repr (u : 𝓞 F)).symm
      rwa [Fin.sum_univ_two] at this
    have hnu : Algebra.norm ℤ (u : 𝓞 F) = x ^ 2 + s * x * y - t * y ^ 2 := by
      rw [hu_eq, hnorm]
    have hunit_norm : Algebra.norm ℤ (u : 𝓞 F) = 1 ∨ Algebra.norm ℤ (u : 𝓞 F) = -1 :=
      Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
    have hpos_form : 4 * (x ^ 2 + s * x * y - t * y ^ 2) =
        (2 * x + s * y) ^ 2 + (-(s ^ 2 + 4 * t)) * y ^ 2 := by ring
    have hnn : 0 ≤ x ^ 2 + s * x * y - t * y ^ 2 := by
      nlinarith [sq_nonneg (2 * x + s * y), sq_nonneg y]
    have h1 : x ^ 2 + s * x * y - t * y ^ 2 = 1 := by
      rcases hunit_norm with h | h <;> linarith
    have hy2 : y ^ 2 ≤ 4 := by
      have : (-(s ^ 2 + 4 * t)) * y ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * x + s * y)]
      have hD1 : 1 ≤ -(s ^ 2 + 4 * t) := by omega
      nlinarith [sq_nonneg y]
    have hy_bd : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h2xs : (2 * x + s * y) ^ 2 ≤ 4 := by nlinarith [sq_nonneg y]
    have h2xs_bd : -2 ≤ 2 * x + s * y ∧ 2 * x + s * y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hsy_bd : -2 * |s| ≤ s * y ∧ s * y ≤ 2 * |s| := by
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]; constructor <;> nlinarith
      · rw [abs_of_nonpos hs]; constructor <;> nlinarith
    have hx_bd : -B ≤ x ∧ x ≤ B := by
      dsimp only [B]; constructor <;> linarith
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hx_bd, hy_bd⟩
  · intro u₁ u₂ h
    have hpair : (b.repr (u₁ : 𝓞 F) 0, b.repr (u₁ : 𝓞 F) 1) =
        (b.repr (u₂ : 𝓞 F) 0, b.repr (u₂ : 𝓞 F) 1) := congrArg Subtype.val h
    apply Units.ext
    apply b.repr.injective
    ext i
    fin_cases i
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair

set_option maxHeartbeats 1800000 in
private lemma exists_coprime_class_rep {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (hproper : 𝔣 ≠ ⊤) (cl : ClassGroup (𝓞 F)) :
    ∃ (A : Ideal (𝓞 F)) (hA : A ≠ ⊥), IsCoprime A 𝔣 ∧
      ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA⟩ = cl := by
  obtain ⟨B0, hB0⟩ := ClassGroup.mk0_surjective cl⁻¹
  set B : Ideal (𝓞 F) := B0.1
  have hB_ne : B ≠ ⊥ := nonZeroDivisors.coe_ne_zero B0
  have hB𝔣_ne : B * 𝔣 ≠ ⊥ := mul_ne_zero hB_ne h𝔣
  let facs := UniqueFactorizationMonoid.normalizedFactors (B * 𝔣)
  let s : Finset (Ideal (𝓞 F)) := facs.toFinset
  by_cases hs : s.Nonempty
  · have hprime : ∀ P ∈ s, Prime P := fun P hP =>
      UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    let e : Ideal (𝓞 F) → ℕ := fun P => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors B)
    have hx_ex : ∀ P : s, ∃ x : 𝓞 F, x ∈ P.1 ^ e P.1 ∧ x ∉ P.1 ^ (e P.1 + 1) := by
      intro P
      have hP := hprime P.1 P.2
      exact Ideal.exists_mem_pow_notMem_pow_succ P.1 hP.ne_zero (mt Ideal.isUnit_iff.mpr hP.not_unit) (e P.1)
    choose x hx_mem hx_nmem using hx_ex
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (id : Ideal (𝓞 F) → Ideal (𝓞 F))
      (fun P => e P + 1) hprime (fun _ _ _ _ hne => hne) x
    have hy_ne : y ≠ 0 := by
      intro h0
      obtain ⟨P, hPs⟩ := hs
      have hsub := hy P hPs
      rw [h0, zero_sub] at hsub
      exact hx_nmem ⟨P, hPs⟩ (by simpa using (P ^ (e P + 1)).neg_mem hsub)
    have hy_in_pow : ∀ P ∈ s, y ∈ P ^ e P := by
      intro P hPs
      have hsub := hy P hPs
      have hle : P ^ (e P + 1) ≤ P ^ e P := Ideal.pow_le_pow_right (Nat.le_succ _)
      have h1 : y = (y - x ⟨P, hPs⟩) + x ⟨P, hPs⟩ := by ring
      rw [h1]
      exact (P ^ e P).add_mem (hle hsub) (hx_mem ⟨P, hPs⟩)
    have hy_not_in_succ : ∀ P ∈ s, y ∉ P ^ (e P + 1) := by
      intro P hPs hym
      have hsub := hy P hPs
      have h1 : x ⟨P, hPs⟩ = y - (y - x ⟨P, hPs⟩) := by ring
      apply hx_nmem ⟨P, hPs⟩
      rw [h1]
      exact (P ^ (e P + 1)).sub_mem hym hsub
    have hB_dvd_y : B ∣ Ideal.span {y} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      have hB_eq : B = (UniqueFactorizationMonoid.normalizedFactors B).prod :=
        (Ideal.prod_normalizedFactors_eq_self hB_ne).symm
      rw [hB_eq]
      -- Each prime factor P of B belongs to s, and y ∈ P ^ e P
      have hsub_fac : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ∈ s := by
        intro P hPB
        rw [Multiset.mem_toFinset] at hPB ⊢
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPB
        have hP_dvd : P ∣ B * 𝔣 := dvd_mul_of_dvd_left (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPB) 𝔣
        obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB𝔣_ne hP_prime.irreducible hP_dvd
        rwa [associated_iff_eq.mp hQ_assoc]
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors B).prod =
          ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ^ e P := by
        rw [← Finset.prod_multiset_count]
      rw [hprod_eq]
      -- In a Dedekind domain, pairwise coprime prime powers have product = inf
      have hcop : Set.Pairwise ((UniqueFactorizationMonoid.normalizedFactors B).toFinset : Set (Ideal (𝓞 F)))
          (fun P Q => IsCoprime (P ^ e P) (Q ^ e Q)) := by
        intro P hP Q hQ hPQ
        have hP' := hprime P (hsub_fac P hP)
        have hQ' := hprime Q (hsub_fac Q hQ)
        have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP').isMaximal hP'.ne_zero
        have hQm : Q.IsMaximal := (Ideal.isPrime_of_prime hQ').isMaximal hQ'.ne_zero
        exact (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hQm hPQ)).pow
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun P => P ^ e P) hcop]
      simp only [Submodule.mem_iInf]
      intro P hP
      exact hy_in_pow P (hsub_fac P hP)
    obtain ⟨A, hA_eq⟩ := hB_dvd_y
    have hA_ne : A ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hA_eq
      exact hy_ne (Ideal.span_singleton_eq_bot.mp hA_eq)
    have hA_cop : IsCoprime A 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (A ⊔ 𝔣) hne_top
      have hP_le_A : A ≤ P := le_trans le_sup_left hle
      have hP_le_𝔣 : 𝔣 ≤ P := le_trans le_sup_right hle
      have hP_ne : P ≠ ⊥ := fun h0 => h𝔣 (le_bot_iff.mp (h0 ▸ hP_le_𝔣))
      have hP_prime : Prime P := (Ideal.prime_iff_isPrime hP_ne).mpr hP_max.isPrime
      have hP_dvd_𝔣 : P ∣ 𝔣 := Ideal.dvd_iff_le.mpr hP_le_𝔣
      have hP_dvd_A : P ∣ A := Ideal.dvd_iff_le.mpr hP_le_A
      have hP_dvd_B𝔣 : P ∣ B * 𝔣 := dvd_mul_of_dvd_right hP_dvd_𝔣 B
      obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hB𝔣_ne hP_prime.irreducible hP_dvd_B𝔣
      have hP_in_s : P ∈ s := by
        rw [Multiset.mem_toFinset]
        rwa [associated_iff_eq.mp hQ_assoc]
      have hPe_dvd_B : P ^ e P ∣ B := by
        have hd : P ^ e P ∣ (UniqueFactorizationMonoid.normalizedFactors B).prod := by
          dsimp only [e]
          rw [Multiset.pow_count]
          exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
        rwa [Ideal.prod_normalizedFactors_eq_self hB_ne] at hd
      have hPe1_dvd_y : P ^ (e P + 1) ∣ Ideal.span {y} := by
        rw [hA_eq, pow_succ]
        exact mul_dvd_mul hPe_dvd_B hP_dvd_A
      have hy_in_succ : y ∈ P ^ (e P + 1) :=
        (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hPe1_dvd_y)
      exact hy_not_in_succ P hP_in_s hy_in_succ
    have hcl : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = cl := by
      have hinv : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = (ClassGroup.mk0 B0)⁻¹ := by
        rw [ClassGroup.mk0_eq_mk0_inv_iff]
        exact ⟨y, hy_ne, by rw [mul_comm]; exact hA_eq.symm⟩
      rw [hinv, hB0, inv_inv]
    exact ⟨A, hA_ne, hA_cop, hcl⟩
  · -- s is empty, so B * 𝔣 is a unit, hence B = ⊤ and 𝔣 = ⊤
    have hfacs_empty : facs = 0 := Multiset.toFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)
    have hB𝔣_top : B * 𝔣 = ⊤ := by
      rw [← Ideal.prod_normalizedFactors_eq_self hB𝔣_ne]
      change facs.prod = ⊤
      rw [hfacs_empty, Multiset.prod_zero, Ideal.one_eq_top]
    exact (hproper (eq_top_iff.mpr (hB𝔣_top.ge.trans Ideal.mul_le_right))).elim

private lemma chi_congr_mod_all {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) → ℂ}
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    (h𝔣_ne_top : 𝔣 ≠ ⊤)
    {α β : 𝓞 F} (hdiff : α - β ∈ 𝔣) :
    χ (Ideal.span {α}) = χ (Ideal.span {β}) := by
  have hcop_iff : IsCoprime (Ideal.span {α}) 𝔣 ↔ IsCoprime (Ideal.span {β}) 𝔣 := by
    constructor <;> intro hcop
    · rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff] at hcop ⊢
      intro x hx
      have h1 : (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ 𝔣 := hcop Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, f, hf, huf⟩ := h1
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      have h1' : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        refine ⟨β * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩,
          (α - β) * c + f, 𝔣.add_mem (𝔣.mul_mem_right c hdiff) hf, ?_⟩
        linear_combination huf
      simpa using Submodule.smul_mem (Ideal.span {β} ⊔ 𝔣) x h1'
    · rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff] at hcop ⊢
      intro x hx
      have h1 : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := hcop Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, f, hf, huf⟩ := h1
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      have h1' : (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        refine ⟨α * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩,
          -(α - β) * c + f, 𝔣.add_mem (𝔣.mul_mem_right c (𝔣.neg_mem hdiff)) hf, ?_⟩
        linear_combination huf
      simpa using Submodule.smul_mem (Ideal.span {α} ⊔ 𝔣) x h1'
  by_cases hcop : IsCoprime (Ideal.span {β}) 𝔣
  · have hα : α ≠ 0 := by
      intro h0
      have hca := hcop_iff.mpr hcop
      rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hca
      exact h𝔣_ne_top hca
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hcop
      exact h𝔣_ne_top hcop
    have h1mem : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨u, hu, f, hf, huf⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨γ, rfl⟩ := hu
    have hβγ_sub : β * γ - 1 ∈ 𝔣 := by
      have : β * γ - 1 = -f := by linear_combination huf
      rw [this]; exact 𝔣.neg_mem hf
    have hαγ_sub : α * γ - 1 ∈ 𝔣 := by
      have : α * γ - 1 = (α - β) * γ + (β * γ - 1) := by ring
      rw [this]; exact 𝔣.add_mem (𝔣.mul_mem_right γ hdiff) hβγ_sub
    have hγ : γ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub] at hβγ_sub
      exact h𝔣_ne_top (Ideal.eq_top_of_isUnit_mem 𝔣 (by simpa using 𝔣.neg_mem hβγ_sub) isUnit_one)
    have h1 : χ (Ideal.span {α * γ}) = 1 := hχ_ray (α * γ) (mul_ne_zero hα hγ) hαγ_sub
    have h2 : χ (Ideal.span {β * γ}) = 1 := hχ_ray (β * γ) (mul_ne_zero hβ hγ) hβγ_sub
    rw [← Ideal.span_singleton_mul_span_singleton, hχ_mul] at h1 h2
    have hcop_γ : IsCoprime (Ideal.span {γ}) 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]
      intro x _
      have h1mem' : (1 : 𝓞 F) ∈ Ideal.span {γ} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        exact ⟨β * γ, Ideal.mem_span_singleton.mpr ⟨β, mul_comm β γ⟩, f, hf, huf⟩
      simpa using Submodule.smul_mem (Ideal.span {γ} ⊔ 𝔣) x h1mem'
    obtain ⟨r, hr_pos, hr_eq⟩ := hχ_root (Ideal.span {γ}) hcop_γ
    have hχγ_ne : χ (Ideal.span {γ}) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hr_pos.ne'] at hr_eq
      exact zero_ne_one hr_eq
    exact mul_right_cancel₀ hχγ_ne (h1.trans h2.symm)
  · rw [hχ_supp _ (mt hcop_iff.mp hcop), hχ_supp _ hcop]

end RayClassDecomp

open NumberField
open scoped Classical nonZeroDivisors

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro F _ σ_F 𝔣 χ hrank himag _ σ_O h𝔣_bot _ hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_nsc hχ_ray
  set m : ℕ := Ideal.absNorm 𝔣 with hm_def
  have hm_ne : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔣_bot
  haveI : NeZero m := ⟨hm_ne⟩
  have hfproper : 𝔣 ≠ ⊤ := by
    intro htop
    obtain ⟨r, hr, hr'⟩ := hχ_root ⊥ (by rw [Ideal.isCoprime_iff_sup_eq, htop, sup_top_eq])
    rw [hχ_bot, zero_pow hr.ne'] at hr'
    exact zero_ne_one hr'

  obtain ⟨b, s, t, hb0, hω2, hdiscr, hD_neg, hnorm⟩ :=
    RayClassDecomp.exists_imag_quad_basis F hrank himag
  haveI : Finite (𝓞 F)ˣ :=
    RayClassDecomp.finite_units_of_imag_quad (hdiscr ▸ hD_neg) hnorm
  haveI : Fintype (𝓞 F)ˣ := Fintype.ofFinite (𝓞 F)ˣ
  set wF : ℕ := Fintype.card (𝓞 F)ˣ
  have hwF_pos : 0 < wF := Fintype.card_pos
  have hwF_ne : (wF : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwF_pos.ne'
  haveI : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite (ClassGroup (𝓞 F))
  let k : ℕ := Fintype.card (ClassGroup (𝓞 F))
  let e_cl : ClassGroup (𝓞 F) ≃ Fin k := Fintype.equivFin (ClassGroup (𝓞 F))
  have hrep : ∀ i : Fin k, ∃ (A : Ideal (𝓞 F)) (hA : A ≠ ⊥), IsCoprime A 𝔣 ∧
      ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA⟩ = e_cl.symm i :=
    fun i => RayClassDecomp.exists_coprime_class_rep h𝔣_bot hfproper (e_cl.symm i)
  choose A hA_ne hA_cop hA_cl using hrep
  have hchiA_ne : ∀ i : Fin k, χ (A i) ≠ 0 := by
    intro i
    obtain ⟨r, hr_pos, hr_eq⟩ := hχ_root (A i) (hA_cop i)
    intro h0
    rw [h0, zero_pow hr_pos.ne'] at hr_eq
    exact zero_ne_one hr_eq
  -- Choose a basis of each integral ideal over the integers.
  have hbasisA : ∀ i : Fin k, ∃ bA : Module.Basis (Fin 2) ℤ (A i), True := fun i => by
    obtain ⟨_, _, bA, _⟩ := Ideal.exists_smith_normal_form b (A i) (hA_ne i)
    exact ⟨bA, trivial⟩
  choose bA hbA using hbasisA
  let e0 : Fin k → 𝓞 F := fun i => (bA i 0 : 𝓞 F)
  let e1 : Fin k → 𝓞 F := fun i => (bA i 1 : 𝓞 F)
  let NA : Fin k → ℕ := fun i => Ideal.absNorm (A i)
  have hNA_pos : ∀ i : Fin k, 0 < NA i := fun i =>
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hA_ne i))
  have hnorm_formula : ∀ (x : 𝓞 F),
      Algebra.norm ℤ x = (b.repr x 0) ^ 2 + s * (b.repr x 0) * (b.repr x 1) - t * (b.repr x 1) ^ 2 := by
    intro x
    have hx : x = (b.repr x 0) • b 0 + (b.repr x 1) • b 1 := by
      have := (b.sum_repr x).symm; rwa [Fin.sum_univ_two] at this
    conv_lhs => rw [hx]
    exact hnorm _ _
  have hnorm_pos : ∀ x : 𝓞 F, x ≠ 0 → 0 < Algebra.norm ℤ x := by
    intro x hx
    rw [hnorm_formula x]
    set u := b.repr x 0
    set v := b.repr x 1
    have hid : 4 * (u ^ 2 + s * u * v - t * v ^ 2) =
        (2 * u + s * v) ^ 2 + (-(s ^ 2 + 4 * t)) * v ^ 2 := by ring
    have hD_neg' : s ^ 2 + 4 * t < 0 := hdiscr ▸ hD_neg
    have hnn : 0 ≤ u ^ 2 + s * u * v - t * v ^ 2 := by
      have hm := mul_nonneg (neg_nonneg.mpr hD_neg'.le) (sq_nonneg v)
      linarith only [hid, hm, sq_nonneg (2 * u + s * v)]
    refine lt_of_le_of_ne hnn ?_
    change 0 ≠ (b.repr x 0)^2 + s * (b.repr x 0) * (b.repr x 1) - t * (b.repr x 1)^2
    rw [← hnorm_formula x]
    exact Ne.symm (Algebra.norm_ne_zero_iff.mpr hx)
  let a : Fin k → ℤ := fun i => Algebra.norm ℤ (e0 i) / (NA i : ℤ)
  let c : Fin k → ℤ := fun i => Algebra.norm ℤ (e1 i) / (NA i : ℤ)
  let bc : Fin k → ℤ := fun i =>
    (Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i)) / (NA i : ℤ)
  have hNA_dvd_e0 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e0 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem (bA i 0).2
  have hNA_dvd_e1 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e1 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem (bA i 1).2
  have hNA_dvd_e01 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e0 i + e1 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem ((A i).add_mem (bA i 0).2 (bA i 1).2)
  have hQ_eq : ∀ (i : Fin k) (u v : ℤ),
      (NA i : ℤ) * (a i * u ^ 2 + bc i * u * v + c i * v ^ 2) =
        Algebra.norm ℤ (u • e0 i + v • e1 i) := by
    intro i u v
    have ha_mul : (NA i : ℤ) * a i = Algebra.norm ℤ (e0 i) := Int.mul_ediv_cancel' (hNA_dvd_e0 i)
    have hc_mul : (NA i : ℤ) * c i = Algebra.norm ℤ (e1 i) := Int.mul_ediv_cancel' (hNA_dvd_e1 i)
    have hbc_mul : (NA i : ℤ) * bc i =
        Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i) :=
      Int.mul_ediv_cancel' (dvd_sub (dvd_sub (hNA_dvd_e01 i) (hNA_dvd_e0 i)) (hNA_dvd_e1 i))
    have hlin : (NA i : ℤ) * (a i * u ^ 2 + bc i * u * v + c i * v ^ 2) =
        ((NA i : ℤ) * a i) * u ^ 2 + ((NA i : ℤ) * bc i) * u * v + ((NA i : ℤ) * c i) * v ^ 2 := by
      ring
    rw [hlin, ha_mul, hbc_mul, hc_mul, hnorm_formula (u • e0 i + v • e1 i),
      hnorm_formula (e0 i + e1 i), hnorm_formula (e0 i), hnorm_formula (e1 i)]
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hforms : ∀ i : Fin k, 0 < a i ∧ bc i ^ 2 - 4 * a i * c i = discr F ∧
      bc i ^ 2 - 4 * a i * c i < 0 := by
    intro i
    have ha_mul : (NA i : ℤ) * a i = Algebra.norm ℤ (e0 i) := Int.mul_ediv_cancel' (hNA_dvd_e0 i)
    have hc_mul : (NA i : ℤ) * c i = Algebra.norm ℤ (e1 i) := Int.mul_ediv_cancel' (hNA_dvd_e1 i)
    have hbc_mul : (NA i : ℤ) * bc i =
        Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i) :=
      Int.mul_ediv_cancel' (dvd_sub (dvd_sub (hNA_dvd_e01 i) (hNA_dvd_e0 i)) (hNA_dvd_e1 i))
    have he0_ne : e0 i ≠ 0 := by
      intro h0
      have : bA i 0 = 0 := Subtype.ext h0
      exact (bA i).ne_zero 0 this
    have ha_pos : 0 < a i := by
      have hne0 := hnorm_pos (e0 i) he0_ne
      have hNA_int : (0 : ℤ) < (NA i : ℤ) := Nat.cast_pos.mpr (hNA_pos i)
      exact pos_of_mul_pos_right (ha_mul.symm ▸ hne0) hNA_int.le
    have hdet_abs : (b.det ((↑) ∘ bA i)).natAbs = NA i :=
      Ideal.natAbs_det_basis_change b (A i) (bA i)
    have hdet_sq : (b.det ((↑) ∘ bA i)) ^ 2 = (NA i : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq, hdet_abs]
    have hdet_expl : b.det ((↑) ∘ bA i) =
        b.repr (e0 i) 0 * b.repr (e1 i) 1 - b.repr (e1 i) 0 * b.repr (e0 i) 1 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, e0, e1]
    have hdisc_mul : (NA i : ℤ) ^ 2 * (bc i ^ 2 - 4 * a i * c i) =
        (b.det ((↑) ∘ bA i)) ^ 2 * (s ^ 2 + 4 * t) := by
      have h1 : (NA i : ℤ) ^ 2 * (bc i ^ 2 - 4 * a i * c i) =
          ((NA i : ℤ) * bc i) ^ 2 - 4 * ((NA i : ℤ) * a i) * ((NA i : ℤ) * c i) := by ring
      rw [h1, hbc_mul, ha_mul, hc_mul, hdet_expl,
        hnorm_formula (e0 i + e1 i), hnorm_formula (e0 i), hnorm_formula (e1 i)]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      ring
    rw [hdet_sq, ← hdiscr] at hdisc_mul
    have hNA2_ne : (NA i : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hNA_pos i).ne')
    have hdisc_eq : bc i ^ 2 - 4 * a i * c i = discr F := mul_left_cancel₀ hNA2_ne hdisc_mul
    exact ⟨ha_pos, hdisc_eq, hdisc_eq.symm ▸ hD_neg⟩
  -- Define weights w i h
  let w : Fin k → ZMod m × ZMod m → ℂ := fun i h =>
    (wF : ℂ)⁻¹ * (χ (A i))⁻¹ *
      χ (Ideal.span {((h.1.val : ℤ) • e0 i + (h.2.val : ℤ) • e1 i)})
  have hw_eval : ∀ (i : Fin k) (u v : ℤ),
      w i ((u : ZMod m), (v : ZMod m)) =
        (wF : ℂ)⁻¹ * (χ (A i))⁻¹ * χ (Ideal.span {u • e0 i + v • e1 i}) := by
    intro i u v
    dsimp only [w]
    congr 1
    have hdiff : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
        (u • e0 i + v • e1 i) ∈ 𝔣 := by
      have hdu : (m : ℤ) ∣ (((u : ZMod m).val : ℤ) - u) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      have hdv : (m : ℤ) ∣ (((v : ZMod m).val : ℤ) - v) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      obtain ⟨qu, hqu⟩ := hdu
      obtain ⟨qv, hqv⟩ := hdv
      have hrew : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
          (u • e0 i + v • e1 i) =
          (m : 𝓞 F) * (qu • e0 i + qv • e1 i) := by
        have h1 : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
            (u • e0 i + v • e1 i) =
            ((((u : ZMod m).val : ℤ) - u) • e0 i) + ((((v : ZMod m).val : ℤ) - v) • e1 i) := by
          rw [sub_smul, sub_smul]; abel
        rw [h1, hqu, hqv, mul_smul, mul_smul, ← smul_add]
        simp [zsmul_eq_mul, mul_add]
      rw [hrew]
      exact 𝔣.mul_mem_right _ (Ideal.absNorm_mem 𝔣)
    exact RayClassDecomp.chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray
      hfproper hdiff
  have hweq : ∀ (i : Fin k) (d : ℤ), d ≠ 0 → Int.gcd d m = 1 → ∀ h : ZMod m × ZMod m,
      w i ((d : ZMod m) * h.1, (d : ZMod m) * h.2) = χ (Ideal.span {(d : 𝓞 F)}) * w i h := by
    intro i d hd0 hgcd h
    dsimp only [w]
    have hdiff :
        ((((d : ZMod m) * h.1).val : ℤ) • e0 i + (((d : ZMod m) * h.2).val : ℤ) • e1 i) -
        ((d : 𝓞 F) * ((h.1.val : ℤ) • e0 i + (h.2.val : ℤ) • e1 i)) ∈ 𝔣 := by
      have hdu : (m : ℤ) ∣ ((((d : ZMod m) * h.1).val : ℤ) - d * (h.1.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
      have hdv : (m : ℤ) ∣ ((((d : ZMod m) * h.2).val : ℤ) - d * (h.2.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
      obtain ⟨qu, hqu⟩ := hdu
      obtain ⟨qv, hqv⟩ := hdv
      have hrew :
          ((((d : ZMod m) * h.1).val : ℤ) • e0 i + (((d : ZMod m) * h.2).val : ℤ) • e1 i) -
          ((d : 𝓞 F) * ((h.1.val : ℤ) • e0 i + (h.2.val : ℤ) • e1 i)) =
          (m : 𝓞 F) * (qu • e0 i + qv • e1 i) := by
        have hmul : (d : 𝓞 F) * ((h.1.val : ℤ) • e0 i + (h.2.val : ℤ) • e1 i) =
            (d * (h.1.val : ℤ)) • e0 i + (d * (h.2.val : ℤ)) • e1 i := by
          simp only [← zsmul_eq_mul, smul_add, smul_smul]
        rw [hmul]
        have h1 :
            ((((d : ZMod m) * h.1).val : ℤ) • e0 i + (((d : ZMod m) * h.2).val : ℤ) • e1 i) -
            ((d * (h.1.val : ℤ)) • e0 i + (d * (h.2.val : ℤ)) • e1 i) =
            ((((d : ZMod m) * h.1).val : ℤ) - d * (h.1.val : ℤ)) • e0 i +
            ((((d : ZMod m) * h.2).val : ℤ) - d * (h.2.val : ℤ)) • e1 i := by
          rw [sub_smul, sub_smul]; abel
        rw [h1, hqu, hqv, mul_smul, mul_smul, ← smul_add]
        simp [zsmul_eq_mul, mul_add]
      rw [hrew]
      exact 𝔣.mul_mem_right _ (Ideal.absNorm_mem 𝔣)
    have hcong := RayClassDecomp.chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray
      hfproper hdiff
    rw [hcong, ← Ideal.span_singleton_mul_span_singleton, hχ_mul]
    ring
  -- Now prove the exact coefficient identity for all n : ℕ
  have hcoeff : ∀ n : ℕ,
      (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) =
        ∑ i : Fin k, ∑ h : ZMod m × ZMod m,
          w i h * (Nat.card {v : ℤ × ℤ //
            (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
            a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · -- Case n = 0
      have hlhs : (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = 0}, χ J.1) = 0 := by
        letI : Unique {J : Ideal (𝓞 F) // Ideal.absNorm J = 0} :=
          { default := ⟨⊥, Ideal.absNorm_bot⟩
            uniq := fun ⟨J, hJ⟩ => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hJ) }
        rw [tsum_fintype, Fintype.sum_unique]
        exact hχ_bot
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h _ => ?_
      by_cases hv : ∃ v : ℤ × ℤ, (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
          a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (0 : ℤ)
      · obtain ⟨v, hv1, hv2, hvQ⟩ := hv
        have hnorm0 := hQ_eq i v.1 v.2
        rw [hvQ, mul_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm0
        have hw : w i h = 0 := by
          have hh : ((v.1 : ZMod m), (v.2 : ZMod m)) = h := Prod.ext hv1 hv2
          rw [← hh, hw_eval, hnorm0, Ideal.span_singleton_zero, hχ_bot, mul_zero]
        rw [hw, zero_mul]
      · haveI : IsEmpty {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (0 : ℤ)} :=
          ⟨fun v => hv ⟨v.1, v.2⟩⟩
        simp [Nat.card_of_isEmpty]
    · -- Case n ≥ 1
      haveI : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      -- Partition the ideals by the inverse of their ideal class.
      haveI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = n} := Fintype.ofFinite _
      rw [tsum_fintype]
      let clsOf : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} → Fin k := fun J =>
        e_cl (ClassGroup.mk0 ⟨J.1, mem_nonZeroDivisors_of_ne_zero (fun h0 => by
          have := J.2; change J.1 = ⊥ at h0; rw [h0, Ideal.absNorm_bot] at this; omega)⟩)⁻¹
      rw [← Finset.sum_fiberwise Finset.univ clsOf (fun J => χ J.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- The units act freely and transitively on the generators of each principal ideal.
      let Ji := Finset.univ.filter (fun J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} => clsOf J = i)
      -- For each J ∈ Ji, choose a generator α_J with J * A i = span {α_J}
      have hgen : ∀ J : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji},
          ∃ α : 𝓞 F, α ≠ 0 ∧ J.1.1 * A i = Ideal.span {α} := by
        intro ⟨⟨J, hJn⟩, hJmem⟩
        have hJ_ne : J ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hJn; omega
        have hci : clsOf ⟨J, hJn⟩ = i := (Finset.mem_filter.mp hJmem).2
        have hcl_eq : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ =
            (ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (hA_ne i)⟩)⁻¹ := by
          rw [hA_cl i, ← hci]
          dsimp only [clsOf]
          rw [e_cl.symm_apply_apply, inv_inv]
        exact ClassGroup.mk0_eq_mk0_inv_iff.mp hcl_eq
      choose αJ hαJ_ne hαJ_eq using hgen
      let αOf (v : ℤ × ℤ) : 𝓞 F := v.1 • e0 i + v.2 • e1 i
      let toS : ({J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji} × (𝓞 F)ˣ) →
          {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} := fun p =>
        let α : 𝓞 F := (p.2 : 𝓞 F) * αJ p.1
        have hmem : α ∈ A i := by
          have hle : Ideal.span {αJ p.1} ≤ A i := (hαJ_eq p.1).ge.trans Ideal.mul_le_right
          exact (A i).mul_mem_left (p.2 : 𝓞 F) ((Ideal.span_singleton_le_iff_mem _).mp hle)
        let αSub : A i := ⟨α, hmem⟩
        let v : ℤ × ℤ := ((bA i).repr αSub 0, (bA i).repr αSub 1)
        ⟨v, by
          have hrepr : αOf v = α := by
            have hsum := ((bA i).sum_repr αSub).symm
            rw [Fin.sum_univ_two] at hsum
            simpa [αOf, v, e0, e1, αSub] using (congrArg Subtype.val hsum).symm
          have hspan : Ideal.span {α} = p.1.1.1 * A i := by
            rw [hαJ_eq p.1]
            exact Ideal.span_singleton_mul_left_unit p.2.isUnit (αJ p.1)
          have hnorm_α : Algebra.norm ℤ α = (n : ℤ) * (NA i : ℤ) := by
            have h1 : Ideal.absNorm (Ideal.span {α}) = n * NA i := by
              rw [hspan, map_mul, p.1.1.2]
            rw [Ideal.absNorm_span_singleton] at h1
            have hα_ne : α ≠ 0 := mul_ne_zero p.2.ne_zero (hαJ_ne p.1)
            have h2 : ((Algebra.norm ℤ α).natAbs : ℤ) = (n : ℤ) * (NA i : ℤ) := by
              exact_mod_cast h1
            rwa [Int.natAbs_of_nonneg (hnorm_pos α hα_ne).le] at h2
          have hQ := hQ_eq i v.1 v.2
          change _ = Algebra.norm ℤ (αOf v) at hQ
          rw [hrepr, hnorm_α] at hQ
          rw [mul_comm (n : ℤ)] at hQ
          exact mul_left_cancel₀ (show (NA i : ℤ) ≠ 0 by exact_mod_cast (hNA_pos i).ne') hQ⟩
      have htoS_α : ∀ p, αOf (toS p).1 = (p.2 : 𝓞 F) * αJ p.1 := by
        intro p
        dsimp only [toS]
        have hmem : (p.2 : 𝓞 F) * αJ p.1 ∈ A i :=
          (A i).mul_mem_left _ ((Ideal.span_singleton_le_iff_mem _).mp ((hαJ_eq p.1).ge.trans Ideal.mul_le_right))
        have hsum := ((bA i).sum_repr ⟨(p.2 : 𝓞 F) * αJ p.1, hmem⟩).symm
        rw [Fin.sum_univ_two] at hsum
        simpa [αOf, e0, e1] using (congrArg Subtype.val hsum).symm
      have hbij : Function.Bijective toS := by
        constructor
        · intro p₁ p₂ heq
          have hα : (p₁.2 : 𝓞 F) * αJ p₁.1 = (p₂.2 : 𝓞 F) * αJ p₂.1 := by
            rw [← htoS_α p₁, ← htoS_α p₂, heq]
          have hspan1 : Ideal.span {(p₁.2 : 𝓞 F) * αJ p₁.1} = p₁.1.1.1 * A i := by
            rw [hαJ_eq p₁.1]; exact Ideal.span_singleton_mul_left_unit p₁.2.isUnit _
          have hspan2 : Ideal.span {(p₂.2 : 𝓞 F) * αJ p₂.1} = p₂.1.1.1 * A i := by
            rw [hαJ_eq p₂.1]; exact Ideal.span_singleton_mul_left_unit p₂.2.isUnit _
          have hJeq_val : p₁.1.1.1 = p₂.1.1.1 :=
            mul_right_cancel₀ (hA_ne i) (by rw [← hspan1, ← hspan2, hα])
          have hJeq : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext hJeq_val)
          rcases p₁ with ⟨J₁, u₁⟩
          rcases p₂ with ⟨J₂, u₂⟩
          dsimp only at hJeq hα
          subst J₂
          have hu : (u₁ : 𝓞 F) = (u₂ : 𝓞 F) := mul_right_cancel₀ (hαJ_ne J₁) hα
          exact Prod.ext rfl (Units.ext hu)
        · intro x
          set α : 𝓞 F := αOf x.1
          have hα_ne : α ≠ 0 := by
            intro h0
            have hQ := hQ_eq i x.1.1 x.1.2
            change (NA i : ℤ) * (a i * x.1.1 ^ 2 + bc i * x.1.1 * x.1.2 + c i * x.1.2 ^ 2) =
              Algebra.norm ℤ α at hQ
            rw [x.2, h0, Algebra.norm_zero] at hQ
            have hNA_int : (0 : ℤ) < (NA i : ℤ) := Nat.cast_pos.mpr (hNA_pos i)
            have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
            exact (mul_pos hNA_int hn_int).ne' hQ
          have hmem : α ∈ A i :=
            (x.1.1 • bA i 0 + x.1.2 • bA i 1 : A i).property
          have hdvd : A i ∣ Ideal.span {α} :=
            Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
          obtain ⟨J, hJ_mul'⟩ := hdvd
          have hJ_mul : J * A i = Ideal.span {α} := by rw [mul_comm]; exact hJ_mul'.symm
          have hJ_norm : Ideal.absNorm J = n := by
            have h1 : Ideal.absNorm J * NA i = Ideal.absNorm (Ideal.span {α}) := by
              change Ideal.absNorm J * Ideal.absNorm (A i) = _
              rw [← map_mul, hJ_mul]
            rw [Ideal.absNorm_span_singleton] at h1
            have hQ := hQ_eq i x.1.1 x.1.2
            change (NA i : ℤ) * (a i * x.1.1 ^ 2 + bc i * x.1.1 * x.1.2 + c i * x.1.2 ^ 2) =
              Algebra.norm ℤ α at hQ
            rw [x.2] at hQ
            have h2 : (Algebra.norm ℤ α).natAbs = n * NA i := by
              rw [← hQ, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm]
            rw [h2] at h1
            exact Nat.eq_of_mul_eq_mul_right (hNA_pos i) h1
          have hJ_ne : J ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hJ_norm; omega
          have hJ_in : (⟨J, hJ_norm⟩ : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}) ∈ Ji := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [clsOf]
            have hcl_eq : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ =
                (ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (hA_ne i)⟩)⁻¹ :=
              ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨α, hα_ne, hJ_mul⟩
            rw [hcl_eq, inv_inv, hA_cl i, e_cl.apply_symm_apply]
          let Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji} :=
            ⟨⟨J, hJ_norm⟩, hJ_in⟩
          have hassoc : Associated (αJ Jsub) α :=
            Ideal.span_singleton_eq_span_singleton.mp ((hαJ_eq Jsub).symm.trans hJ_mul)
          obtain ⟨u, hu⟩ := hassoc
          refine ⟨(Jsub, u), ?_⟩
          apply Subtype.ext
          have hα_eq : αOf (toS (Jsub, u)).1 = αOf x.1 := by
            rw [htoS_α, mul_comm, hu]
          have hsub_eq : (toS (Jsub, u)).1.1 • bA i 0 + (toS (Jsub, u)).1.2 • bA i 1 =
              x.1.1 • bA i 0 + x.1.2 • bA i 1 :=
            Subtype.ext (by simpa [αOf, e0, e1] using hα_eq)
          have hlin := Fintype.linearIndependent_iff.mp (bA i).linearIndependent
            ![(toS (Jsub, u)).1.1 - x.1.1, (toS (Jsub, u)).1.2 - x.1.2] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                sub_smul]
              rw [← add_sub_add_comm, hsub_eq, sub_self])
          ext
          · exact sub_eq_zero.mp (hlin 0)
          · exact sub_eq_zero.mp (hlin 1)
      haveI : Finite {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} :=
        Finite.of_surjective toS hbij.surjective
      letI : Fintype {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} :=
        Fintype.ofFinite _
      -- Rewrite RHS inner sum over h as sum over S_i
      have hrhs_i :
          (∑ h : ZMod m × ZMod m,
            w i h * (Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ)) =
          ∑ x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)},
            w i ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) := by
        have hcard_eq : ∀ h : ZMod m × ZMod m,
            Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =
            (Finset.univ.filter (fun x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =>
              ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) = h)).card := by
          intro h
          let e_fib : {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} ≃
              {x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} //
                x ∈ Finset.univ.filter (fun x => ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) = h)} :=
            { toFun := fun v => ⟨⟨v.1, v.2.2.2⟩, by simp [Prod.ext_iff, v.2.1, v.2.2.1]⟩
              invFun := fun x => ⟨x.1.1, by
                have hx := (Finset.mem_filter.mp x.2).2
                exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx, x.1.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e_fib, Nat.card_eq_fintype_card]
          exact Fintype.card_coe _
        simp_rw [hcard_eq]
        rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
          (g := fun x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =>
            ((x.1.1 : ZMod m), (x.1.2 : ZMod m))) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) (w i)]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hrhs_i]
      let e_orb := Equiv.ofBijective toS hbij
      rw [← Equiv.sum_comp e_orb (fun x => w i ((x.1.1 : ZMod m), (x.1.2 : ZMod m)))]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji})
          (u : (𝓞 F)ˣ),
          w i (((toS (Jsub, u)).1.1 : ZMod m), ((toS (Jsub, u)).1.2 : ZMod m)) =
            (wF : ℂ)⁻¹ * χ Jsub.1.1 := by
        intro Jsub u
        rw [hw_eval i]
        change (wF : ℂ)⁻¹ * (χ (A i))⁻¹ * χ (Ideal.span {αOf (toS (Jsub, u)).1}) = _
        rw [htoS_α]
        have hspan : Ideal.span {(u : 𝓞 F) * αJ Jsub} = Jsub.1.1 * A i := by
          rw [hαJ_eq Jsub]; exact Ideal.span_singleton_mul_left_unit u.isUnit _
        rw [hspan, hχ_mul, mul_comm (χ Jsub.1.1) (χ (A i)), mul_assoc,
          ← mul_assoc (χ (A i))⁻¹, inv_mul_cancel₀ (hchiA_ne i), one_mul]
      have heq : ∀ Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji},
          (∑ u : (𝓞 F)ˣ, w i (((e_orb (Jsub, u)).1.1 : ZMod m),
            ((e_orb (Jsub, u)).1.2 : ZMod m))) = χ Jsub.1.1 := by
        intro Jsub
        trans ∑ _ : (𝓞 F)ˣ, (wF : ℂ)⁻¹ * χ Jsub.1.1
        · refine Finset.sum_congr rfl fun u _ => hterm Jsub u
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          change (wF : ℂ) * _ * _ = _
          rw [mul_inv_cancel₀ hwF_ne, one_mul]
      simp_rw [heq]
      symm
      exact Finset.sum_attach Ji (fun J => χ J.1)
  exact ⟨k, a, bc, c, w, hforms, hweq, hcoeff⟩

