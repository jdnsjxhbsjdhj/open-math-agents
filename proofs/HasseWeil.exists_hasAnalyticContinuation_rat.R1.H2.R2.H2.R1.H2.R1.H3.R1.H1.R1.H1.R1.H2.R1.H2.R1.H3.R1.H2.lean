import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @drdedge
-- Collapsed: the sub-reductions and proofs below are inlined unchanged, renamed into
-- local OMA.C_/OMA.S_ names.

-- ===== reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1 =====
-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @drdedge

/-!
# Divisibility by l of the formal points

Let `P = (x, y)` be a nonzero formal point, so `x` is not integral. The polynomial
`Φ l - x ΨSq l` is monic of degree `l ^ 2`, and its next coefficient is
`x l ^ 2` plus an integral number, so not integral. Hence some root `r` is not
integral; it is not a root of `ΨSq l`. A point `R` over `r` is formal, `l • R`
is not zero (H1), and its `x`-coordinate is `x` (H2), so `l • R = ± P`.
-/

namespace OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Polynomial
open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

section
open Polynomial
open scoped Classical

variable {L K : Type} [Field L] [Field K]

section
variable {B : Subalgebra ℤ L} {ψ : B →+* K}

lemma rAdd {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z + z') = a.val ∧ ψ a = ψ b * (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z * z') = a.val ∧ ψ a = ψ b * (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (-z) = a.val ∧ ψ a = ψ b * (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

end

/-- The elements with a residue form a subring. -/
lemma exS (ψ : integralClosure ℤ L →+* K) : ∃ S : Subring L, ∀ z, z ∈ S ↔
    ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u :=
  ⟨{ carrier := {z | ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧
        ψ a = ψ b * u}
     mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rMul h h'⟩
     one_mem' := ⟨1, 1, 1, by simp, by simp, by simp⟩
     add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rAdd h h'⟩
     zero_mem' := ⟨0, 0, 1, by simp, by simp, by simp⟩
     neg_mem' := fun ⟨_, h⟩ => ⟨_, rNeg h⟩ }, fun _ => Iff.rfl⟩

/-- A root of a monic polynomial whose coefficients have residues has a residue. -/
lemma root_memP (ψ : integralClosure ℤ L →+* K) (f : L[X]) (hf : f.Monic)
    (hc : ∀ i, ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * f.coeff i = a.val ∧
      ψ a = ψ b * u) (z : L) (hz : f.IsRoot z) :
    ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u := by
  have hb : ∀ i, ∃ b : integralClosure ℤ L, ψ b ≠ 0 ∧
      b.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    obtain ⟨_, a, b, hb, e, -⟩ := hc i
    exact ⟨b, hb, e ▸ a.2⟩
  choose b hb0 hbi using hb
  let s := ∏ i ∈ Finset.range (f.natDegree + 1), b i
  have hs0 : ψ s ≠ 0 := by
    simp only [s, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb0 i
  have hsc : ∀ i, s.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · have e : s = b i * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j :=
        (Finset.mul_prod_erase _ _ hi).symm
      have e2 : s.val * f.coeff i =
          (∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j).val * ((b i).val * f.coeff i) := by
        rw [e, Subalgebra.coe_mul]; ring
      rw [e2]
      exact mul_mem (Subtype.prop _) (hbi i)
    · have : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
      rw [this, mul_zero]
      exact zero_mem _
  have hl : scaleRoots f s.val ∈ lifts (algebraMap (integralClosure ℤ L) L) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_scaleRoots]
    have hm : f.coeff j * s.val ^ (f.natDegree - j) ∈ integralClosure ℤ L := by
      by_cases hj : j < f.natDegree
      · obtain ⟨m, hm⟩ : ∃ m, f.natDegree - j = m + 1 := ⟨f.natDegree - j - 1, by omega⟩
        rw [hm, pow_succ]
        have : f.coeff j * (s.val ^ m * s.val) = s.val ^ m * (s.val * f.coeff j) := by ring
        rw [this]
        exact mul_mem (pow_mem s.2 _) (hsc j)
      · by_cases hj' : j = f.natDegree
        · rw [hj', ← leadingCoeff, hf.leadingCoeff, Nat.sub_self, pow_zero, mul_one]
          exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          exact zero_mem _
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl ((monic_scaleRoots_iff _).2 hf)
  have hint : IsIntegral (integralClosure ℤ L) (s.val * z) := by
    refine ⟨q, hqm, ?_⟩
    rw [← eval_map, hq, scaleRoots_eval_mul, hz.eq_zero, mul_zero]
  have hint' : IsIntegral ℤ (s.val * z) := isIntegral_trans _ hint
  refine ⟨ψ ⟨_, hint'⟩ / ψ s, ⟨_, hint'⟩, s, hs0, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hs0]

/-- Division polynomials of a curve over a subring have coefficients in it. -/
lemma coeffs (S : Subring L) (W : WeierstrassCurve L) (h1 : W.a₁ ∈ S) (h2 : W.a₂ ∈ S)
    (h3 : W.a₃ ∈ S) (h4 : W.a₄ ∈ S) (h6 : W.a₆ ∈ S) (n : ℤ) (i : ℕ) :
    (W.ΨSq n).coeff i ∈ S ∧ (W.Φ n).coeff i ∈ S := by
  let W₀ : WeierstrassCurve S := ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h6⟩⟩
  have e : W₀.map S.subtype = W := rfl
  rw [← e, WeierstrassCurve.map_ΨSq, WeierstrassCurve.map_Φ, coeff_map, coeff_map]
  exact ⟨(_ : S).2, (_ : S).2⟩

lemma quadS (S : Subring L) (b1 b0 : L) (h1 : b1 ∈ S) (h0 : b0 ∈ S) (i : ℕ) :
    (X ^ 2 + C b1 * X + C b0 : L[X]).coeff i ∈ S := by
  rcases i with _ | _ | _ | i <;> simp [coeff_X_pow, coeff_X, coeff_C] <;>
    first | exact h1 | exact h0

/-- On a curve with coefficients in `S`, if `x ∈ S` then `y ∈ S`. -/
lemma yS (S : Subring L) (W : WeierstrassCurve L) (h1 : W.a₁ ∈ S) (h2 : W.a₂ ∈ S)
    (h3 : W.a₃ ∈ S) (h4 : W.a₄ ∈ S) (h6 : W.a₆ ∈ S)
    (root : ∀ f : L[X], f.Monic → (∀ i, f.coeff i ∈ S) → ∀ z, f.IsRoot z → z ∈ S)
    (x y : L) (hE : W.toAffine.Equation x y) (hx : x ∈ S) : y ∈ S := by
  rw [WeierstrassCurve.Affine.equation_iff] at hE
  let f : L[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X + C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))
  have hf : f.Monic := by simp only [f]; monicity!
  refine root f hf (fun i => ?_) y ?_
  · have m1 : W.a₁ * x + W.a₃ ∈ S := add_mem (mul_mem h1 hx) h3
    have m0 : -(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ∈ S :=
      neg_mem (add_mem (add_mem (add_mem (pow_mem hx 3) (mul_mem h2 (pow_mem hx 2)))
        (mul_mem h4 hx)) h6)
    exact quadS S _ _ m1 m0 i
  · simp only [f, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination hE

end

/-- A point killed by `n` is a root of the `n`-th division polynomial. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (W : WeierstrassCurve F), W.IsElliptic →
    ∀ (n : ℕ) (x y : F) (h : W.toAffine.Nonsingular x y),
      n • (Affine.Point.some x y h : W.toAffine.Point) = 0 → (W.ΨSq (n : ℤ)).eval x = 0

/-- The `x`-coordinate of `n • P` is `Φ n / ΨSq n` at `x(P)`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (W : WeierstrassCurve F), W.IsElliptic →
    ∀ (n : ℕ) (x y : F) (h : W.toAffine.Nonsingular x y) (x' y' : F)
      (h' : W.toAffine.Nonsingular x' y'),
      n • (Affine.Point.some x y h : W.toAffine.Point) = Affine.Point.some x' y' h' →
      x' * (W.ΨSq (n : ℤ)).eval x = (W.Φ (n : ℤ)).eval x

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro tor fx v Q ψ hψ W D hW k cres c1 c2 c3 c4 c6 res Xp E1 ℓ hℓ hℓp P hP
  rcases hP with hP0 | ⟨x, y, h, hPx, hbad⟩
  · exact ⟨0, Or.inl rfl, by rw [hP0]; exact nsmul_zero ℓ⟩
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have coef (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  obtain ⟨S, hS⟩ := exS ψ
  have conv (z : L) (u : K) (h : res z u) : z ∈ S := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact (hS z).mpr ⟨u, a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (hz : z ∈ S) : ∃ u, res z u := by
    obtain ⟨u, a, b, hb, h1, h2⟩ := (hS z).mp hz
    exact ⟨u, a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have root : ∀ f : L[X], f.Monic → (∀ i, f.coeff i ∈ S) → ∀ z, f.IsRoot z → z ∈ S :=
    fun f hf hc z hz => (hS z).mpr (root_memP ψ f hf (fun i => (hS _).mp (hc i)) z hz)
  haveI := hW
  let W' : WeierstrassCurve L := W.toAffine.baseChange L
  have hW' : W'.IsElliptic := (inferInstance : (W.map (algebraMap ℚ L)).IsElliptic)
  have m1 : W'.a₁ ∈ S := (hS _).mpr ⟨_, coef _ _ c1⟩
  have m2 : W'.a₂ ∈ S := (hS _).mpr ⟨_, coef _ _ c2⟩
  have m3 : W'.a₃ ∈ S := (hS _).mpr ⟨_, coef _ _ c3⟩
  have m4 : W'.a₄ ∈ S := (hS _).mpr ⟨_, coef _ _ c4⟩
  have m6 : W'.a₆ ∈ S := (hS _).mpr ⟨_, coef _ _ c6⟩
  have hl0 : ((ℓ : ℤ) : L) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hlp : ¬ (p.val : ℤ) ∣ (ℓ : ℤ) ^ 2 := by
    intro hd
    have h1 : p.val ∣ ℓ ^ 2 := by exact_mod_cast hd
    have h2 : p.val ∣ ℓ := fact.out.dvd_of_dvd_pow h1
    exact hℓp ((Nat.prime_dvd_prime_iff_eq fact.out hℓ).mp h2).symm
  have hinv : (((ℓ : ℤ) : L) ^ 2)⁻¹ ∈ S := by
    have hb := ne _ hlp
    refine (hS _).mpr ⟨(ψ (((ℓ : ℤ) ^ 2 : ℤ) : integralClosure ℤ L))⁻¹ * ψ 1, 1,
      (((ℓ : ℤ) ^ 2 : ℤ) : integralClosure ℤ L), hb, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast, OneMemClass.coe_one]
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero _ hl0)
    · exact (mul_inv_cancel_left₀ hb _).symm
  have psiInt : ∀ z, (W'.ΨSq (ℓ : ℤ)).eval z = 0 → z ∈ S := by
    intro z hz
    let f := C (((ℓ : ℤ) : L) ^ 2)⁻¹ * W'.ΨSq (ℓ : ℤ)
    have hf : f.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_ΨSq _ hl0]
      exact inv_mul_cancel₀ (pow_ne_zero _ hl0)
    refine root f hf (fun i => ?_) z ?_
    · rw [coeff_C_mul]; exact mul_mem hinv (coeffs S W' m1 m2 m3 m4 m6 _ i).1
    · simp only [f, IsRoot, eval_mul, eval_C, hz, mul_zero]
  have hx : x ∉ S := fun hx => by
    obtain ⟨u, hu⟩ := unconv x hx
    obtain ⟨w, hw⟩ := unconv y (yS S W' m1 m2 m3 m4 m6 root x y h.1 hx)
    exact hbad u w ⟨hu, hw⟩
  have hl2 : 2 ≤ ℓ := hℓ.two_le
  have hdeg : (ℓ : ℤ).natAbs = ℓ := Int.natAbs_natCast ℓ
  let F : L[X] := W'.Φ (ℓ : ℤ) - C x * W'.ΨSq (ℓ : ℤ)
  have hΦd : (W'.Φ (ℓ : ℤ)).natDegree = ℓ ^ 2 := by rw [natDegree_Φ, hdeg]
  have hΨd : (W'.ΨSq (ℓ : ℤ)).natDegree = ℓ ^ 2 - 1 := by rw [natDegree_ΨSq _ hl0, hdeg]
  have hFm : F.Monic := by
    refine Monic.sub_of_left (leadingCoeff_Φ _ _) (degree_lt_degree ?_)
    calc (C x * W'.ΨSq (ℓ : ℤ)).natDegree ≤ (W'.ΨSq (ℓ : ℤ)).natDegree := natDegree_C_mul_le _ _
      _ = ℓ ^ 2 - 1 := hΨd
      _ < ℓ ^ 2 := by have : 0 < ℓ ^ 2 := by positivity
                      omega
      _ = _ := hΦd.symm
  have hcoef : F.coeff (ℓ ^ 2 - 1) = (W'.Φ (ℓ : ℤ)).coeff (ℓ ^ 2 - 1) - x * ((ℓ : ℤ) : L) ^ 2 := by
    simp only [F, coeff_sub, coeff_C_mul]
    have := coeff_ΨSq W' (ℓ : ℤ)
    rw [hdeg] at this
    rw [this]
  obtain ⟨r, hr, hrS⟩ : ∃ r ∈ F.roots, r ∉ S := by
    by_contra hall
    push Not at hall
    let s : Multiset S := F.roots.attach.map fun z => ⟨z.1, hall z.1 z.2⟩
    have hs : s.map Subtype.val = F.roots := by
      simp only [s, Multiset.map_map]
      exact Multiset.attach_map_val F.roots
    let G : S[X] := (s.map fun a => X - C a).prod
    have hG : G.map S.subtype = F := by
      simp only [G, Polynomial.map_multiset_prod, Multiset.map_map]
      have : ((Polynomial.map S.subtype) ∘ fun a : S => X - C a) =
          (fun z : L => X - C z) ∘ Subtype.val := by
        funext a
        simp
      rw [this, ← Multiset.map_map, hs]
      exact ((IsAlgClosed.splits F).eq_prod_roots_of_monic hFm).symm
    have hm : F.coeff (ℓ ^ 2 - 1) ∈ S := by
      rw [← hG, coeff_map]
      exact (G.coeff _).2
    rw [hcoef] at hm
    have h1 : x * ((ℓ : ℤ) : L) ^ 2 ∈ S := by
      have := sub_mem ((coeffs S W' m1 m2 m3 m4 m6 (ℓ : ℤ) (ℓ ^ 2 - 1)).2) hm
      rwa [sub_sub_cancel] at this
    apply hx
    have := mul_mem h1 hinv
    rwa [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl0), mul_one] at this
  have hrF : F.IsRoot r := (mem_roots hFm.ne_zero).mp hr
  have hΨr : (W'.ΨSq (ℓ : ℤ)).eval r ≠ 0 := fun h0 => hrS (psiInt r h0)
  obtain ⟨y', hy'⟩ : ∃ y', W'.toAffine.Equation r y' := by
    let g : L[X] := X ^ 2 + C (W'.a₁ * r + W'.a₃) * X +
      C (-(r ^ 3 + W'.a₂ * r ^ 2 + W'.a₄ * r + W'.a₆))
    have hg : g.Monic := by simp only [g]; monicity!
    have hgd : g.degree ≠ 0 := by
      have : g.natDegree = 2 := by simp only [g]; compute_degree!
      rw [degree_eq_natDegree hg.ne_zero, this]
      decide
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hgd
    refine ⟨t, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [g, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at ht
    linear_combination ht
  have hns : W'.toAffine.Nonsingular r y' :=
    (Affine.equation_iff_nonsingular (W := W'.toAffine)).mp hy'
  let R0 : Xp := Affine.Point.some r y' hns
  have hE1 : ∀ (y'' : L) (h'' : W'.toAffine.Nonsingular r y''),
      E1 (Affine.Point.some r y'' h'') := fun y'' h'' =>
    Or.inr ⟨r, y'', h'', rfl, fun u w huw => hrS (conv r u huw.1)⟩
  have hne : ℓ • R0 ≠ 0 := fun h0 => hΨr (tor L W' hW' ℓ r y' hns h0)
  rcases hl : ℓ • R0 with _ | ⟨x', y'', h''⟩
  · exact absurd hl hne
  have hfx := fx L W' hW' ℓ r y' hns x' y'' h'' hl
  have hFr : (W'.Φ (ℓ : ℤ)).eval r = x * (W'.ΨSq (ℓ : ℤ)).eval r := by
    have := hrF.eq_zero
    simp only [F, eval_sub, eval_mul, eval_C] at this
    linear_combination this
  have hxx : x' = x := mul_right_cancel₀ hΨr (hfx.trans hFr)
  subst hxx
  rcases Affine.Y_eq_of_X_eq h''.1 h.1 rfl with hy | hy
  · subst hy
    exact ⟨R0, hE1 y' hns, by rw [hl, hPx]⟩
  · refine ⟨-R0, ?_, ?_⟩
    · exact hE1 _ _
    · have hn : ℓ • -R0 = -(ℓ • R0) := by
        exact neg_nsmul R0 ℓ
      rw [hn, hl, hPx, Affine.Point.neg_some]
      simp only [hy, Affine.negY_negY]

end OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @drdedge
-- Division polynomials and points killed by n, from the x(nP) link.

-- The x(nP) link below is copied from the proof on main,
-- proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- (https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean),
-- with its own source and credit lines kept as they were:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356750
-- Credit: @drdedge for the induction and sq_sub. We retain the full coordinate conclusion.
-- The three inputs are proved below using the arguments of #357224, #357180 and #357164.

open WeierstrassCurve Polynomial

namespace DivisionSequence

variable {K : Type} [CommRing K] (W : WeierstrassCurve K)

private noncomputable def w (i : ℤ) := if Even i then (1 : K[X]) else W.Ψ₂Sq^2


private lemma dbl (m : ℤ) : W.preΨ (2*m) = W.preΨ m * (W.preΨ (m-1)^2 * W.preΨ (m+2) - W.preΨ (m-2)*W.preΨ (m+1)^2) := by
  simp only [preΨ_even]
  ring

private lemma plus (m : ℤ) : W.preΨ (2*m+1) =
    w W (m+1)*W.preΨ (m+2)*W.preΨ m^3 - w W m*W.preΨ (m-1)*W.preΨ (m+1)^3 := by
  simp only [preΨ_odd, w, Int.even_add, Int.not_even_one]
  by_cases h : Even m <;> simp [h] <;> ring

private lemma algEven (a b c d e f g q r t : K)
    (u : a*e = q*b*d-t*c^2) (v : b*f = r*c*e-t*d^2) (z : c*g = q*d*f-t*e^2) :
    c*(b^2*e-a*d^2)*(e*(d^2*g-c*f^2)) =
      (r*e*c^3-q*b*d^3)*(q*f*d^3-r*c*e^3)-t*(d*(c^2*f-b*e^2))^2 := by
  linear_combination c*d^2*(c*f^2-d^2*g)*u - d^2*(-t*c^2*d^2-b^2*e^2+b*d^3*q)*z +
    (-t*c^2*d^2*e^2-b*c^2*e^2*f+b*d^3*e^2*q-c^3*e^3*r+c^2*d^3*f*q)*v

private lemma algOdd (b c d e f g q r t : K)
    (v : b*f = r*c*e-t*d^2) (z : c*g = q*d*f-t*e^2) :
    (r*e*c^3-q*b*d^3)*(r*g*e^3-q*d*f^3) =
      q*r*(d*(c^2*f-b*e^2))*(e*(d^2*g-c*f^2))-t*(q*f*d^3-r*c*e^3)^2 := by
  linear_combination -c*e*r*(q*f*d^3-r*c*e^3)*z + d*f*q*(q*f*d^3-r*c*e^3)*v

-- The Somos-4 identity follows from the binary recurrences without division.
private lemma somos (n : ℤ) (hn : 1 ≤ n) :
    W.preΨ (n-2)*W.preΨ (n+2) = w W n*W.preΨ (n-1)*W.preΨ (n+1)-W.Ψ₃*W.preΨ n^2 := by
  by_cases small : n ≤ 3
  · have five := plus W 2
    norm_num [w] at five
    interval_cases n <;> norm_num [w, five]
    ring
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have u := somos (m-1) (by omega)
  have v := somos m (by omega)
  have z := somos (m+1) (by omega)
  have l := dbl W (m-1)
  have h := dbl W (m+1)
  have i := plus W (m-1)
  have j := plus W (m+1)
  rw [show m-1-2 = m-3 by omega, show m-1+2 = m+1 by omega,
    show m-1-1 = m-2 by omega, show m-1+1 = m by omega] at u l
  rw [show m-1+1 = m by omega, show m-1+2 = m+1 by omega, show m-1-1 = m-2 by omega] at i
  rw [show m+1-2 = m-1 by omega, show m+1+2 = m+3 by omega,
    show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at z h
  rw [show m+1+2 = m+3 by omega, show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at j
  have aw : w W (m-1) = w W (m+1) := by simp [w]
  rw [aw] at u i
  rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
  · rw [en, show 2*m-2 = 2*(m-1) by ring, show 2*m+2 = 2*(m+1) by ring,
      show 2*m-1 = 2*(m-1)+1 by ring, l, h, i, plus, dbl,
      show w W (2*m) = 1 by simp [w], one_mul]
    exact algEven _ _ _ _ _ _ _ _ _ _ u v z
  · rw [show w W (m+2) = w W m by simp [w]] at j
    have aa : w W n = w W (m+1)*w W m := by
      rw [en]; by_cases e : Even m <;> simp [w, ← Int.not_even_iff_odd, e]
    rw [aa, en, show 2*m+1-2 = 2*(m-1)+1 by ring, show 2*m+1+2 = 2*(m+1)+1 by ring,
      show 2*m+1-1 = 2*m by ring, show 2*m+1+1 = 2*(m+1) by ring, i, j, dbl, h, plus]
    exact algOdd _ _ _ _ _ _ _ _ _ v z
termination_by n.toNat
decreasing_by all_goals omega

-- The second identity propagates by Somos-4 after multiplication by preΨ (n-1).
-- Work over a characteristic-zero domain so this factor can be cancelled.
private lemma invariant [IsDomain K] [CharZero K] (n : ℤ) (hn : 1 ≤ n) :
    W.preΨ (n+2)*W.preΨ (n-1)^2 + W.preΨ (n-2)*W.preΨ (n+1)^2 =
      (6*X^2+C W.b₂*X+C W.b₄)*W.preΨ (n-1)*W.preΨ n*W.preΨ (n+1) -
        w W (n+1)*W.preΨ n^3 := by
  by_cases h : n ≤ 2
  · interval_cases n
    · norm_num [w]
    · norm_num [w, preΨ₄, Ψ₃, Ψ₂Sq, map_sub, map_mul, map_ofNat]
      have rel := congrArg (C : K →+* K[X]) W.b_relation
      simp only [map_mul, map_sub, map_pow, map_ofNat] at rel
      linear_combination X^2*rel
  let m := n-1
  have hm : 2 ≤ m := by omega
  have ih := invariant m (by omega)
  have s := somos W m (by omega)
  have t := somos W (m+1) (by omega)
  have nz : W.preΨ (m-1) ≠ 0 := W.preΨ_ne_zero (by exact_mod_cast (show m-1 ≠ 0 by omega))
  apply mul_left_cancel₀ nz
  rw [show n = m+1 by omega]
  rw [show m+1-2 = m-1 by omega, show m+1-1 = m by omega,
    show m+1+1 = m+2 by omega] at t ⊢
  rw [show w W (m+2) = w W m by simp [w]]
  linear_combination W.preΨ (m+2)*ih + W.preΨ m^2*t - W.preΨ (m+1)^2*s
termination_by n.toNat
decreasing_by omega

private lemma formulas [IsDomain K] [CharZero K] (n : ℤ) (hn : 0 ≤ n) :
    W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * X * W.Φ n * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) =
      W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
        C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2 := by
  by_cases hz : n = 0
  · subst n; simp [Φ_neg, ΨSq_neg]; constructor <;> ring
  have i := invariant W n (by omega)
  have s := somos W n (by omega)
  have b : W.Ψ₂Sq = 4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆ := by
    norm_num [Ψ₂Sq, map_ofNat]
  have d : W.Ψ₃ = 3*X^4+C W.b₂*X^3+3*C W.b₄*X^2+3*C W.b₆*X+C W.b₈ := rfl
  simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq, show n+1+1 = n+2 by omega,
    show n-1-1 = n-2 by omega, add_sub_cancel_right, sub_add_cancel]
  by_cases e : Even n
  · simp only [w, Int.even_add, Int.even_sub, Int.not_even_one, e, iff_false,
      not_true_eq_false, if_false, if_true, d] at s i ⊢
    constructor
    · linear_combination -W.Ψ₂Sq*W.preΨ n*i + W.Ψ₂Sq^2*W.preΨ n^4*b
    · linear_combination -X*W.Ψ₂Sq*W.preΨ n*i + W.Ψ₂Sq^2*W.preΨ n^2*s +
        (X*W.Ψ₂Sq^2*W.preΨ n^4 + W.Ψ₂Sq*W.preΨ n^2*W.preΨ (n-1)*W.preΨ (n+1))*b
  · simp only [w, Int.even_add, Int.even_sub, Int.not_even_one, e, if_false, if_true, d] at s i ⊢
    constructor
    · linear_combination -W.Ψ₂Sq*W.preΨ n*i + W.preΨ n^4*b
    · linear_combination -X*W.Ψ₂Sq*W.preΨ n*i + W.preΨ n^2*s +
        (X*W.preΨ n^4 + W.Ψ₂Sq*W.preΨ n^2*W.preΨ (n-1)*W.preΨ (n+1))*b

end DivisionSequence

private lemma HC :
  ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) (n : ℤ),
    W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * X * W.Φ n * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) =
      W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
        C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2 := by
  intro R _ W n
  -- Specialize the polynomial identities from the free commutative ring on R.
  let U : WeierstrassCurve (MvPolynomial R ℤ) :=
    ⟨MvPolynomial.X W.a₁, MvPolynomial.X W.a₂, MvPolynomial.X W.a₃,
      MvPolynomial.X W.a₄, MvPolynomial.X W.a₆⟩
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) id
  have hu : U.map f = W := by ext <;> simp [U, f]
  have h := DivisionSequence.formulas U |n| (abs_nonneg _)
  have s := congrArg (Polynomial.map f) h.1
  have t := congrArg (Polynomial.map f) h.2
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C, ← map_Φ, ← map_ΨSq] at s t
  simp only [← U.map_b₂ f, ← U.map_b₄ f, ← U.map_b₆ f, ← U.map_b₈ f, hu] at s t
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn] at s t
    exact ⟨s, t⟩
  · rw [abs_of_nonpos hn, show -n+1 = -(n-1) by ring, show -n-1 = -(n+1) by ring] at s t
    simp only [Φ_neg, ΨSq_neg] at s t
    exact ⟨(add_comm _ _).trans s, (mul_comm _ _).trans t⟩

section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial

private lemma HP :
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    (∀ (x₁ y₁ x₂ y₂ : K) (h₁ : W.toAffine.Nonsingular x₁ y₁)
        (h₂ : W.toAffine.Nonsingular x₂ y₂), x₁ ≠ x₂ →
      ∃ (x₃ y₃ : K) (h₃ : W.toAffine.Nonsingular x₃ y₃) (x₄ y₄ : K)
        (h₄ : W.toAffine.Nonsingular x₄ y₄),
        Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₃ y₃ h₃ ∧
        Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₄ y₄ h₄ ∧
        (x₁ - x₂) ^ 2 * (x₃ + x₄) =
          2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ∧
    ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (W.Ψ₂Sq.eval x = 0 → (2 : ℤ) • Affine.Point.some x y h = 0) ∧
      (W.Ψ₂Sq.eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
          ((W.Φ 2).eval x / W.Ψ₂Sq.eval x) y'), (2 : ℤ) • Affine.Point.some x y h =
            Affine.Point.some _ y' h') := by
  classical
  intro K _ W _
  constructor
  · intro x y u v h k hx
    have e := (equation_iff x y).mp h.1
    have f := (equation_iff u v).mp k.1
    rw [sub_eq_add_neg (Point.some x y h), neg_some, add_of_X_ne hx, add_of_X_ne hx]
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    simp only [slope_of_X_ne hx, addX, negY, b₂, b₄, b₆]
    have d := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2*e + 2*f
  · intro x y h
    have e := (equation_iff x y).mp h.1
    have sq : W.Ψ₂Sq.eval x = (y - W.toAffine.negY x y)^2 := by
      simp only [Ψ₂Sq, eval_add, eval_mul, eval_C, eval_X, eval_pow, negY, b₂, b₄, b₆]
      linear_combination -4*e
    rw [sq, two_smul]
    constructor
    · intro hz
      exact add_self_of_Y_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
    · intro hn
      have d : y - W.toAffine.negY x y ≠ 0 := fun hz => hn (by rw [hz]; ring)
      have hy := sub_ne_zero.mp d
      have xd : W.toAffine.addX x x (W.toAffine.slope x x y y) =
          (W.Φ 2).eval x / (y - W.toAffine.negY x y)^2 := by
        rw [slope_of_Y_ne rfl hy, addX, Φ_two]
        simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, b₄, b₆, b₈]
        field_simp
        simp only [negY]
        linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x)*e
      rw [← xd, add_self_of_Y_ne hy]
      exact ⟨_, _, rfl⟩
end
namespace Specialization
-- Positive-index form of the argument in https://github.com/lefttosolve2/open-math-agents/pull/357154

open WeierstrassCurve Polynomial

namespace DivisionSequence

variable {K : Type} [Field K] (W : WeierstrassCurve K) (x : K)

private noncomputable def p (i : ℤ) := (W.preΨ i).eval x
private noncomputable def w (i : ℤ) := if Even i then (1 : K) else (W.Ψ₂Sq.eval x)^2


private lemma dbl (m : ℤ) : p W x (2*m) = p W x m * (p W x (m-1)^2 * p W x (m+2) - p W x (m-2)*p W x (m+1)^2) := by
  simp only [p, preΨ_even, eval_sub, eval_mul, eval_pow]
  ring

private lemma plus (m : ℤ) : p W x (2*m+1) =
    w W x (m+1)*p W x (m+2)*p W x m^3 - w W x m*p W x (m-1)*p W x (m+1)^3 := by
  simp only [p, preΨ_odd, eval_sub, eval_mul, eval_pow, w, Int.even_add, Int.not_even_one]
  by_cases h : Even m <;> simp [h] <;> ring

private lemma somos (n : ℤ) (hn : 1 ≤ n) :
    p W x (n-2)*p W x (n+2) = w W x n*p W x (n-1)*p W x (n+1)-(W.Ψ₃.eval x)*p W x n^2 := by
  have s := congrArg (eval x) (_root_.DivisionSequence.somos W n hn)
  by_cases e : Even n <;> simpa only [p, w, _root_.DivisionSequence.w, e, if_true, if_false,
    eval_mul, eval_sub, eval_pow, eval_one] using s

private lemma regular [W.IsElliptic] (h : (W.Ψ₃.eval x) = 0) : (W.Ψ₂Sq.eval x) ≠ 0 := by
  let a := W.b₂ + 12*x
  let b := W.b₄ + W.b₂*x + 6*x^2
  have rel : 4*(W.Ψ₃.eval x) = a*(W.Ψ₂Sq.eval x)-b^2 := by
    simp only [a, b, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    linear_combination W.b_relation
  have disc : W.Δ = -a^2*(W.Ψ₃.eval x) - 8*b^3 - 27*(W.Ψ₂Sq.eval x)^2 + 9*a*b*(W.Ψ₂Sq.eval x) := by
    simp only [a, b, Δ, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    linear_combination 6*x*(W.b₂+6*x)*W.b_relation
  intro hb
  have hz : b = 0 := by simpa [h, hb] using rel
  exact W.isUnit_Δ.ne_zero (by simpa [h, hb, hz] using disc)

private lemma four (h : (W.Ψ₃.eval x) = 0) (hb : (W.Ψ₂Sq.eval x) ≠ 0) : p W x 4 ≠ 0 := by
  have e : p W x 4 = (6*x^2 + W.b₂*x + W.b₄)*(W.Ψ₃.eval x)-(W.Ψ₂Sq.eval x)^2 := by
    simp only [p, preΨ_four, preΨ₄, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow,
      eval_X, eval_C, eval_ofNat]
    linear_combination x^2*W.b_relation
  simp [e, h, hb]

-- At a zero of the third division polynomial the zero indices are exactly 3ℤ.
private lemma thirds (h : (W.Ψ₃.eval x) = 0) (hb : (W.Ψ₂Sq.eval x) ≠ 0) (n : ℤ) (hn : 0 ≤ n) :
    p W x n = 0 ↔ n % 3 = 0 := by
  by_cases small : n ≤ 4
  · have hf := four W x h hb
    interval_cases n <;> first | exact iff_of_false hf (by decide) | norm_num [p, h]
  let m := n / 2
  have l := thirds h hb (m-2) (by omega)
  have i := thirds h hb (m-1) (by omega)
  have j := thirds h hb m (by omega)
  have k := thirds h hb (m+1) (by omega)
  have r := thirds h hb (m+2) (by omega)
  have aw (s : ℤ) : w W x s ≠ 0 := by unfold w; split <;> simp [hb]
  rcases show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega with e | e | e
  · have jm := j.mpr e
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [jm]; omega
    · rw [en, plus]; simp [jm, aw, i, k]; omega
  · have im := i.mpr (by omega)
    have rm := r.mpr (by omega)
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [im, rm, j, l, k]; omega
    · rw [en, plus]; simp [im, rm]; omega
  · have lm := l.mpr (by omega)
    have km := k.mpr (by omega)
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [lm, km, j, i, r]; omega
    · rw [en, plus]; simp [km, aw, r, j]; omega
termination_by n.toNat
decreasing_by all_goals omega

private lemma adjacent (hd : (W.Ψ₃.eval x) ≠ 0) (n : ℤ) (hn : 0 ≤ n) (h : p W x n = 0) : p W x (n+1) ≠ 0 := by
  by_cases small : n ≤ 1
  · interval_cases n <;> simp [p] at *
  intro h'
  have s := somos W x (n-1) (by omega)
  rw [show n-1+2 = n+1 by omega, show n-1+1 = n by omega, h, h'] at s
  have prev : p W x (n-1) = 0 := by simpa [hd] using s
  exact adjacent hd (n-1) (by omega) prev (by simpa using h)
termination_by n.toNat
decreasing_by omega

private lemma odd_ne (hd : (W.Ψ₃.eval x) ≠ 0) (hb : (W.Ψ₂Sq.eval x) = 0) (n : ℤ) (hn : 0 ≤ n) (ho : ¬Even n) :
    p W x n ≠ 0 := by
  by_cases small : n ≤ 2
  · interval_cases n <;> norm_num [p] at *
  intro hz
  have he : ¬Even (n-2) := by simpa using ho
  have ih := odd_ne hd hb (n-2) (by omega) he
  have s := somos W x (n-2) (by omega)
  rw [show n-2+2 = n by omega, hz, show w W x (n-2) = 0 by simp only [w, if_neg he, hb]; ring] at s
  simp [hd, ih] at s
termination_by n.toNat
decreasing_by omega

lemma coprime [W.IsElliptic] (n : ℤ) (hn : 0 < n) (hz : (W.ΨSq n).eval x = 0) :
    (W.Φ n).eval x ≠ 0 := by
  rw [WeierstrassCurve.Φ, eval_sub, eval_mul, hz, mul_zero, zero_sub, neg_ne_zero, eval_mul, eval_mul]
  rw [WeierstrassCurve.ΨSq, eval_mul, eval_pow] at hz
  change p W x n ^ 2 * eval x (if Even n then W.Ψ₂Sq else 1) = 0 at hz
  change p W x (n+1) * p W x (n-1) * eval x (if Even n then 1 else W.Ψ₂Sq) ≠ 0
  by_cases hb : (W.Ψ₂Sq.eval x) = 0
  · have hd : (W.Ψ₃.eval x) ≠ 0 := fun h => regular W x h hb
    have he : Even n := by
      by_contra ho
      rw [if_neg ho, eval_one, mul_one] at hz
      exact pow_ne_zero 2 (odd_ne W x hd hb n (by omega) ho) hz
    rw [if_pos he, eval_one, mul_one]
    exact mul_ne_zero (odd_ne W x hd hb (n+1) (by omega) (by rw [Int.even_add]; simp [he]))
      (odd_ne W x hd hb (n-1) (by omega) (by rw [Int.even_sub]; simp [he]))
  have hp : p W x n = 0 := by split at hz <;> simpa [hb] using hz
  refine mul_ne_zero ?_ (by split <;> simp [hb])
  by_cases hd : (W.Ψ₃.eval x) = 0
  · have hm := (thirds W x hd hb n (by omega)).mp hp
    rw [Ne, mul_eq_zero, thirds W x hd hb (n+1) (by omega), thirds W x hd hb (n-1) (by omega)]
    omega
  refine mul_ne_zero (adjacent W x hd n (by omega) hp) ?_
  intro hm
  exact adjacent W x hd (n-1) (by omega) hm (by simpa using hp)

end DivisionSequence

private lemma HD :
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 1 ≤ n → ∀ x : K, ¬((W.Φ n).eval x = 0 ∧ (W.ΨSq n).eval x = 0) := by
  rintro K _ W hW n hn x ⟨hφ, hψ⟩
  exact DivisionSequence.coprime W x n (by omega) hψ hφ
end Specialization

open scoped Classical
lemma sq_sub (R : Type) [CommRing R] (W : WeierstrassCurve R) (m : ℤ) :
    (W.Φ m - X * W.ΨSq m) ^ 2 = W.ΨSq (m + 1) * W.ΨSq (m - 1) := by
  simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq]
  have h1 : Even (m + 1) ↔ ¬Even m := Int.even_add_one
  have h2 : Even (m - 1) ↔ ¬Even m := Int.even_sub_one
  by_cases hm : Even m <;> simp only [hm, h1, h2, if_true, if_false, not_true, not_false_iff] <;> ring

private theorem xnP : ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 0 < n → ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ((W.ΨSq n).eval x = 0 → (n : ℤ) • Affine.Point.some x y h = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
          ((W.Φ n).eval x / (W.ΨSq n).eval x) y'),
        (n : ℤ) • Affine.Point.some x y h = Affine.Point.some _ y' h') := by
  intro K _ W hW n hn x y h
  set P := Affine.Point.some x y h with hPdef
  let A : ℕ → Prop := fun m => ((W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0) ∧
    ((W.ΨSq m).eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
      ((W.Φ m).eval x / (W.ΨSq m).eval x) y'), (m : ℤ) • P = Affine.Point.some _ y' h')
  have xof : ∀ m : ℕ, A m → ∀ a b (hb : W.toAffine.Nonsingular a b),
      (m : ℤ) • P = Affine.Point.some a b hb →
        (W.ΨSq m).eval x ≠ 0 ∧ a = (W.Φ m).eval x / (W.ΨSq m).eval x := by
    intro m hA a b hb e
    by_cases hs : (W.ΨSq m).eval x = 0
    · exact absurd (e.symm.trans (hA.1 hs)) (Affine.Point.some_ne_zero _)
    · obtain ⟨y', h', e'⟩ := hA.2 hs
      rw [e'] at e
      exact ⟨hs, (Affine.Point.some.inj e).1.symm⟩
  have mkA0 : ∀ m : ℕ, (W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0 → A m :=
    fun m hs e => ⟨fun _ => e, fun hs' => absurd hs hs'⟩
  have mkA1 : ∀ (m : ℕ) (a b : K) (hb : W.toAffine.Nonsingular a b), (W.ΨSq m).eval x ≠ 0 →
      (m : ℤ) • P = Affine.Point.some a b hb → a = (W.Φ m).eval x / (W.ΨSq m).eval x → A m := by
    intro m a b hb hs e ha
    subst ha
    exact ⟨fun hs' => absurd hs' hs, fun _ => ⟨b, hb, e⟩⟩
  have A1 : A 1 := by
    refine mkA1 1 x y h (by simp) (by simp [hPdef]) (by simp)
  have A2 : A 2 := by
    have := HP K W hW
    obtain ⟨_, hd⟩ := this
    show (_ → _) ∧ (_ → _)
    simp only [Nat.cast_ofNat, ΨSq_two]
    exact hd x y h
  have hψ2 : W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp [WeierstrassCurve.Ψ₂Sq]
  have hφ2 : (W.Φ 2).eval x = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
    simp [Φ_two]
  have step : ∀ m : ℕ, 1 ≤ m → A m → A (m + 1) → A (m + 2) := by
    intro m hm Am Am1
    have hc := HC K W ((m + 1 : ℕ) : ℤ)
    have i2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have i0 : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℕ) : ℤ) := by push_cast; ring
    have hE := sq_sub K W ((m + 1 : ℕ) : ℤ)
    rw [i2, i0] at hc hE
    obtain ⟨hC, hC2⟩ := hc
    have hC' := congrArg (eval x) hC
    have hC2' := congrArg (eval x) hC2
    have hE' := congrArg (eval x) hE
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at hC' hC2' hE'
    have hD0 := Specialization.HD K W hW m hm x
    have hD1 := Specialization.HD K W hW (m + 1) (by omega) x
    have e2 : ((m + 2 : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P + P := by
      rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul]
    have e0 : ((m : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P - P := by
      rw [show ((m + 1 : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul,
        add_sub_cancel_right]
    have e2' : ((m + 2 : ℕ) : ℤ) • P = ((m : ℕ) : ℤ) • P + (2 : ℤ) • P := by
      rw [← add_zsmul]; congr 1
    set s0 := (W.ΨSq ((m : ℕ) : ℤ)).eval x with hs0
    set s1 := (W.ΨSq ((m + 1 : ℕ) : ℤ)).eval x with hs1
    set s2 := (W.ΨSq ((m + 2 : ℕ) : ℤ)).eval x with hs2
    set f0 := (W.Φ ((m : ℕ) : ℤ)).eval x with hf0
    set f1 := (W.Φ ((m + 1 : ℕ) : ℤ)).eval x with hf1
    set f2 := (W.Φ ((m + 2 : ℕ) : ℤ)).eval x with hf2
    by_cases h1 : s1 = 0
    · have Q1 : ((m + 1 : ℕ) : ℤ) • P = 0 := Am1.1 h1
      have hf1 : f1 ≠ 0 := fun hf => hD1 ⟨hf, h1⟩
      rw [h1] at hE' hC'
      have hss : s2 * s0 = f1 ^ 2 := by linear_combination -hE'
      have hs2 : s2 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have hs0 : s0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have e0n : ((m : ℕ) : ℤ) • P = Affine.Point.some x (W.toAffine.negY x y)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) := by
        rw [e0, Q1, zero_sub]; rfl
      have hx0 : x = f0 / s0 := (xof m Am _ _ _ e0n).2
      have hf0x : f0 = x * s0 := by rw [hx0]; field_simp
      have hkey : f2 * s0 = x * s2 * s0 := by
        rw [hf0x] at hC'; linear_combination hC' - 2 * x * hss
      have hx2 : x = f2 / s2 := by
        rw [eq_div_iff hs2]; exact mul_right_cancel₀ hs0 (by linear_combination -hkey)
      refine mkA1 (m + 2) x y h hs2 ?_ hx2
      rw [e2, Q1, zero_add]
    · obtain ⟨y1, hy1, Q1⟩ := Am1.2 h1
      set x1 := f1 / s1 with hx1def
      have hf1x : f1 = x1 * s1 := by rw [hx1def]; field_simp
      by_cases hx : x1 = x
      · by_cases h0 : s0 = 0
        · have Q0 : ((m : ℕ) : ℤ) • P = 0 := Am.1 h0
          have hf0 : f0 ≠ 0 := fun hf => hD0 ⟨hf, h0⟩
          rw [h0] at hC'
          rw [hf1x, hx] at hC' hC2'
          have hc1 : f0 * s2 = s1 ^ 2 * W.Ψ₂Sq.eval x := by
            rw [hψ2]; linear_combination hC'
          have hc2 : f2 * f0 = s1 ^ 2 * (W.Φ 2).eval x := by
            rw [hφ2]; linear_combination hC2'
          rw [Q0, zero_add] at e2'
          have hA2 := A2
          simp only [A, Nat.cast_ofNat, ΨSq_two] at hA2
          by_cases hp : W.Ψ₂Sq.eval x = 0
          · have hs2 : s2 = 0 := by
              rw [hp, mul_zero] at hc1
              exact (mul_eq_zero.1 hc1).resolve_left hf0
            exact mkA0 (m + 2) hs2 (e2'.trans (hA2.1 hp))
          · obtain ⟨y', h', e2p⟩ := hA2.2 hp
            have hs2 : s2 ≠ 0 := by
              intro hz; rw [hz, mul_zero] at hc1
              exact hp ((mul_eq_zero.1 hc1.symm).resolve_left (pow_ne_zero 2 h1))
            refine mkA1 (m + 2) _ _ h' hs2 (e2'.trans e2p) ?_
            rw [div_eq_div_iff hp hs2]
            have hz : f0 * ((W.Φ 2).eval x * s2 - f2 * W.Ψ₂Sq.eval x) = 0 := by
              linear_combination (W.Φ 2).eval x * hc1 - W.Ψ₂Sq.eval x * hc2
            have := (mul_eq_zero.1 hz).resolve_left hf0
            linear_combination this
        · obtain ⟨y0, hy0, Q0⟩ := Am.2 h0
          have hs2 : s2 = 0 := by
            rw [hf1x, hx] at hE'
            have : s2 * s0 = 0 := by linear_combination -hE'
            exact (mul_eq_zero.1 this).resolve_right h0
          refine mkA0 (m + 2) hs2 ?_
          rcases (Affine.Point.X_eq_iff (h₁ := hy1) (h₂ := h)).1 hx with hq | hq
          · exfalso
            have : ((m : ℕ) : ℤ) • P = 0 := by rw [e0, Q1, hq]; exact sub_self _
            exact Affine.Point.some_ne_zero _ (Q0.symm.trans this)
          · rw [e2, Q1, hq]; exact neg_add_cancel _
      · obtain ⟨x3, y3, h3, x4, y4, h4, ep, em, hsum⟩ := (HP K W hW).1 x1 y1 x y hy1 h hx
        have e0' : ((m : ℕ) : ℤ) • P = Affine.Point.some x4 y4 h4 := by rw [e0, Q1]; exact em
        obtain ⟨h0', hx4'⟩ := xof m Am _ _ _ e0'
        have h0 : s0 ≠ 0 := h0'
        have hx4 : x4 = f0 / s0 := hx4'
        have hf0x : f0 = x4 * s0 := by rw [hx4]; field_simp
        have hD : f1 - x * s1 ≠ 0 := by
          intro hz; apply hx; rw [hx1def, div_eq_iff h1]; linear_combination hz
        have hs2 : s2 ≠ 0 := by
          intro hz; apply hD
          have : (f1 - x * s1) ^ 2 = 0 := by rw [hE', hz, zero_mul]
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        have hkey : s2 * s0 * x3 = f2 * s0 := by
          rw [hf0x, hf1x] at hC'
          rw [hf1x] at hE'
          linear_combination s1 ^ 2 * hsum - (x3 + x4) * hE' - hC'
        refine mkA1 (m + 2) x3 y3 h3 hs2 ?_ ?_
        · rw [e2, Q1]; exact ep
        · rw [eq_div_iff hs2]
          exact mul_right_cancel₀ h0 (by linear_combination hkey)
  have hall : ∀ m : ℕ, 1 ≤ m → A m ∧ A (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨A1, A2⟩
    | succ k hk ih => exact ⟨ih.2, step k hk ih.1 ih.2⟩
  exact (hall n hn).1

theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro F _ W hW n x y h hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_contra hne
    obtain ⟨y', h', e⟩ := (xnP F W hW n hn x y h).2 hne
    rw [natCast_zsmul, hz] at e
    exact Affine.Point.some_ne_zero _ e.symm

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @drdedge
-- Division polynomials and the x-coordinate of n • P, from the x(nP) link.

-- The x(nP) link below is copied from the proof on main,
-- proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- (https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean),
-- with its own source and credit lines kept as they were:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356750
-- Credit: @drdedge for the induction and sq_sub. We retain the full coordinate conclusion.
-- The three inputs are proved below using the arguments of #357224, #357180 and #357164.

-- (the x(nP) link and its helpers are the copy given above in this file)

theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro F _ W hW n x y h x' y' h' e
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_nsmul] at e
    exact absurd e.symm (Affine.Point.some_ne_zero _)
  · by_cases hs : (W.ΨSq (n : ℤ)).eval x = 0
    · have e0 := (xnP F W hW n hn x y h).1 hs
      rw [natCast_zsmul, e] at e0
      exact absurd e0 (Affine.Point.some_ne_zero _)
    · obtain ⟨y'', h'', e2⟩ := (xnP F W hW n hn x y h).2 hs
      rw [natCast_zsmul, e] at e2
      rw [(Affine.Point.some.inj e2).1, div_mul_cancel₀ _ hs]

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.main (_root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1) (_root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2)
