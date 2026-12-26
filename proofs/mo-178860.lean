import OMAStatements.S_mo_178860
import Mathlib

/-!
# Polynomial Height Bound for Defining Equations of the Singular Locus (MO-178860)

We give an unconditional positive answer to Martin Orr's question (MO-178860): for every triple of
positive integers `m, n, d`, there exist constants `m', d' : ℕ` and `a, b : ℝ` (`0 < m'`, `0 < a`,
`0 ≤ b`) depending only on `m, n, d` such that for any `H : ℝ` and any polynomials
`f_1, ..., f_m ∈ ℚ̄[x_1, ..., x_n]` of total degree at most `d` and absolute multiplicative
coefficient height at most `H` (without assuming `(f_1, ..., f_m)` is radical), the singular locus
`Sing V` of `V = {x ∈ ℚ̄^n | f_1(x) = ⋯ = f_m(x) = 0}` equals `{x ∈ ℚ̄^n | g_1(x) = ⋯ = g_{m'}(x) = 0}`
for polynomials `g_1, ..., g_{m'} ∈ ℚ̄[x_1, ..., x_n]` of total degree at most `d'` and absolute
multiplicative coefficient height at most `a * H ^ b`.

## Proof Architecture
1. **Mahler Measure & Integer Polynomial Height Bound**: Using Chevalley valuation extensions from
   `ℤ_{(p)}` to `ℚ̄`, the ultrametric Gauss lemma, and complex embeddings of finite extensions of
   `ℚ`, we prove `1 ≤ absMultHeight α` and `absMultHeight (P(c)) ≤ ‖P‖₁ · H^(∑ᵢ degᵢ P)` for every
   fixed `P ∈ ℤ[c_1, ..., c_N]` whenever `absMultHeight (c i) ≤ H`.
2. **Jacobian Criterion on Equidimensional Radical Decompositions**: We show that every regular
   local ring is an integral domain and characterize `singularLocus V` via pairwise component
   intersections and Jacobian minors whenever `V = ⋃_β Z(J_β)` with each `J_β` radical and pure
   equidimensional of dimension `k_β` without cross-component containments.
3. **Constructible Spreading-Out of Generic Prime Decompositions**: Over a finitely generated
   `ℚ`-domain `A` with fraction field `K`, we combine Noether normalization, separable primitive
   elements, and Grothendieck generic freeness to localize `A` at a single nonzero `q ∈ A` so that
   the minimal primes `𝔭_β` of `√(F_1, ..., F_m) ⊆ K[x_1, ..., x_n]` specialize for every
   `φ : A[q⁻¹] → ℚ̄` to radical, pure equidimensional ideals `φ(I_β) ⊆ ℚ̄[x_1, ..., x_n]` of
   dimension `k_β` with no cross-component containments.
4. **Noetherian Induction over Coefficient Space `ℚ[c_1, ..., c_N]`**: Partitioning the affine
   space of `m`-tuples of degree-`≤ d` polynomials into finitely many locally closed `ℚ`-strata
   and clearing denominators on each stratum yields explicit integer-polynomial formulas
   `G_{α, j} ∈ ℤ[c_1, ..., c_N][x_1, ..., x_n]` cutting out `Sing V_c` on each stratum, and taking
   maxima across the finitely many strata gives uniform `(m', d', a, b)`.
-/

namespace MO178860

abbrev mvSupp {σ : Type*} {R : Type*} [CommSemiring R] (P : MvPolynomial σ R) : Finset (σ →₀ ℕ) := P.support

open OMA.S_mo_178860 Polynomial

abbrev Qbar : Type := AlgebraicClosure ℚ

lemma qbar_isIntegral (α : Qbar) : IsIntegral ℚ α :=
  ((AlgebraicClosure.instIsAlgClosure ℚ).isAlgebraic.isAlgebraic α).isIntegral

lemma int_normalize_eq_abs (z : ℤ) : normalize z = |z| := by
  by_cases hz : 0 ≤ z
  · rw [Int.normalize_of_nonneg hz, abs_of_nonneg hz]
  · push Not at hz
    have h1 : normalize (-z) = -z := Int.normalize_of_nonneg (neg_nonneg.mpr hz.le)
    have heq : normalize z = normalize (-z) :=
      normalize_eq_normalize ⟨-1, by ring⟩ ⟨-1, by ring⟩
    rw [heq, h1, abs_of_neg hz]

lemma int_content_nonneg (P : ℤ[X]) : 0 ≤ P.content := by
  unfold Polynomial.content
  rw [← Finset.normalize_gcd, int_normalize_eq_abs]
  exact abs_nonneg _

lemma int_content_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : P.content ≠ 0 := fun h0 =>
  hP (Polynomial.content_eq_zero_iff.mp h0)

/-! ### Part 1. Mahler measure and polynomial height bound `H(P(c)) ≤ ‖P‖₁ · H^(∑ degᵢ P)` -/

/-- Existence and uniqueness of the primitive integer minimal polynomial of `α ∈ ℚ̄`. -/
lemma exists_unique_primitiveMinPoly (α : Qbar) :
    ∃! P : ℤ[X], IsPrimitiveMinPoly α P := by
  classical
  have halg : IsIntegral ℚ α := qbar_isIntegral α
  let f : ℚ[X] := minpoly ℚ α
  have hf_irr : Irreducible f := minpoly.irreducible halg
  have hf_mon : f.Monic := minpoly.monic halg
  have hf_ev : Polynomial.aeval α f = 0 := minpoly.aeval ℚ α
  -- Clear denominators of `f` by `D = ∏ i ≤ deg f, (f.coeff i).den > 0`
  let D : ℕ := ∏ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).den
  have hD_pos : 0 < (D : ℤ) := Nat.cast_pos.mpr
    (Finset.prod_pos fun i _ => (f.coeff i).pos)
  have hD_int : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * f.coeff i := fun i => by
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · rcases Finset.dvd_prod_of_mem (fun j => (f.coeff j).den) hi with ⟨k, hk⟩
      refine ⟨(f.coeff i).num * (k : ℤ), ?_⟩
      have hden : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff i).pos.ne'
      have hD : (D : ℚ) = ((f.coeff i).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rw [hD, Int.cast_mul, Int.cast_natCast]
      calc ((f.coeff i).num : ℚ) * (k : ℚ)
          = ((f.coeff i).num : ℚ) / ((f.coeff i).den : ℚ) * ((f.coeff i).den : ℚ) * (k : ℚ) := by
              rw [div_mul_cancel₀ _ hden]
        _ = ((f.coeff i).den : ℚ) * (k : ℚ) * f.coeff i := by
              rw [Rat.num_div_den (f.coeff i)]; ring
    · have h0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Finset.mem_range] at hi; omega)
      exact ⟨0, by simp [h0]⟩
  choose z hz using hD_int
  let P₀ : ℤ[X] := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (z i)
  have hP₀_map : P₀.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f := by
    ext i
    simp only [P₀, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_C_mul]
    by_cases hi : i < f.natDegree + 1
    · rw [if_pos hi]; exact hz i
    · rw [if_neg hi, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hD_qpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hP₀_lc : P₀.leadingCoeff = (D : ℤ) := by
    have hlc := congrArg Polynomial.leadingCoeff hP₀_map
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_mon.leadingCoeff, mul_one] at hlc
    exact Int.cast_injective (by simpa using hlc)
  have hP₀_nz : P₀ ≠ 0 := fun h => hD_pos.ne' (by rw [h, Polynomial.leadingCoeff_zero] at hP₀_lc; exact hP₀_lc.symm)
  let P : ℤ[X] := P₀.primPart
  have hP_prim : P.IsPrimitive := P₀.isPrimitive_primPart
  have hcont_eq : P₀ = Polynomial.C P₀.content * P := P₀.eq_C_content_mul_primPart
  have hcont_nz : P₀.content ≠ 0 := int_content_ne_zero hP₀_nz
  have hcont_pos : 0 < P₀.content := lt_of_le_of_ne (int_content_nonneg P₀) hcont_nz.symm
  have hP_lc_pos : 0 < P.leadingCoeff := by
    have hlc := congrArg Polynomial.leadingCoeff hcont_eq
    rw [hP₀_lc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
    exact pos_of_mul_pos_right (hlc ▸ hD_pos) hcont_pos.le
  have hP_map : P.map (Int.castRingHom ℚ) =
      Polynomial.C ((D : ℚ) / (P₀.content : ℚ)) * f := by
    have hc0 : (P₀.content : ℚ) ≠ 0 := by exact_mod_cast hcont_nz
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hcont_eq
    rw [hP₀_map, Polynomial.map_mul, Polynomial.map_C] at hm
    ext i
    have hi := congrArg (fun q : ℚ[X] => q.coeff i) hm
    simp only [Polynomial.coeff_C_mul, eq_intCast] at hi ⊢
    field_simp at hi ⊢
    linarith
  have hu_q : IsUnit (Polynomial.C ((D : ℚ) / (P₀.content : ℚ))) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (div_ne_zero hD_qpos.ne' (by exact_mod_cast hcont_nz)))
  have hP_irr : Irreducible P :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mpr
      (hP_map ▸ (associated_unit_mul_left f _ hu_q).symm.irreducible hf_irr)
  have hP_ev : Polynomial.eval₂ (algebraMap ℤ Qbar) α P = 0 := by
    have hev : Polynomial.eval₂ (algebraMap ℚ Qbar) α (P.map (Int.castRingHom ℚ)) = 0 := by
      rw [hP_map, Polynomial.eval₂_mul, show Polynomial.eval₂ (algebraMap ℚ Qbar) α f = 0 from hf_ev,
        mul_zero]
    rwa [Polynomial.eval₂_map, show (algebraMap ℚ Qbar).comp (Int.castRingHom ℚ) =
      algebraMap ℤ Qbar from RingHom.ext fun _ => by simp] at hev
  refine ⟨P, ⟨hP_ev, hP_lc_pos, hP_irr⟩, fun Q ⟨hQ_ev, hQ_lc, hQ_irr⟩ => ?_⟩
  have hQ_deg : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hQ_ev hQ_lc
    rw [Polynomial.leadingCoeff_C] at hQ_lc
    rw [Polynomial.eval₂_C] at hQ_ev
    have : (Q.coeff 0 : Qbar) ≠ 0 := by exact_mod_cast hQ_lc.ne'
    exact this hQ_ev
  have hQ_prim : Q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have hce := Q.eq_C_content_mul_primPart
    rcases hQ_irr.isUnit_or_isUnit hce with hu | hu
    · have hiu : IsUnit Q.content := Polynomial.isUnit_C.mp hu
      rcases Int.isUnit_iff.mp hiu with h1 | hm1
      · exact h1
      · exfalso; have : 0 ≤ Q.content := int_content_nonneg Q; omega
    · exfalso
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hcd := congrArg Polynomial.natDegree hce
      rw [Polynomial.natDegree_C_mul (int_content_ne_zero hQ_irr.ne_zero), hd] at hcd
      omega
  have hQ_qirr : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hQ_prim).mp hQ_irr
  have hQ_dvd : f ∣ Q.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α (by
    change Polynomial.eval₂ (algebraMap ℚ Qbar) α (Q.map (Int.castRingHom ℚ)) = 0
    rw [Polynomial.eval₂_map, show (algebraMap ℚ Qbar).comp (Int.castRingHom ℚ) =
      algebraMap ℤ Qbar from RingHom.ext fun _ => by simp]
    exact hQ_ev)
  rcases hQ_dvd with ⟨r, hr⟩
  have hr_unit : IsUnit r := (hQ_qirr.isUnit_or_isUnit hr).resolve_left hf_irr.not_isUnit
  have hassoc_Q : Associated (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) :=
    (hr ▸ associated_mul_unit_right f r hr_unit).symm.trans
      (hP_map ▸ (associated_unit_mul_left f _ hu_q).symm)
  -- Two primitive polynomials in `ℤ[X]` associated in `ℚ[X]` are `±` each other!
  rcases hassoc_Q with ⟨u, hu⟩
  have hu0 : Polynomial.natDegree (u : ℚ[X]) = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  let c : ℚ := (u : ℚ[X]).coeff 0
  have huc : (u : ℚ[X]) = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hu0
  have hc_nz : c ≠ 0 := fun h => u.ne_zero (by rw [huc, h, map_zero])
  have hmul_Z : Polynomial.C (c.den : ℤ) * P = Polynomial.C c.num * Q := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_C]
    change Polynomial.C (c.den : ℚ) * P.map (Int.castRingHom ℚ) =
      Polynomial.C (c.num : ℚ) * Q.map (Int.castRingHom ℚ)
    rw [← hu, huc]
    have hc_eq : (c.den : ℚ) * c = (c.num : ℚ) := by
      have hd : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
      calc (c.den : ℚ) * c = (c.num : ℚ) / (c.den : ℚ) * (c.den : ℚ) := by
            rw [mul_comm, Rat.num_div_den c]
        _ = (c.num : ℚ) := div_mul_cancel₀ _ hd
    calc Polynomial.C (c.den : ℚ) * (Q.map (Int.castRingHom ℚ) * Polynomial.C c)
        = (Polynomial.C (c.den : ℚ) * Polynomial.C c) * Q.map (Int.castRingHom ℚ) := by ring
      _ = Polynomial.C (c.num : ℚ) * Q.map (Int.castRingHom ℚ) := by
          rw [← Polynomial.C_mul, hc_eq]

  have hcont_Z := congrArg Polynomial.content hmul_Z
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul,
    Polynomial.isPrimitive_iff_content_eq_one.mp hP_prim,
    Polynomial.isPrimitive_iff_content_eq_one.mp hQ_prim, mul_one, mul_one,
    int_normalize_eq_abs, int_normalize_eq_abs, abs_of_nonneg (Int.natCast_nonneg c.den)] at hcont_Z
  have hlc_Z := congrArg Polynomial.leadingCoeff hmul_Z
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C] at hlc_Z
  have hcnum_pos : 0 < c.num := pos_of_mul_pos_left
    (hlc_Z ▸ mul_pos (Nat.cast_pos.mpr c.pos) hP_lc_pos) hQ_lc.le
  rw [abs_of_pos hcnum_pos] at hcont_Z
  have heq_num_den : (c.den : ℤ) = c.num := hcont_Z
  rw [← heq_num_den] at hmul_Z
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr c.pos.ne')) hmul_Z.symm

/-- Mahler measure `|lc(P)| · ∏_{z ∈ roots_ℂ(P)} max(1, ‖z‖)` of an integer polynomial `P`. -/
noncomputable def mahler (P : ℤ[X]) : ℝ :=
  |(P.leadingCoeff : ℝ)| * (((P.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod)

lemma absMultHeight_eq_of_isPrimitiveMinPoly {α : Qbar} {P : ℤ[X]}
    (hP : IsPrimitiveMinPoly α P) :
    absMultHeight α = (mahler P) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
  have hset : {h : ℝ | ∃ Q : ℤ[X], IsPrimitiveMinPoly α Q ∧
      h = ((Q.leadingCoeff : ℝ) *
        (((Q.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod)) ^
          ((1 : ℝ) / (Q.natDegree : ℝ))} =
      {(mahler P) ^ ((1 : ℝ) / (P.natDegree : ℝ))} := by
    obtain ⟨P₁, hP₁, huniq⟩ := exists_unique_primitiveMinPoly α
    have hPP₁ : P = P₁ := huniq P hP
    ext h; simp only [Set.mem_singleton_iff]; change (∃ Q : ℤ[X], _) ↔ _
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQP : Q = P := (huniq Q hQ).trans hPP₁.symm
      subst hQP
      rw [mahler, abs_of_pos (Int.cast_pos.mpr hP.2.1)]
    · rintro rfl
      refine ⟨P, hP, ?_⟩
      rw [mahler, abs_of_pos (Int.cast_pos.mpr hP.2.1)]
  rw [absMultHeight, hset, csInf_singleton]

lemma one_le_prod_max_one {s : Multiset ℂ} :
    (1 : ℝ) ≤ (s.map (fun z : ℂ => max 1 ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖a‖) ih

lemma one_le_mahler {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ mahler P := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have h1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    have : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs hlc
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h1 one_le_prod_max_one

lemma mahler_mul {P Q : ℤ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mahler (P * Q) = mahler P * mahler Q := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hPC : P.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP
  have hQC : Q.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  simp only [mahler, Polynomial.leadingCoeff_mul, Int.cast_mul, abs_mul,
    Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hPC hQC),
    Multiset.map_add, Multiset.prod_add]
  ring

lemma mahler_pow {P : ℤ[X]} (hP : P ≠ 0) (k : ℕ) :
    mahler (P ^ k) = (mahler P) ^ k := by
  induction k with
  | zero => simp [mahler]
  | succ k ih => rw [pow_succ, mahler_mul (pow_ne_zero k hP) hP, ih, pow_succ]

lemma mahler_C_mul {m : ℤ} (hm : m ≠ 0) {P : ℤ[X]} (hP : P ≠ 0) :
    mahler (Polynomial.C m * P) = |(m : ℝ)| * mahler P := by
  rw [mahler_mul (Polynomial.C_ne_zero.mpr hm) hP]
  have hC : mahler (Polynomial.C m) = |(m : ℝ)| := by
    unfold mahler
    rw [Polynomial.leadingCoeff_C, Polynomial.map_C, Polynomial.roots_C,
      Multiset.map_zero, Multiset.prod_zero, mul_one]
  rw [hC]

lemma isPrimitiveMinPoly_natDegree_pos {α : Qbar} {P : ℤ[X]}
    (hP : IsPrimitiveMinPoly α P) : 0 < P.natDegree := by
  by_contra h0
  have hd : P.natDegree = 0 := by omega
  have heq := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hlc : 0 < P.coeff 0 := by have h := hP.2.1; rw [heq, Polynomial.leadingCoeff_C] at h; exact h
  have hev : (P.coeff 0 : Qbar) = 0 := by have h := hP.1; rw [heq, Polynomial.eval₂_C] at h; simpa using h
  exact (show (P.coeff 0 : Qbar) ≠ 0 by exact_mod_cast hlc.ne') hev

lemma one_le_absMultHeight (α : Qbar) : 1 ≤ absMultHeight α := by
  obtain ⟨P, hP, _⟩ := exists_unique_primitiveMinPoly α
  rw [absMultHeight_eq_of_isPrimitiveMinPoly hP]
  exact Real.one_le_rpow (one_le_mahler hP.2.2.ne_zero) (by positivity)

lemma absMultHeight_pow_natDegree {α : Qbar} {P : ℤ[X]} (hP : IsPrimitiveMinPoly α P) :
    (absMultHeight α) ^ P.natDegree = mahler P := by
  have hd : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (isPrimitiveMinPoly_natDegree_pos hP).ne'
  have hm : 0 ≤ mahler P := zero_le_one.trans (one_le_mahler hP.2.2.ne_zero)
  rw [absMultHeight_eq_of_isPrimitiveMinPoly hP, ← Real.rpow_natCast, ← Real.rpow_mul hm,
    one_div_mul_cancel hd, Real.rpow_one]

/-- Chevalley's valuation extension theorem: for any prime `p`, there exists a valuation subring
`V` of `ℚ̄` with `(p : ℚ̄) ∈ maximalIdeal V` (hence `v(z) ≤ 1` for all `z : ℤ` and `v(z) = 1`
whenever `¬ (p : ℤ) ∣ z`). -/
lemma exists_padic_valuationSubring (p : ℕ) (hp : p.Prime) :
    ∃ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 := by
  -- Zorn's lemma on subrings `B ≤ ℚ̄` in which `(p : B)` is not a unit!
  let S : Set (Subring Qbar) :=
    {B | ¬ ∃ b ∈ B, (p : Qbar) * b = 1}
  have hbot : (⊥ : Subring Qbar) ∈ S := by
    rintro ⟨b, hb, hpb⟩
    rcases Subring.mem_bot.mp hb with ⟨z, rfl⟩
    have hz : (p : ℤ) * z = 1 := by exact_mod_cast hpb
    have : (p : ℤ) ∣ 1 := ⟨z, hz.symm⟩
    have := Int.isUnit_iff.mp (isUnit_of_dvd_one this)
    have hp2 := hp.two_le; omega
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ B ∈ c, B ≤ ub := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hbot, by simp⟩
    · let ub : Subring Qbar := ⨆ B ∈ c, B
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      refine ⟨ub, ?_, fun B hB => le_biSup (fun A : Subring Qbar => A) hB⟩
      rintro ⟨b, hb, hpb⟩
      have hmem : b ∈ ⋃ B ∈ c, (B : Set Qbar) := by
        have heq : (ub : Set Qbar) = ⋃ B ∈ c, (B : Set Qbar) := by
          apply Set.Subset.antisymm
          · let hsub : Subring Qbar :=
              { carrier := ⋃ B ∈ c, (B : Set Qbar)
                mul_mem' := fun {x y} hx hy => by
                  rcases Set.mem_iUnion₂.mp hx with ⟨B₁, hB₁, hx₁⟩
                  rcases Set.mem_iUnion₂.mp hy with ⟨B₂, hB₂, hy₂⟩
                  rcases hdir B₁ hB₁ B₂ hB₂ with ⟨B₃, hB₃, h13, h23⟩
                  exact Set.mem_iUnion₂.mpr ⟨B₃, hB₃, B₃.mul_mem (h13 hx₁) (h23 hy₂)⟩
                one_mem' := by
                  rcases hne with ⟨B₀, hB₀⟩
                  exact Set.mem_iUnion₂.mpr ⟨B₀, hB₀, B₀.one_mem⟩
                add_mem' := fun {x y} hx hy => by
                  rcases Set.mem_iUnion₂.mp hx with ⟨B₁, hB₁, hx₁⟩
                  rcases Set.mem_iUnion₂.mp hy with ⟨B₂, hB₂, hy₂⟩
                  rcases hdir B₁ hB₁ B₂ hB₂ with ⟨B₃, hB₃, h13, h23⟩
                  exact Set.mem_iUnion₂.mpr ⟨B₃, hB₃, B₃.add_mem (h13 hx₁) (h23 hy₂)⟩
                zero_mem' := by
                  rcases hne with ⟨B₀, hB₀⟩
                  exact Set.mem_iUnion₂.mpr ⟨B₀, hB₀, B₀.zero_mem⟩
                neg_mem' := fun {x} hx => by
                  rcases Set.mem_iUnion₂.mp hx with ⟨B₁, hB₁, hx₁⟩
                  exact Set.mem_iUnion₂.mpr ⟨B₁, hB₁, B₁.neg_mem hx₁⟩ }
            have hle : ub ≤ hsub := iSup₂_le fun B hB _ hx => Set.mem_iUnion₂.mpr ⟨B, hB, hx⟩
            exact fun _ hx => hle hx
          · exact Set.iUnion₂_subset fun B hB => le_biSup (fun A : Subring Qbar => A) hB
        rwa [← heq]
      rcases Set.mem_iUnion₂.mp hmem with ⟨B, hB, hbB⟩
      exact hc hB ⟨b, hbB, hpb⟩
  obtain ⟨B, hBS, hBmax⟩ := zorn_le₀ S hchain
  -- First, `B` is a valuation subring: for every `x : Qbar`, `x ∈ B ∨ x⁻¹ ∈ B`!
  have hrel : ∀ y : Qbar, y ∉ B →
      ∃ (n : ℕ) (a : ℕ → Qbar), (∀ i, a i ∈ B) ∧
        (1 : Qbar) = (p : Qbar) * ∑ i ∈ Finset.range (n + 1), a i * y ^ i := by
    intro y hy
    have hnotS : Subring.closure ((B : Set Qbar) ∪ {y}) ∉ S := fun hs =>
      hy (by
        have heq := hBmax hs (fun b hb => Subring.subset_closure (Set.mem_union_left _ hb))
        exact heq (Subring.subset_closure (Set.mem_union_right _ rfl)))
    change ¬ ¬ ∃ b ∈ Subring.closure ((B : Set Qbar) ∪ {y}), (p : Qbar) * b = 1 at hnotS; rw [not_not] at hnotS
    rcases hnotS with ⟨w, hw, hpw⟩
    have hpoly : ∀ u ∈ Subring.closure ((B : Set Qbar) ∪ {y}),
        ∃ (n : ℕ) (a : ℕ → Qbar), (∀ i, a i ∈ B) ∧
          u = ∑ i ∈ Finset.range (n + 1), a i * y ^ i := fun u hu =>
      Subring.closure_induction
        (fun z hz => hz.elim
          (fun hzB => ⟨0, fun _ => z, fun _ => hzB, by simp⟩)
          (fun hzy => ⟨1, fun i => if i = 1 then 1 else 0,
            fun i => by by_cases h : i = 1 <;> simp [h, B.one_mem, B.zero_mem],
            by rw [Set.mem_singleton_iff.mp hzy, Finset.sum_range_succ]; simp⟩))
        ⟨0, fun _ => 0, fun _ => B.zero_mem, by simp⟩
        ⟨0, fun _ => 1, fun _ => B.one_mem, by simp⟩
        (fun _ _ _ _ ⟨n₁, a₁, ha₁, he₁⟩ ⟨n₂, a₂, ha₂, he₂⟩ =>
          ⟨max n₁ n₂,
           fun i => (if i ≤ n₁ then a₁ i else 0) + (if i ≤ n₂ then a₂ i else 0),
           fun i => B.add_mem (by split_ifs <;> [exact ha₁ i; exact B.zero_mem])
             (by split_ifs <;> [exact ha₂ i; exact B.zero_mem]),
           by
             simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
             have h1 : ∑ i ∈ Finset.range (max n₁ n₂ + 1),
                 (if i ≤ n₁ then a₁ i * y ^ i else 0) =
                 ∑ i ∈ Finset.range (n₁ + 1), a₁ i * y ^ i := by
               rw [← Finset.sum_subset (Finset.range_mono (by omega : n₁ + 1 ≤ max n₁ n₂ + 1))]
               · refine Finset.sum_congr rfl fun i hi => if_pos (by rw [Finset.mem_range] at hi; omega)
               · intro i _ hi; exact if_neg (by rw [Finset.mem_range] at hi; omega)
             have h2 : ∑ i ∈ Finset.range (max n₁ n₂ + 1),
                 (if i ≤ n₂ then a₂ i * y ^ i else 0) =
                 ∑ i ∈ Finset.range (n₂ + 1), a₂ i * y ^ i := by
               rw [← Finset.sum_subset (Finset.range_mono (by omega : n₂ + 1 ≤ max n₁ n₂ + 1))]
               · refine Finset.sum_congr rfl fun i hi => if_pos (by rw [Finset.mem_range] at hi; omega)
               · intro i _ hi; exact if_neg (by rw [Finset.mem_range] at hi; omega)
             rw [h1, h2, ← he₁, ← he₂]⟩)
        (fun _ _ ⟨n, a, ha, he⟩ =>
          ⟨n, fun i => -a i, fun i => B.neg_mem (ha i),
           by rw [he, ← Finset.sum_neg_distrib]; simp [neg_mul]⟩)
        (fun _ _ _ _ ⟨n₁, a₁, ha₁, he₁⟩ ⟨n₂, a₂, ha₂, he₂⟩ =>
          ⟨n₁ + n₂,
           fun k => ∑ ij ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter
             (fun ij => ij.1 + ij.2 = k), a₁ ij.1 * a₂ ij.2,
           fun k => B.sum_mem fun ij _ => B.mul_mem (ha₁ ij.1) (ha₂ ij.2),
           by
             rw [he₁, he₂, Finset.sum_mul_sum, ← Finset.sum_product']
             symm
             have hrew : ∀ k ∈ Finset.range (n₁ + n₂ + 1),
                 (∑ ij ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter
                   (fun ij => ij.1 + ij.2 = k), a₁ ij.1 * a₂ ij.2) * y ^ k =
                 ∑ ij ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter
                   (fun ij => ij.1 + ij.2 = k), (a₁ ij.1 * y ^ ij.1) * (a₂ ij.2 * y ^ ij.2) := by
               intro k _; rw [Finset.sum_mul]
               refine Finset.sum_congr rfl fun ij hij => ?_
               rw [← (Finset.mem_filter.mp hij).2, pow_add]; ring
             rw [Finset.sum_congr rfl hrew, ← Finset.sum_biUnion]
             · refine Finset.sum_congr ?_ fun _ _ => rfl
               ext ⟨i, j⟩
               simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                 Finset.mem_product]
               constructor
               · intro hh
                 rcases hh with ⟨_, _, hh2⟩
                 exact hh2.1
               · intro hh; exact ⟨i + j, by omega, hh, rfl⟩
             · intro k₁ _ k₂ _ hne
               exact Finset.disjoint_left.mpr fun ij h1 h2 =>
                 hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)⟩)
        hu
    -- Wait: in multiplication step above `a₁ ij.1 * a₂ ij.2 * y ^ k = a₁ ij.1 * y ^ ij.1 * (a₂ ij.2 * y ^ ij.2)`!
    obtain ⟨n, a, ha, he⟩ := hpoly w hw
    exact ⟨n, a, ha, by rw [← hpw, he]⟩
  -- Minimize `m + n` over pair of relations `(1 - p a₀) = ∑_{i=1}^m c_i x^i` and `(1 - p b₀) = ∑_{j=1}^n d_j x⁻¹^j`!
  have hno_pair : ∀ (s : ℕ) (x : Qbar), x ≠ 0 →
      ∀ (m n : ℕ), m + n = s →
        ∀ (c d : ℕ → Qbar), (∀ i, c i ∈ B) → (∀ j, d j ∈ B) →
          (∑ i ∈ Finset.range (m + 1), (p : Qbar) * c i * x ^ i = 1) →
          (∑ j ∈ Finset.range (n + 1), (p : Qbar) * d j * (x⁻¹) ^ j = 1) →
          False := by
    intro s; induction s using Nat.strong_induction_on with
    | h s ih =>
      intro x hx0 m n hs c d hc hd hm_eq hn_eq
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hm_eq
        exact hBS ⟨c 0, hc 0, hm_eq⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hn_eq
        exact hBS ⟨d 0, hd 0, hn_eq⟩
      -- Extract `1 - p * d 0` invertible? No: `(1 - p * d 0) * x^n = ∑_{j=1}^n p * d j * x^(n - j)`!
      have hreduce : ∀ {y : Qbar} (hy0 : y ≠ 0) {M N : ℕ} (hMp : 0 < M) (hNp : 0 < N)
          (hNM : N ≤ M) {C D : ℕ → Qbar} (hC : ∀ i, C i ∈ B) (hD : ∀ j, D j ∈ B),
          (∑ i ∈ Finset.range (M + 1), (p : Qbar) * C i * y ^ i = 1) →
          (∑ j ∈ Finset.range (N + 1), (p : Qbar) * D j * (y⁻¹) ^ j = 1) →
          ∃ C' : ℕ → Qbar, (∀ i, C' i ∈ B) ∧
            ∑ i ∈ Finset.range ((M - 1) + 1), (p : Qbar) * C' i * y ^ i = 1 := by
        intro y hy0 M N hMp hNp hNM C D hC hD hMeq hNeq
        -- Multiply `1 - p * D 0 = ∑_{j=1}^N p * D j * y⁻¹^j` into `hMeq`:
        -- `(1 - p * D 0) = (1 - p * D 0) * (∑_{i < M} p C i y^i) + p C M * ((1 - p D 0) * y^M)`
        -- and `(1 - p D 0) * y^M = ∑_{k=0}^{N-1} p * D (k + 1) * y^(M - 1 - k)`!
        have htop : (1 - (p : Qbar) * D 0) * y ^ M =
            ∑ k ∈ Finset.range N, (p : Qbar) * D (k + 1) * y ^ (M - 1 - k) := by
          have h1 : 1 - (p : Qbar) * D 0 =
              ∑ k ∈ Finset.range N, (p : Qbar) * D (k + 1) * (y⁻¹) ^ (k + 1) := by
            rw [Finset.sum_range_succ'] at hNeq
            simp only [pow_zero, mul_one] at hNeq
            linear_combination -hNeq
          rw [h1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [mul_assoc ((p : Qbar) * D (k + 1))]
          congr 1
          have hle : k + 1 ≤ M := by omega
          calc (y⁻¹) ^ (k + 1) * y ^ M
              = (y⁻¹) ^ (k + 1) * (y ^ (k + 1) * y ^ (M - 1 - k)) := by
                rw [← pow_add, show (k + 1) + (M - 1 - k) = M by omega]
            _ = ((y⁻¹) ^ (k + 1) * y ^ (k + 1)) * y ^ (M - 1 - k) := (mul_assoc _ _ _).symm
            _ = y ^ (M - 1 - k) := by
                rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hy0), one_mul]
        have hMsplit : ∑ i ∈ Finset.range (M + 1), (p : Qbar) * C i * y ^ i =
            (∑ i ∈ Finset.range M, (p : Qbar) * C i * y ^ i) + (p : Qbar) * C M * y ^ M :=
          Finset.sum_range_succ _ M
        have hcomb : (1 : Qbar) = (p : Qbar) * D 0 +
            (∑ i ∈ Finset.range M, (p : Qbar) * ((1 - (p : Qbar) * D 0) * C i) * y ^ i) +
            ∑ k ∈ Finset.range N, (p : Qbar) * (C M * (p : Qbar) * D (k + 1)) * y ^ (M - 1 - k) := by
          have hmul := congrArg ((1 - (p : Qbar) * D 0) * ·) hMeq
          rw [mul_one, hMsplit, mul_add, Finset.mul_sum,
            show (1 - (p : Qbar) * D 0) * ((p : Qbar) * C M * y ^ M) =
              (p : Qbar) * C M * ((1 - (p : Qbar) * D 0) * y ^ M) by ring,
            htop, Finset.mul_sum] at hmul
          have hA : ∑ i ∈ Finset.range M, (1 - (p : Qbar) * D 0) * ((p : Qbar) * C i * y ^ i) =
              ∑ i ∈ Finset.range M, (p : Qbar) * ((1 - (p : Qbar) * D 0) * C i) * y ^ i :=
            Finset.sum_congr rfl fun _ _ => by ring
          have hB : ∑ k ∈ Finset.range N, (p : Qbar) * C M * ((p : Qbar) * D (k + 1) * y ^ (M - 1 - k)) =
              ∑ k ∈ Finset.range N, (p : Qbar) * (C M * (p : Qbar) * D (k + 1)) * y ^ (M - 1 - k) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [hA, hB] at hmul
          linear_combination -hmul
        have hMp1 : (M - 1) + 1 = M := by omega
        rw [hMp1]
        have hpB : (p : Qbar) ∈ B := natCast_mem B p
        refine ⟨fun i => (if i = 0 then D 0 else 0) + (1 - (p : Qbar) * D 0) * C i +
            (if M - N ≤ i ∧ i < M then C M * (p : Qbar) * D (M - i) else 0),
          fun i => B.add_mem
            (B.add_mem (by split_ifs <;> [exact hD 0; exact B.zero_mem])
              (B.mul_mem (B.sub_mem B.one_mem (B.mul_mem hpB (hD 0))) (hC i)))
            (by split_ifs <;> [exact B.mul_mem (B.mul_mem (hC M) hpB) (hD _); exact B.zero_mem]),
          ?_⟩
        have hs1 : ∑ i ∈ Finset.range M, (p : Qbar) * (if i = 0 then D 0 else 0) * y ^ i =
            (p : Qbar) * D 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [hi]
          · intro h0; exact absurd (Finset.mem_range.mpr hMp) h0
        have hite_rw : ∑ i ∈ Finset.range M,
            (p : Qbar) * (if M - N ≤ i ∧ i < M then C M * (p : Qbar) * D (M - i) else 0) * y ^ i =
            ∑ i ∈ (Finset.range M).filter (fun i => M - N ≤ i ∧ i < M),
              (p : Qbar) * (C M * (p : Qbar) * D (M - i)) * y ^ i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : M - N ≤ i ∧ i < M <;> simp [h]
        have hsum3 : ∑ i ∈ Finset.range M,
            (p : Qbar) * ((if i = 0 then D 0 else 0) + (1 - (p : Qbar) * D 0) * C i +
              (if M - N ≤ i ∧ i < M then C M * (p : Qbar) * D (M - i) else 0)) * y ^ i =
            (p : Qbar) * D 0 +
            (∑ i ∈ Finset.range M, (p : Qbar) * ((1 - (p : Qbar) * D 0) * C i) * y ^ i) +
            ∑ i ∈ (Finset.range M).filter (fun i => M - N ≤ i ∧ i < M),
              (p : Qbar) * (C M * (p : Qbar) * D (M - i)) * y ^ i := by
          have heq : ∀ i : ℕ,
              (p : Qbar) * ((if i = 0 then D 0 else 0) + (1 - (p : Qbar) * D 0) * C i +
                (if M - N ≤ i ∧ i < M then C M * (p : Qbar) * D (M - i) else 0)) * y ^ i =
              (p : Qbar) * (if i = 0 then D 0 else 0) * y ^ i +
              (p : Qbar) * ((1 - (p : Qbar) * D 0) * C i) * y ^ i +
              (p : Qbar) * (if M - N ≤ i ∧ i < M then C M * (p : Qbar) * D (M - i) else 0) * y ^ i :=
            fun _ => by ring
          simp only [heq, Finset.sum_add_distrib, hs1, hite_rw]
        have hbij : ∑ k ∈ Finset.range N,
              (p : Qbar) * (C M * (p : Qbar) * D (k + 1)) * y ^ (M - 1 - k) =
            ∑ i ∈ (Finset.range M).filter (fun i => M - N ≤ i ∧ i < M),
              (p : Qbar) * (C M * (p : Qbar) * D (M - i)) * y ^ i :=
          Finset.sum_bij (fun k _ => M - 1 - k)
            (fun k hk => by
              have hk' : k < N := Finset.mem_range.mp hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩)
            (fun k₁ hk₁ k₂ hk₂ he => by
              have h1 : k₁ < N := Finset.mem_range.mp hk₁
              have h2 : k₂ < N := Finset.mem_range.mp hk₂
              omega)
            (fun i hi => by
              have hi' : M - N ≤ i ∧ i < M := (Finset.mem_filter.mp hi).2
              exact ⟨M - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun k hk => by
              have hk' : k < N := Finset.mem_range.mp hk
              exact congrArg (fun u => (p : Qbar) * (C M * (p : Qbar) * D u) * y ^ (M - 1 - k))
                (show k + 1 = M - (M - 1 - k) by omega))
        rw [hsum3, ← hbij, ← hcomb]
      by_cases hnm : n ≤ m
      · obtain ⟨c', hc', hm'⟩ := hreduce hx0 hm_pos hn_pos hnm hc hd hm_eq hn_eq
        exact ih ((m - 1) + n) (by omega) x hx0 (m - 1) n rfl c' d hc' hd hm' hn_eq
      · have hmn : m ≤ n := by omega
        obtain ⟨d', hd', hn'⟩ := hreduce (inv_ne_zero hx0) hn_pos hm_pos hmn hd hc
          hn_eq (by simpa only [inv_inv] using hm_eq)
        exact ih (m + (n - 1)) (by omega) x hx0 m (n - 1) rfl c d' hc hd' hm_eq hn'
  let V : ValuationSubring Qbar :=
    { B with
      mem_or_inv_mem' := fun x => by
        by_cases hx0 : x = 0
        · left; subst hx0; exact B.zero_mem
        · by_contra hnot; push Not at hnot
          obtain ⟨m, c, hc, hm⟩ := hrel x hnot.1
          obtain ⟨n, d, hd, hn⟩ := hrel x⁻¹ hnot.2
          exact hno_pair (m + n) x hx0 m n rfl c d hc hd
            (by rw [Finset.mul_sum] at hm; simpa only [mul_assoc] using hm.symm)
            (by rw [Finset.mul_sum] at hn; simpa only [mul_assoc] using hn.symm) }
  refine ⟨V, ?_⟩
  by_contra hge; push Not at hge
  have hp0 : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvinv : V.valuation ((p : Qbar)⁻¹) ≤ 1 := by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge
  exact hBS ⟨(p : Qbar)⁻¹, V.mem_of_valuation_le_one _ hvinv, mul_inv_cancel₀ hp0⟩

/-- Ultrametric Gauss valuation `max_k v(f.coeff k)` of a polynomial over `ℚ̄`. -/
noncomputable def gaussVal (V : ValuationSubring Qbar) (f : Qbar[X]) : V.ValueGroup :=
  f.support.sup fun k => V.valuation (f.coeff k)

lemma coeff_val_le_gaussVal (V : ValuationSubring Qbar) (f : Qbar[X]) (k : ℕ) :
    V.valuation (f.coeff k) ≤ gaussVal V f := by
  by_cases hk : k ∈ f.support
  · exact Finset.le_sup (f := fun i => V.valuation (f.coeff i)) hk
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]; exact zero_le

lemma gaussVal_le_iff (V : ValuationSubring Qbar) (f : Qbar[X]) (g : V.ValueGroup) :
    gaussVal V f ≤ g ↔ ∀ k : ℕ, V.valuation (f.coeff k) ≤ g :=
  ⟨fun h k => (coeff_val_le_gaussVal V f k).trans h,
   fun h => Finset.sup_le fun k _ => h k⟩

lemma gaussVal_eq_zero_iff (V : ValuationSubring Qbar) (f : Qbar[X]) :
    gaussVal V f = 0 ↔ f = 0 := by
  constructor
  · intro h; ext k
    have hk : V.valuation (f.coeff k) = 0 :=
      le_antisymm (h ▸ coeff_val_le_gaussVal V f k) zero_le
    rw [Polynomial.coeff_zero]; exact (Valuation.zero_iff V.valuation).mp hk
  · rintro rfl; unfold gaussVal; simp [bot_eq_zero]

lemma gaussVal_C_mul (V : ValuationSubring Qbar) (c : Qbar) (f : Qbar[X]) :
    gaussVal V (Polynomial.C c * f) = V.valuation c * gaussVal V f := by
  by_cases hc : c = 0
  · subst hc; unfold gaussVal; simp [bot_eq_zero]
  apply le_antisymm
  · rw [gaussVal_le_iff]; intro k
    rw [Polynomial.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (coeff_val_le_gaussVal V f k)
  · have hvc : V.valuation c ≠ 0 := fun h => hc ((Valuation.zero_iff V.valuation).mp h)
    rcases eq_or_ne f 0 with rfl | hf
    · unfold gaussVal; simp [bot_eq_zero]
    · suffices ∀ k : ℕ, V.valuation c * V.valuation (f.coeff k) ≤ gaussVal V (Polynomial.C c * f) by
        have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
        obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image f.support
          (fun k => V.valuation (f.coeff k)) hne
        have hsup : gaussVal V f = V.valuation (f.coeff k₀) :=
          le_antisymm (Finset.sup_le fun k hk => hmax k hk) (coeff_val_le_gaussVal V f k₀)
        rw [hsup]; exact this k₀
      intro k; rw [← map_mul, ← Polynomial.coeff_C_mul]
      exact coeff_val_le_gaussVal V (Polynomial.C c * f) k

lemma val_sum_le {ι : Type*} (V : ValuationSubring Qbar) (s : Finset ι) (f : ι → Qbar)
    {g : V.ValueGroup} (hg : ∀ i ∈ s, V.valuation (f i) ≤ g) :
    V.valuation (∑ i ∈ s, f i) ≤ g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact zero_le
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (Valuation.map_add V.valuation _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb)))

/-- Ultrametric Gauss's lemma: `gaussVal V (f * g) = gaussVal V f * gaussVal V g`. -/
lemma gaussVal_mul (V : ValuationSubring Qbar) (f g : Qbar[X]) :
    gaussVal V (f * g) = gaussVal V f * gaussVal V g := by
  rcases eq_or_ne f 0 with rfl | hf
  · unfold gaussVal; simp [bot_eq_zero]
  rcases eq_or_ne g 0 with rfl | hg
  · unfold gaussVal; simp [bot_eq_zero]
  apply le_antisymm
  · rw [gaussVal_le_iff]; intro k
    rw [Polynomial.coeff_mul]
    refine val_sum_le V (Finset.HasAntidiagonal.antidiagonal k) (fun ij => f.coeff ij.1 * g.coeff ij.2) fun ij _ => ?_
    rw [map_mul]; exact mul_le_mul' (coeff_val_le_gaussVal V f ij.1) (coeff_val_le_gaussVal V g ij.2)
  · -- Pick smallest `i₀` achieving `gaussVal V f` and smallest `j₀` achieving `gaussVal V g`!
    have hex_min : ∀ h : Qbar[X], h ≠ 0 →
        ∃ m : ℕ, V.valuation (h.coeff m) = gaussVal V h ∧
          ∀ i < m, V.valuation (h.coeff i) < gaussVal V h := fun h hh => by
      classical
      have hex : ∃ m : ℕ, V.valuation (h.coeff m) = gaussVal V h := by
        obtain ⟨m, _, hmax⟩ := h.support.exists_max_image
          (fun k => V.valuation (h.coeff k)) (Polynomial.support_nonempty.mpr hh)
        exact ⟨m, le_antisymm (coeff_val_le_gaussVal V h m)
          (Finset.sup_le fun k hk => hmax k hk)⟩
      exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi =>
        lt_of_le_of_ne (coeff_val_le_gaussVal V h i) (Nat.find_min hex hi)⟩
    obtain ⟨i₀, hi₀, hi_lt⟩ := hex_min f hf
    obtain ⟨j₀, hj₀, hj_lt⟩ := hex_min g hg
    have hpos_f : 0 < gaussVal V f :=
      zero_lt_iff.mpr fun h => hf ((gaussVal_eq_zero_iff V f).mp h)
    have hpos_g : 0 < gaussVal V g :=
      zero_lt_iff.mpr fun h => hg ((gaussVal_eq_zero_iff V g).mp h)
    -- Split `(f * g).coeff (i₀ + j₀)` into `(i₀, j₀)` plus all other antidiagonal pairs!
    have hmem : (i₀, j₀) ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)) := by simp
    have hrest_lt : V.valuation
        (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff ij.1 * g.coeff ij.2) <
        gaussVal V f * gaussVal V g := by
      have hterm : ∀ ij ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
          V.valuation (f.coeff ij.1 * g.coeff ij.2) < gaussVal V f * gaussVal V g := by
        intro ij hij
        rcases Finset.mem_erase.mp hij with ⟨hne, had⟩
        have hsum : ij.1 + ij.2 = i₀ + j₀ := by simpa using had
        rw [map_mul]
        by_cases h1 : ij.1 < i₀
        · rcases eq_or_ne (V.valuation (g.coeff ij.2)) 0 with h0 | hnz
          · rw [h0, mul_zero]; exact mul_pos hpos_f hpos_g
          · exact lt_of_lt_of_le
              (mul_lt_mul_of_pos_right (hi_lt ij.1 h1) (zero_lt_iff.mpr hnz))
              (mul_le_mul' le_rfl (coeff_val_le_gaussVal V g ij.2))
        · have h2 : ij.2 < j₀ := by
            have : ij.1 ≠ i₀ := fun he => hne (Prod.ext he (by omega))
            omega
          rcases eq_or_ne (V.valuation (f.coeff ij.1)) 0 with h0 | hnz
          · rw [h0, zero_mul]; exact mul_pos hpos_f hpos_g
          · exact lt_of_lt_of_le
              (mul_lt_mul_of_pos_left (hj_lt ij.2 h2) (zero_lt_iff.mpr hnz))
              (mul_le_mul' (coeff_val_le_gaussVal V f ij.1) le_rfl)
      have hrec : ∀ t : Finset (ℕ × ℕ),
          (∀ ij ∈ t, V.valuation (f.coeff ij.1 * g.coeff ij.2) < gaussVal V f * gaussVal V g) →
          V.valuation (∑ ij ∈ t, f.coeff ij.1 * g.coeff ij.2) < gaussVal V f * gaussVal V g := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, map_zero]; exact mul_pos hpos_f hpos_g
        | insert a s has ih =>
          intro ht; rw [Finset.sum_insert has]
          exact (Valuation.map_add V.valuation _ _).trans_lt
            (max_lt (ht a (Finset.mem_insert_self a s))
              (ih fun b hb => ht b (Finset.mem_insert_of_mem hb)))
      exact hrec _ hterm
    have hmain : V.valuation (f.coeff i₀ * g.coeff j₀) = gaussVal V f * gaussVal V g := by
      rw [map_mul, hi₀, hj₀]
    have hsplit : f.coeff i₀ * g.coeff j₀ =
        (f * g).coeff (i₀ + j₀) -
        ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff ij.1 * g.coeff ij.2 := by
      rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem, add_sub_cancel_right]
    have hle_max : gaussVal V f * gaussVal V g ≤
        max (V.valuation ((f * g).coeff (i₀ + j₀)))
          (V.valuation (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
            f.coeff ij.1 * g.coeff ij.2)) := by
      rw [← hmain]; conv_lhs => rw [hsplit]
      exact Valuation.map_sub V.valuation _ _
    rcases le_max_iff.mp hle_max with h1 | h2
    · exact h1.trans (coeff_val_le_gaussVal V (f * g) (i₀ + j₀))
    · exact absurd (h2.trans_lt hrest_lt) (lt_irrefl _)

lemma gaussVal_X_sub_C (V : ValuationSubring Qbar) (z : Qbar) :
    gaussVal V (Polynomial.X - Polynomial.C z) = max 1 (V.valuation z) := by
  apply le_antisymm
  · rw [gaussVal_le_iff]; intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simp
    · simp
    · simp
  · refine max_le ?_ ?_
    · have := coeff_val_le_gaussVal V (Polynomial.X - Polynomial.C z) 1
      simpa using this
    · have := coeff_val_le_gaussVal V (Polynomial.X - Polynomial.C z) 0
      simpa using this

lemma gaussVal_prod_X_sub_C {ι : Type*} (V : ValuationSubring Qbar)
    (s : Finset ι) (z : ι → Qbar) :
    gaussVal V (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))) =
      ∏ i ∈ s, max 1 (V.valuation (z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    apply le_antisymm
    · rw [gaussVal_le_iff]; intro k; rw [Polynomial.coeff_one]; split_ifs <;> simp
    · simpa using coeff_val_le_gaussVal V 1 0
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, gaussVal_mul, gaussVal_X_sub_C, ih]

lemma padic_val_int_le_one (V : ValuationSubring Qbar) (z : ℤ) :
    V.valuation (z : Qbar) ≤ 1 :=
  (V.valuation_le_one ⟨(z : Qbar), intCast_mem V.toSubring z⟩)

lemma padic_val_int_eq_one {p : ℕ} (hp : p.Prime) {V : ValuationSubring Qbar}
    (hpV : V.valuation (p : Qbar) < 1) {z : ℤ} (hndvd : ¬ (p : ℤ) ∣ z) :
    V.valuation (z : Qbar) = 1 := by
  have hcop : IsCoprime (p : ℤ) z :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hndvd
  rcases hcop with ⟨a, b, hab⟩
  have h1 : (a : Qbar) * (p : Qbar) + (b : Qbar) * (z : Qbar) = 1 := by exact_mod_cast hab
  have hvp : V.valuation (p : Qbar) < 1 := hpV
  have hap : V.valuation ((a : Qbar) * (p : Qbar)) < 1 := by
    rw [map_mul]
    rcases eq_or_ne (V.valuation (a : Qbar)) 0 with h0 | hnz
    · rw [h0, zero_mul]; exact zero_lt_one
    · exact (mul_lt_mul_of_pos_left hvp (zero_lt_iff.mpr hnz)).trans_le
        (by simp [padic_val_int_le_one V a])
  have hbz : V.valuation ((b : Qbar) * (z : Qbar)) ≤ V.valuation (z : Qbar) := by
    rw [map_mul]; exact (mul_le_mul' (padic_val_int_le_one V b) le_rfl).trans (by simp)
  have hmax : (1 : V.ValueGroup) ≤
      max (V.valuation ((a : Qbar) * (p : Qbar))) (V.valuation ((b : Qbar) * (z : Qbar))) := by
    rw [← map_one V.valuation, ← h1]; exact Valuation.map_add V.valuation _ _
  rcases le_max_iff.mp hmax with h | h
  · exact absurd (h.trans_lt hap) (lt_irrefl _)
  · exact le_antisymm (padic_val_int_le_one V z) (h.trans hbz)

lemma gaussVal_primitive_eq_one {p : ℕ} (hp : p.Prime) {V : ValuationSubring Qbar}
    (hpV : V.valuation (p : Qbar) < 1) {P : ℤ[X]} (hP : P.IsPrimitive) :
    gaussVal V (P.map (algebraMap ℤ Qbar)) = 1 := by
  apply le_antisymm
  · rw [gaussVal_le_iff]; intro k
    rw [Polynomial.coeff_map]; exact padic_val_int_le_one V (P.coeff k)
  · have hndvd : ¬ ∀ k : ℕ, (p : ℤ) ∣ P.coeff k := fun hall => by
      have hdvd : (p : ℤ) ∣ P.content :=
        Polynomial.dvd_content_iff_C_dvd.mpr
          ((⟨∑ k ∈ P.support, Polynomial.monomial k ((P.coeff k) / (p : ℤ)), Polynomial.ext fun k => by rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']; split_ifs with hk; exact (Int.mul_ediv_cancel' (hall k)).symm; simp [Polynomial.notMem_support_iff.mp hk]⟩))
      rw [Polynomial.isPrimitive_iff_content_eq_one.mp hP] at hdvd
      have := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
      have := hp.two_le; omega
    push Not at hndvd; rcases hndvd with ⟨k, hk⟩
    have := coeff_val_le_gaussVal V (P.map (algebraMap ℤ Qbar)) k
    rw [Polynomial.coeff_map, show (algebraMap ℤ Qbar) (P.coeff k) = (P.coeff k : Qbar) by simp,
      padic_val_int_eq_one hp hpV hk] at this
    exact this

lemma isPrimitive_of_isPrimitiveMinPoly {α : Qbar} {P : ℤ[X]}
    (hP : IsPrimitiveMinPoly α P) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_content_eq_one]
  have hdeg := isPrimitiveMinPoly_natDegree_pos hP
  have hce := P.eq_C_content_mul_primPart
  rcases hP.2.2.isUnit_or_isUnit hce with hu | hu
  · rcases Int.isUnit_iff.mp (Polynomial.isUnit_C.mp hu) with h1 | hm1
    · exact h1
    · exfalso; have := int_content_nonneg P; omega
  · exfalso
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hcd := congrArg Polynomial.natDegree hce
    rw [Polynomial.natDegree_C_mul (int_content_ne_zero hP.2.2.ne_zero), hd] at hcd
    omega

lemma val_mvPoly_int_le {N : ℕ} (V : ValuationSubring Qbar) (P : MvPolynomial (Fin N) ℤ)
    (x : Fin N → Qbar) :
    max 1 (V.valuation (MvPolynomial.eval₂ (algebraMap ℤ Qbar) x P)) ≤
      ∏ i : Fin N, (max 1 (V.valuation (x i))) ^ (MvPolynomial.degreeOf i P) := by
  have hprod_ge : (1 : V.ValueGroup) ≤
      ∏ i : Fin N, (max 1 (V.valuation (x i))) ^ (MvPolynomial.degreeOf i P) :=
    Finset.one_le_prod' fun i _ => one_le_pow₀ (le_max_left 1 _)
  refine max_le hprod_ge ?_
  rw [MvPolynomial.eval₂_eq']
  refine val_sum_le V (P.support) _ fun s hs => ?_
  rw [map_mul, map_prod]
  have hc : V.valuation (algebraMap ℤ Qbar (MvPolynomial.coeff s P)) ≤ 1 := by
    rw [eq_intCast]; exact padic_val_int_le_one V (MvPolynomial.coeff s P)
  calc V.valuation (algebraMap ℤ Qbar (MvPolynomial.coeff s P)) *
          ∏ i : Fin N, V.valuation (x i ^ s i)
      ≤ 1 * ∏ i : Fin N, (max 1 (V.valuation (x i))) ^ (MvPolynomial.degreeOf i P) :=
        mul_le_mul' hc (Finset.prod_le_prod' fun i _ => by
          rw [map_pow]
          calc V.valuation (x i) ^ s i
              ≤ (max 1 (V.valuation (x i))) ^ s i := pow_le_pow_left' (le_max_right 1 _) (s i)
            _ ≤ (max 1 (V.valuation (x i))) ^ (MvPolynomial.degreeOf i P) :=
                pow_le_pow_right' (le_max_left 1 _) (by rw [show MvPolynomial.degreeOf i P = (MvPolynomial.support P).sup (fun m => m i) from MvPolynomial.degreeOf_eq_sup i P]; exact Finset.le_sup (s := MvPolynomial.support P) (f := fun m : Fin N →₀ ℕ => m i) hs))
    _ = _ := one_mul _

lemma norm_mvPoly_int_le {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (x : Fin N → ℂ) :
    max 1 ‖MvPolynomial.eval₂ (algebraMap ℤ ℂ) x P‖ ≤
      max 1 (∑ s ∈ MvPolynomial.support P, |((MvPolynomial.coeff s P : ℤ) : ℝ)|) *
        ∏ i : Fin N, (max 1 ‖x i‖) ^ (MvPolynomial.degreeOf i P) := by
  have hprod_ge : (1 : ℝ) ≤ ∏ i : Fin N, (max 1 ‖x i‖) ^ (MvPolynomial.degreeOf i P) := by
    have : ∀ s : Finset (Fin N), (1 : ℝ) ≤ ∏ i ∈ s, (max 1 ‖x i‖) ^ (MvPolynomial.degreeOf i P) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left 1 _)) ih
    exact this Finset.univ
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hprod_ge) ?_
  rw [MvPolynomial.eval₂_eq']
  calc ‖∑ s ∈ MvPolynomial.support P, algebraMap ℤ ℂ (MvPolynomial.coeff s P) * ∏ i : Fin N, x i ^ s i‖
      ≤ ∑ s ∈ MvPolynomial.support P, ‖algebraMap ℤ ℂ (MvPolynomial.coeff s P) * ∏ i : Fin N, x i ^ s i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ s ∈ MvPolynomial.support P, |((MvPolynomial.coeff s P : ℤ) : ℝ)| *
          ∏ i : Fin N, (max 1 ‖x i‖) ^ (MvPolynomial.degreeOf i P) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [norm_mul, show ‖algebraMap ℤ ℂ (MvPolynomial.coeff s P)‖ =
          |((MvPolynomial.coeff s P : ℤ) : ℝ)| by rw [eq_intCast, Complex.norm_intCast], norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1 : ℝ) _) (s i)).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by rw [show MvPolynomial.degreeOf i P = (MvPolynomial.support P).sup (fun m => m i) from MvPolynomial.degreeOf_eq_sup i P]; exact Finset.le_sup (s := MvPolynomial.support P) (f := fun m : Fin N →₀ ℕ => m i) hs))
    _ = (∑ s ∈ MvPolynomial.support P, |((MvPolynomial.coeff s P : ℤ) : ℝ)|) *
          ∏ i : Fin N, (max 1 ‖x i‖) ^ (MvPolynomial.degreeOf i P) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 _) (zero_le_one.trans hprod_ge)

/-- Any rational number `q` with `(q : Qbar) ∈ V` for a valuation subring containing `p` in its
maximal ideal has `¬ p ∣ q.den`; if this holds for every prime `p`, then `q ∈ ℤ`. -/
lemma rat_isInt_of_forall_padic (q : ℚ)
    (h : ∀ (p : ℕ), p.Prime → ∀ (V : ValuationSubring Qbar),
      V.valuation (p : Qbar) < 1 → V.valuation (q : Qbar) ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = q := by
  suffices hden : q.den = 1 by
    exact ⟨q.num, by have hq := Rat.num_div_den q; rwa [hden, Nat.cast_one, div_one] at hq⟩
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨V, hpV⟩ := exists_padic_valuationSubring p hp
  have hndvd_num : ¬ (p : ℤ) ∣ q.num := fun hpn => by
    have hpd : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
      rcases hcop with ⟨a, b, hab⟩
      exact hab ▸ dvd_add (dvd_mul_of_dvd_right hpn a) (dvd_mul_of_dvd_right hpd b)
    have := Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
    have := hp.two_le; omega
  have hvnum : V.valuation (q.num : Qbar) = 1 := padic_val_int_eq_one hp hpV hndvd_num
  have hvden : V.valuation (q.den : Qbar) < 1 := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.cast_mul, map_mul]
    have hvp : V.valuation (p : Qbar) < 1 := hpV
    have hvk : V.valuation (k : Qbar) ≤ 1 := by
      have := padic_val_int_le_one V (k : ℤ); rwa [Int.cast_natCast] at this
    have hk0 : k ≠ 0 := fun h0 => q.pos.ne' (by simp [hk, h0])
    have hvk_pos : 0 < V.valuation (k : Qbar) :=
      zero_lt_iff.mpr fun h0 => (Nat.cast_ne_zero.mpr hk0) ((Valuation.zero_iff V.valuation).mp h0)
    exact (mul_lt_mul_of_pos_right hvp hvk_pos).trans_le (by simp [hvk])
  have hmul : (q.num : Qbar) = (q : Qbar) * (q.den : Qbar) := by
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      calc (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) := (div_mul_cancel₀ _ hd).symm
        _ = q * (q.den : ℚ) := by rw [Rat.num_div_den q]
    exact_mod_cast hq
  have h1 := congrArg V.valuation hmul
  rw [hvnum, map_mul] at h1
  have hlt : V.valuation (q : Qbar) * V.valuation (q.den : Qbar) < 1 := by
    rcases eq_or_ne (V.valuation (q : Qbar)) 0 with h0 | hnz
    · rw [h0, zero_mul]; exact zero_lt_one
    · exact (mul_lt_mul_of_pos_left hvden (zero_lt_iff.mpr hnz)).trans_le
        (by simp [h p hp V hpV])
  exact (h1 ▸ hlt).false

/-- Splitting of the `ℚ`-linear multiplication charpoly `(Algebra.lmul ℚ K x).charpoly` over any
algebraically closed `ℚ`-algebra `Ω` (such as `ℚ̄` or `ℂ`): it equals both
`∏ σ : (K →ₐ[ℚ] Ω), (X - C (σ x))` and `(minpoly ℚ x) ^ (finrank ℚ K / natDegree (minpoly ℚ x))`. -/
lemma embeddings_prod_eq_minpoly_pow (K Ω : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (x : K) :
    let f := minpoly ℚ x
    let d := Module.finrank ℚ K / f.natDegree
    f.natDegree * d = Module.finrank ℚ K ∧
    (∏ σ : (K →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (σ x))) =
      (f.map (algebraMap ℚ Ω)) ^ d := by
  classical
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({x} : Set K)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let S : Subfield K := E.toSubfield
  have : CharZero S := (RingHom.charZero_iff S.subtype.injective).mpr inferInstance
  let _ : Algebra ℚ S := DivisionRing.toRatAlgebra
  have : IsScalarTower ℚ S K := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun q => (RingHom.map_rat_algebraMap S.subtype q).symm)
  let f : ℚ[X] := minpoly ℚ x
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hfinE : Module.finrank ℚ E = f.natDegree := IntermediateField.adjoin.finrank hx_int
  have hfinS : Module.finrank ℚ S = f.natDegree :=
    (LinearEquiv.finrank_eq
      { toFun := fun s : S => (⟨s.1, s.2⟩ : E), invFun := fun e : E => (⟨e.1, e.2⟩ : S),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun q s => Subtype.ext (by
          simp [Algebra.smul_def]) }).trans hfinE
  have hmul : Module.finrank ℚ S * Module.finrank S K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ S K
  have hf_pos : 0 < f.natDegree := minpoly.natDegree_pos hx_int
  have hd_eq : Module.finrank ℚ K / f.natDegree = Module.finrank S K := by
    rw [← hmul, hfinS, Nat.mul_div_cancel_left _ hf_pos]
  refine ⟨by rw [hd_eq, ← hfinS, hmul], ?_⟩
  rw [hd_eq]
  have : FiniteDimensional ℚ S := Module.finite_of_finrank_pos (hfinS.symm ▸ hf_pos)
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic ℚ S := Algebra.IsAlgebraic.of_finite ℚ S
  let sVal : S →ₐ[ℚ] K :=
    { S.subtype with commutes' := fun q => RingHom.map_rat_algebraMap S.subtype q }
  let res : (K →ₐ[ℚ] Ω) → (S →ₐ[ℚ] Ω) := fun σ => σ.comp sVal
  have hfiber_card : ∀ τ : (S →ₐ[ℚ] Ω),
      (Finset.univ.filter (fun σ : (K →ₐ[ℚ] Ω) => res σ = τ)).card = Module.finrank S K := by
    intro τ
    let _ : Algebra S Ω := τ.toRingHom.toAlgebra
    have : IsScalarTower ℚ S Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun q => (τ.commutes q).symm)
    have : FiniteDimensional S K := Module.Finite.of_restrictScalars_finite ℚ S K
    have : Algebra.IsAlgebraic S K := Algebra.IsAlgebraic.of_finite S K
    have : Algebra.IsSeparable S K := Algebra.IsSeparable.of_integral S K
    let bij : (K →ₐ[S] Ω) ≃ {σ : K →ₐ[ℚ] Ω // res σ = τ} :=
      { toFun := fun ψ => ⟨ψ.restrictScalars ℚ, AlgHom.ext fun e => ψ.commutes e⟩
        invFun := fun σ => { σ.1.toRingHom with commutes' := fun e => AlgHom.congr_fun σ.2 e }
        left_inv := fun _ => AlgHom.ext fun _ => rfl
        right_inv := fun _ => Subtype.ext (AlgHom.ext fun _ => rfl) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr bij, AlgHom.card S K Ω]
  let xS : S := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hprod_group : (∏ σ : (K →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (σ x))) =
      (∏ τ : (S →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (τ xS))) ^ Module.finrank S K := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := res) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K →ₐ[ℚ] Ω => res σ = τ),
        (Polynomial.X - Polynomial.C (σ x)) = (Polynomial.X - Polynomial.C (τ xS)) := by
      intro σ hσ; rw [← (Finset.mem_filter.mp hσ).2]; rfl
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfiber_card τ]
  rw [hprod_group]; congr 1
  have hnodup : (Finset.univ.val.map (fun τ : S →ₐ[ℚ] Ω => τ xS)).Nodup := by
    refine Multiset.Nodup.map (fun τ₁ τ₂ h => ?_) Finset.univ.nodup
    let EqK : IntermediateField ℚ K :=
      { carrier := {y : K | ∃ hy : y ∈ S, τ₁ ⟨y, hy⟩ = τ₂ ⟨y, hy⟩}
        add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨S.add_mem ha hb, by
          change τ₁ (⟨_, ha⟩ + ⟨_, hb⟩) = τ₂ (⟨_, ha⟩ + ⟨_, hb⟩); rw [map_add, map_add, ea, eb]⟩
        zero_mem' := ⟨S.zero_mem, by change τ₁ 0 = τ₂ 0; simp⟩
        mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨S.mul_mem ha hb, by
          change τ₁ (⟨_, ha⟩ * ⟨_, hb⟩) = τ₂ (⟨_, ha⟩ * ⟨_, hb⟩); rw [map_mul, map_mul, ea, eb]⟩
        one_mem' := ⟨S.one_mem, by change τ₁ 1 = τ₂ 1; simp⟩
        inv_mem' := by
          intro a hmem; rcases hmem with ⟨ha, ea⟩
          refine ⟨S.inv_mem ha, ?_⟩
          have hinv : (⟨a⁻¹, S.inv_mem ha⟩ : S) = (⟨a, ha⟩ : S)⁻¹ := rfl
          rw [hinv, map_inv₀, map_inv₀, ea]
        algebraMap_mem' := fun q => ⟨E.algebraMap_mem q, by
          have h1 : (⟨algebraMap ℚ K q, E.algebraMap_mem q⟩ : S) = algebraMap ℚ S q :=
            Subtype.ext (RingHom.map_rat_algebraMap S.subtype q).symm
          rw [h1]; exact (τ₁.commutes q).trans (τ₂.commutes q).symm⟩ }
    have hle : E ≤ EqK := IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨xS.2, h⟩)
    exact AlgHom.ext fun e => (hle e.2).2
  have hdvd : (∏ τ : (S →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (τ xS))) ∣
      f.map (algebraMap ℚ Ω) := by
    have hroots : ∀ τ : S →ₐ[ℚ] Ω, Polynomial.IsRoot (f.map (algebraMap ℚ Ω)) (τ xS) := fun τ => by
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.algHom_eval₂_algebraMap]
      have h0 : Polynomial.aeval xS f = 0 := Subtype.ext (by
        have := (Polynomial.aeval_algHom_apply sVal xS f).symm
        change sVal (Polynomial.aeval xS f) = 0
        rw [this]; exact minpoly.aeval ℚ x)
      change τ (Polynomial.aeval xS f) = 0; rw [h0, map_zero]
    rw [Finset.prod_eq_multiset_prod]
    have hmap : Finset.univ.val.map (fun τ : S →ₐ[ℚ] Ω => Polynomial.X - Polynomial.C (τ xS)) =
        (Finset.univ.val.map (fun τ : S →ₐ[ℚ] Ω => τ xS)).map (fun z => Polynomial.X - Polynomial.C z) := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    have hle_r : Finset.univ.val.map (fun τ : S →ₐ[ℚ] Ω => τ xS) ≤
        (f.map (algebraMap ℚ Ω)).roots :=
      (Multiset.le_iff_subset hnodup).mpr fun z hz => by
        rcases Multiset.mem_map.mp hz with ⟨τ, _, rfl⟩
        exact (Polynomial.mem_roots ((minpoly.monic hx_int).map _).ne_zero).mpr (hroots τ)
    exact dvd_trans (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle_r))
      (Polynomial.prod_multiset_X_sub_C_dvd _)
  have hcardS : Fintype.card (S →ₐ[ℚ] Ω) = f.natDegree := by
    rw [AlgHom.card ℚ S Ω, hfinS]
  have hmon1 : (∏ τ : (S →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (τ xS))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C _
  have hmon2 : (f.map (algebraMap ℚ Ω)).Monic := (minpoly.monic hx_int).map _
  have hdeg1 : (∏ τ : (S →ₐ[ℚ] Ω), (Polynomial.X - Polynomial.C (τ xS))).natDegree =
      (f.map (algebraMap ℚ Ω)).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C _),
      Finset.sum_congr rfl (fun τ _ => Polynomial.natDegree_X_sub_C (τ xS)),
      Finset.sum_const, Finset.card_univ, hcardS,
      show f.natDegree • 1 = f.natDegree by simp, (minpoly.monic hx_int).natDegree_map]
  rcases hdvd with ⟨u, hu⟩
  have hu_deg : u.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul hmon1.ne_zero (fun h => hmon2.ne_zero (by rw [hu, h, mul_zero])),
      hdeg1] at this
    omega
  have hu_eq : u = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg] at hu ⊢
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hmon2.leadingCoeff, Polynomial.leadingCoeff_mul, hmon1.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlc
    rw [← hlc, map_one]
  rw [hu, hu_eq, mul_one]

/-- **Fundamental Integer-Polynomial Height Bound**:
for every `P ∈ ℤ[c_1, ..., c_N]`, setting `A = max 1 (∑_{s ∈ supp P} |P_s|)` and
`B = ∑_{i=1}^N deg_{c_i}(P)`, any tuple `c : Fin N → ℚ̄` with `absMultHeight (c i) ≤ H` (`1 ≤ H`)
satisfies `absMultHeight (P(c)) ≤ A * H ^ B`. -/
theorem absMultHeight_eval_mvPoly_int_le {N : ℕ} (P : MvPolynomial (Fin N) ℤ) :
    let A : ℝ := max 1 (∑ s ∈ MvPolynomial.support P, |((MvPolynomial.coeff s P : ℤ) : ℝ)|)
    let B : ℕ := ∑ i : Fin N, MvPolynomial.degreeOf i P
    ∀ {H : ℝ}, 1 ≤ H → ∀ (c : Fin N → Qbar),
      (∀ i : Fin N, absMultHeight (c i) ≤ H) →
      absMultHeight (MvPolynomial.eval₂ (algebraMap ℤ Qbar) c P) ≤ A * H ^ (B : ℝ) := by
  classical
  intro A B H hH c hc
  -- Build the finite number field `K = ℚ(c_1, ..., c_N) ≤ ℚ̄`!
  let K : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ (Set.range c)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun z _ => qbar_isIntegral z
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let D : ℕ := Module.finrank ℚ K
  have hD_pos : 0 < D := Module.finrank_pos
  let cK : Fin N → K := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ (Set.range c) ⟨i, rfl⟩⟩
  let βK : K := MvPolynomial.eval₂ (algebraMap ℤ K) cK P
  have hβ_val : (βK : Qbar) = MvPolynomial.eval₂ (algebraMap ℤ Qbar) c P := by
    change (IntermediateField.val K).toRingHom (MvPolynomial.eval₂ (algebraMap ℤ K) cK P) = _
    rw [MvPolynomial.hom_eval₂]
    have hc : K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ Qbar := RingHom.ext fun _ => by simp
    rw [hc]; rfl
  -- Primitive integer minimal polynomials `Pi i` of `c i` and `Pβ` of `β = βK.1`!
  choose Pi hPi using fun i : Fin N => (exists_unique_primitiveMinPoly (c i)).exists
  obtain ⟨Pβ, hPβ, _⟩ := exists_unique_primitiveMinPoly (βK : Qbar)
  have hmin_eq : ∀ {y : K} {Q : ℤ[X]}, IsPrimitiveMinPoly (y : Qbar) Q →
      Q.map (algebraMap ℤ ℚ) = Polynomial.C (Q.leadingCoeff : ℚ) * minpoly ℚ y ∧
      (minpoly ℚ y).natDegree = Q.natDegree := fun {y} {Q} hQ => by
    have hprim := isPrimitive_of_isPrimitiveMinPoly hQ
    have hqirr : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hQ.2.2
    have hmin_y : minpoly ℚ y = minpoly ℚ (y : Qbar) :=
      (minpoly.algHom_eq (IntermediateField.val K) (IntermediateField.val K).injective y).symm
    have hdvd : minpoly ℚ y ∣ Q.map (algebraMap ℤ ℚ) := by
      rw [hmin_y]; refine minpoly.dvd ℚ (y : Qbar) ?_
      change Polynomial.eval₂ (algebraMap ℚ Qbar) (y : Qbar) (Q.map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.eval₂_map, show (algebraMap ℚ Qbar).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ Qbar from RingHom.ext fun _ => by simp]
      exact hQ.1
    rcases hdvd with ⟨u, hu⟩
    have hu_unit : IsUnit u := (hqirr.isUnit_or_isUnit hu).resolve_left
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral y)).not_isUnit
    have hu0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    have huc : u = Polynomial.C (Q.leadingCoeff : ℚ) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0] at hu ⊢
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _),
        Polynomial.leadingCoeff_mul, (minpoly.monic (Algebra.IsIntegral.isIntegral y)).leadingCoeff,
        one_mul, Polynomial.leadingCoeff_C] at hlc
      rw [← hlc]; rfl
    rw [huc, mul_comm] at hu
    have hdeg := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.natDegree_C_mul (by exact_mod_cast hQ.2.1.ne')] at hdeg
    exact ⟨hu, hdeg.symm⟩
  let ei : Fin N → ℕ := fun i => (Pi i).natDegree
  let di : Fin N → ℕ := fun i => MvPolynomial.degreeOf i P
  let ki : Fin N → ℕ := fun i => D / ei i
  have hki_mul : ∀ i : Fin N, ei i * ki i = D := fun i => by
    have ⟨_, hd⟩ := hmin_eq (y := cK i) (Q := Pi i) (hPi i)
    have ⟨hm, _⟩ := embeddings_prod_eq_minpoly_pow K Qbar (cK i)
    simpa only [ei, ki, D, hd] using hm
  let kβ : ℕ := D / Pβ.natDegree
  have hkβ_mul : Pβ.natDegree * kβ = D := by
    have ⟨_, hd⟩ := hmin_eq (y := βK) (Q := Pβ) hPβ
    have ⟨hm, _⟩ := embeddings_prod_eq_minpoly_pow K Qbar βK
    simpa only [kβ, D, hd] using hm
  -- Scaling integer `L := ∏ i, lc(Pi i)^(di i * ki i) > 0` and rational polynomial `F = L • fβ^kβ`!
  let L : ℤ := ∏ i : Fin N, ((Pi i).leadingCoeff) ^ (di i * ki i)
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => pow_pos (hPi i).2.1 _
  let F : ℚ[X] := Polynomial.C (L : ℚ) * (minpoly ℚ βK) ^ kβ
  -- Show every coefficient of `F` is in `ℤ` via `rat_isInt_of_forall_padic` + Gauss's lemma!
  have hF_int : ∀ m : ℕ, ∃ z : ℤ, (z : ℚ) = F.coeff m := fun m => by
    refine rat_isInt_of_forall_padic (F.coeff m) fun p hp V hpV => ?_
    have hgv_le : gaussVal V (F.map (algebraMap ℚ Qbar)) ≤ 1 := by
      have ⟨_, hsplitβ⟩ := embeddings_prod_eq_minpoly_pow K Qbar βK
      have hFQ : F.map (algebraMap ℚ Qbar) =
          Polynomial.C (L : Qbar) *
            ∏ τ : (K →ₐ[ℚ] Qbar), (Polynomial.X - Polynomial.C (τ βK)) := by
        simp only [F, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
        rw [show kβ = Module.finrank ℚ K / (minpoly ℚ βK).natDegree by simp [kβ, D, (hmin_eq hPβ).2], ← hsplitβ, show algebraMap ℚ Qbar (L : ℚ) = (L : Qbar) by simp]
      have hunit_i : ∀ i : Fin N,
          V.valuation (((Pi i).leadingCoeff : Qbar)) ^ (ki i) *
            ∏ τ : (K →ₐ[ℚ] Qbar), max 1 (V.valuation (τ (cK i))) = 1 := fun i => by
        have ⟨hmi, hdi⟩ := hmin_eq (y := cK i) (Q := Pi i) (hPi i)
        have ⟨_, hspliti⟩ := embeddings_prod_eq_minpoly_pow K Qbar (cK i)
        have h1 : gaussVal V ((Pi i).map (algebraMap ℤ Qbar)) = 1 :=
          gaussVal_primitive_eq_one hp hpV (isPrimitive_of_isPrimitiveMinPoly (hPi i))
        have hmapi : (Pi i).map (algebraMap ℤ Qbar) =
            Polynomial.C ((Pi i).leadingCoeff : Qbar) *
              (minpoly ℚ (cK i)).map (algebraMap ℚ Qbar) := by
          have := congrArg (Polynomial.map (algebraMap ℚ Qbar)) hmi
          rw [Polynomial.map_map, show (algebraMap ℚ Qbar).comp (algebraMap ℤ ℚ) =
            algebraMap ℤ Qbar from RingHom.ext fun _ => by simp,
            Polynomial.map_mul, Polynomial.map_C] at this
          simpa using this
        rw [hmapi, gaussVal_C_mul] at h1
        have hpow := congrArg (· ^ (ki i)) h1
        rw [one_pow, mul_pow] at hpow
        have hgpow : gaussVal V ((minpoly ℚ (cK i)).map (algebraMap ℚ Qbar)) ^ (ki i) =
            ∏ τ : (K →ₐ[ℚ] Qbar), max 1 (V.valuation (τ (cK i))) := by
          have hgp : ∀ (h : Qbar[X]) (r : ℕ), gaussVal V (h ^ r) = (gaussVal V h) ^ r := by
            intro h r; induction r with
            | zero =>
              simp only [pow_zero]; apply le_antisymm
              · rw [gaussVal_le_iff]; intro k; rw [Polynomial.coeff_one]; split_ifs <;> simp
              · simpa using coeff_val_le_gaussVal V 1 0
            | succ r ih => rw [pow_succ, gaussVal_mul, ih, pow_succ]
          rw [← hgp, show ki i = D / (minpoly ℚ (cK i)).natDegree by simp [ki, ei, hdi],
            ← hspliti, gaussVal_prod_X_sub_C]
        rwa [hgpow] at hpow
      have hτ_le : ∀ τ : (K →ₐ[ℚ] Qbar),
          max 1 (V.valuation (τ βK)) ≤
            ∏ i : Fin N, (max 1 (V.valuation (τ (cK i)))) ^ (di i) := fun τ => by
        have hτβ : τ βK = MvPolynomial.eval₂ (algebraMap ℤ Qbar) (fun i => τ (cK i)) P := by
          change τ.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ K) cK P) = _
          rw [MvPolynomial.hom_eval₂]; congr 1; exact RingHom.ext fun _ => by simp
        rw [hτβ]; exact val_mvPoly_int_le V P (fun i => τ (cK i))
      rw [hFQ, gaussVal_C_mul, gaussVal_prod_X_sub_C]
      have hvL : V.valuation (L : Qbar) =
          ∏ i : Fin N, (V.valuation ((Pi i).leadingCoeff : Qbar) ^ (ki i)) ^ (di i) := by
        simp only [L, Int.cast_prod, Int.cast_pow, map_prod, map_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
      calc V.valuation (L : Qbar) * ∏ τ : (K →ₐ[ℚ] Qbar), max 1 (V.valuation (τ βK))
          ≤ V.valuation (L : Qbar) *
              ∏ τ : (K →ₐ[ℚ] Qbar), ∏ i : Fin N, (max 1 (V.valuation (τ (cK i)))) ^ (di i) :=
            mul_le_mul' le_rfl (Finset.prod_le_prod' fun τ _ => hτ_le τ)
        _ = ∏ i : Fin N,
              (V.valuation ((Pi i).leadingCoeff : Qbar) ^ (ki i) *
                ∏ τ : (K →ₐ[ℚ] Qbar), max 1 (V.valuation (τ (cK i)))) ^ (di i) := by
            rw [hvL, Finset.prod_comm (s := (Finset.univ : Finset (K →ₐ[ℚ] Qbar))),
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, Finset.prod_pow]
        _ = 1 := by simp only [hunit_i, one_pow, Finset.prod_const_one]
    have := (coeff_val_le_gaussVal V (F.map (algebraMap ℚ Qbar)) m).trans hgv_le
    simpa [Polynomial.coeff_map] using this
  choose fz hfz using hF_int
  let Q : ℤ[X] := ∑ m ∈ Finset.range (F.natDegree + 1), Polynomial.monomial m (fz m)
  have hQ_map : Q.map (algebraMap ℤ ℚ) = F := by
    ext m
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hm : m < F.natDegree + 1
    · rw [if_pos hm]; exact hfz m
    · rw [if_neg hm, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  -- `Q = C q₀ * Pβ ^ kβ` in `ℤ[X]` (by primitivity of `Pβ ^ kβ`), so `(mahler Pβ)^kβ ≤ mahler Q`!
  have hPβ_pow_prim : (Pβ ^ kβ).IsPrimitive :=
    by
    have hp0 := isPrimitive_of_isPrimitiveMinPoly hPβ
    induction kβ with
    | zero => rw [pow_zero]; exact Polynomial.isPrimitive_one
    | succ r ih => rw [pow_succ]; exact ih.mul hp0
  have hQ_nz : Q ≠ 0 := fun h0 => by
    have : F = 0 := by rw [← hQ_map, h0, Polynomial.map_zero]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hL_pos.ne'))
      (pow_ne_zero kβ (minpoly.ne_zero (Algebra.IsIntegral.isIntegral βK))) this
  have hrel_Z : Polynomial.C ((Pβ.leadingCoeff) ^ kβ) * Q = Polynomial.C L * (Pβ ^ kβ) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    have ⟨hmβ, _⟩ := hmin_eq hPβ
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hQ_map, F, hmβ, mul_pow]
    simp only [eq_intCast, Int.cast_pow, Polynomial.C_pow]
    ring
  have hcont_rel := congrArg Polynomial.content hrel_Z
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul,
    Polynomial.isPrimitive_iff_content_eq_one.mp hPβ_pow_prim, mul_one,
    int_normalize_eq_abs, int_normalize_eq_abs, abs_of_pos (pow_pos hPβ.2.1 kβ), abs_of_pos hL_pos] at hcont_rel
  have hdvd_L : (Pβ.leadingCoeff) ^ kβ ∣ L := ⟨Q.content, hcont_rel.symm⟩
  rcases hdvd_L with ⟨m₀, hm₀⟩
  have hm₀_nz : m₀ ≠ 0 := fun h0 => hL_pos.ne' (by simp [hm₀, h0])
  have hQ_eq : Q = Polynomial.C m₀ * (Pβ ^ kβ) :=
    mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero kβ hPβ.2.1.ne'))
      (by rw [hrel_Z, hm₀, Polynomial.C_mul, mul_assoc])
  have hHβ_le_Q : (absMultHeight (βK : Qbar)) ^ D ≤ mahler Q := by
    rw [← hkβ_mul, pow_mul, absMultHeight_pow_natDegree hPβ, hQ_eq,
      mahler_C_mul hm₀_nz (pow_ne_zero kβ hPβ.2.2.ne_zero), mahler_pow hPβ.2.2.ne_zero]
    have hm1 : (1 : ℝ) ≤ |(m₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hm₀_nz
    exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (one_le_mahler hPβ.2.2.ne_zero)) _) hm1
  -- Compute `mahler Q = L * ∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ βK‖` and bound by `(A * H ^ B) ^ D`!
  have hmahler_split : ∀ (x : K) (Px : ℤ[X]) (hPx : IsPrimitiveMinPoly (x : Qbar) Px),
      ((Px.leadingCoeff : ℝ) ^ (D / Px.natDegree)) *
        (∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ x‖) = (absMultHeight (x : Qbar)) ^ D := by
    intro x Px hPx
    have ⟨hmx, hdx⟩ := hmin_eq hPx
    have ⟨hkm, hspl⟩ := embeddings_prod_eq_minpoly_pow K ℂ x
    have hmapC : (Px.map (algebraMap ℤ ℂ)) =
        Polynomial.C (Px.leadingCoeff : ℂ) * (minpoly ℚ x).map (algebraMap ℚ ℂ) := by
      have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hmx
      rw [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ ℂ from RingHom.ext fun _ => by simp, Polynomial.map_mul,
        Polynomial.map_C] at this
      simpa using this
    have hlcC : (Px.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast hPx.2.1.ne'
    have hminC : (minpoly ℚ x).map (algebraMap ℚ ℂ) ≠ 0 :=
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _).ne_zero
    have hroots_eq : (Px.map (algebraMap ℤ ℂ)).roots =
        ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots := by
      rw [hmapC, Polynomial.roots_C_mul _ hlcC]
    have hroots_pow : (∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ x‖) =
        (((Px.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod) ^
          (D / Px.natDegree) := by
      have hr1 : (∏ σ : (K →ₐ[ℚ] ℂ), (Polynomial.X - Polynomial.C (σ x))).roots =
          Finset.univ.val.map (fun σ : K →ₐ[ℚ] ℂ => σ x) := by
        have hpr : ∀ (s : Multiset (K →ₐ[ℚ] ℂ)),
            (s.map (fun σ : K →ₐ[ℚ] ℂ => Polynomial.X - Polynomial.C (σ x))).prod.roots =
              s.map (fun σ => σ x) := fun s => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have hnz : (Polynomial.X - Polynomial.C (a x)) *
                (s.map (fun σ : K →ₐ[ℚ] ℂ => Polynomial.X - Polynomial.C (σ x))).prod ≠ 0 :=
              mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
                (by
                  clear ih; induction s using Multiset.induction_on with
                  | empty => simp
                  | cons b t iht =>
                    rw [Multiset.map_cons, Multiset.prod_cons]
                    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) iht)
            rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hnz,
              Polynomial.roots_X_sub_C, ih, Multiset.map_cons, Multiset.singleton_add]
        rw [Finset.prod_eq_multiset_prod]; exact hpr Finset.univ.val
      have hr2 := congrArg Polynomial.roots hspl
      rw [hr1, Polynomial.roots_pow, ← hroots_eq, hdx] at hr2
      have hmp := congrArg (fun ms : Multiset ℂ => (ms.map (fun z : ℂ => max 1 ‖z‖)).prod) hr2
      simp only [Multiset.map_map, Multiset.map_nsmul, Multiset.prod_nsmul] at hmp
      rw [Finset.prod_eq_multiset_prod]; exact hmp
    rw [hroots_pow, ← mul_pow,
      show (Px.leadingCoeff : ℝ) = |(Px.leadingCoeff : ℝ)| from
        (abs_of_pos (Int.cast_pos.mpr hPx.2.1)).symm,
      ← mahler, ← absMultHeight_pow_natDegree hPx, ← pow_mul]
    rw [hdx] at hkm; rw [hkm]
  have hQ_mahler : mahler Q = (L : ℝ) * ∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ βK‖ := by
    have ⟨_, hspl⟩ := embeddings_prod_eq_minpoly_pow K ℂ βK
    have ⟨_, hdβ⟩ := hmin_eq hPβ
    have hQC : Q.map (algebraMap ℤ ℂ) =
        Polynomial.C (L : ℂ) * ∏ σ : (K →ₐ[ℚ] ℂ), (Polynomial.X - Polynomial.C (σ βK)) := by
      have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hQ_map
      rw [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ ℂ from RingHom.ext fun _ => by simp] at this
      simp only [F, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow] at this
      rw [this, show kβ = D / (minpoly ℚ βK).natDegree by simp [kβ, D, hdβ], ← hspl]
      simp
    have hlcQ : Q.leadingCoeff = L := by
      have := congrArg Polynomial.leadingCoeff hQ_map
      rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _)] at this
      simp only [F, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        ((minpoly.monic (Algebra.IsIntegral.isIntegral βK)).pow kβ).leadingCoeff, mul_one] at this
      exact Int.cast_injective (by exact_mod_cast this)
    have hrQ : (Q.map (algebraMap ℤ ℂ)).roots =
        Finset.univ.val.map (fun σ : K →ₐ[ℚ] ℂ => σ βK) := by
      rw [hQC, Polynomial.roots_C_mul _ (by exact_mod_cast hL_pos.ne')]
      have hpr : ∀ (s : Multiset (K →ₐ[ℚ] ℂ)),
          (s.map (fun σ : K →ₐ[ℚ] ℂ => Polynomial.X - Polynomial.C (σ βK))).prod.roots =
            s.map (fun σ => σ βK) := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have hnz : (Polynomial.X - Polynomial.C (a βK)) *
              (s.map (fun σ : K →ₐ[ℚ] ℂ => Polynomial.X - Polynomial.C (σ βK))).prod ≠ 0 :=
            mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
              (by
                clear ih; induction s using Multiset.induction_on with
                | empty => simp
                | cons b t iht =>
                  rw [Multiset.map_cons, Multiset.prod_cons]
                  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) iht)
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hnz,
            Polynomial.roots_X_sub_C, ih, Multiset.map_cons, Multiset.singleton_add]
      rw [Finset.prod_eq_multiset_prod]; exact hpr Finset.univ.val
    rw [mahler, hlcQ, abs_of_pos (Int.cast_pos.mpr hL_pos), hrQ, Multiset.map_map]
    rfl
  have hcardC : Fintype.card (K →ₐ[ℚ] ℂ) = D := AlgHom.card ℚ K ℂ
  have hQ_bound : mahler Q ≤ (A * H ^ B) ^ D := by
    rw [hQ_mahler]
    have hσ_le : ∀ σ : (K →ₐ[ℚ] ℂ),
        max 1 ‖σ βK‖ ≤ A * ∏ i : Fin N, (max 1 ‖σ (cK i)‖) ^ (di i) := fun σ => by
      have hσβ : σ βK = MvPolynomial.eval₂ (algebraMap ℤ ℂ) (fun i => σ (cK i)) P := by
        change σ.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ K) cK P) = _
        rw [MvPolynomial.hom_eval₂]; congr 1; exact RingHom.ext fun _ => by simp
      rw [hσβ]; exact norm_mvPoly_int_le P (fun i => σ (cK i))
    have hL_real : (L : ℝ) =
        ∏ i : Fin N, (((Pi i).leadingCoeff : ℝ) ^ (ki i)) ^ (di i) := by
      simp only [L, Int.cast_prod, Int.cast_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
    calc (L : ℝ) * ∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ βK‖
        ≤ (L : ℝ) * ∏ σ : (K →ₐ[ℚ] ℂ), (A * ∏ i : Fin N, (max 1 ‖σ (cK i)‖) ^ (di i)) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => by positivity) fun σ _ => hσ_le σ)
            (by exact_mod_cast hL_pos.le)
      _ = A ^ D * ∏ i : Fin N,
            (((Pi i).leadingCoeff : ℝ) ^ (ki i) *
              ∏ σ : (K →ₐ[ℚ] ℂ), max 1 ‖σ (cK i)‖) ^ (di i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardC,
            ← mul_assoc, mul_comm (L : ℝ) (A ^ D), mul_assoc, hL_real,
            Finset.prod_comm (s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ))),
            ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, Finset.prod_pow]
      _ = A ^ D * ∏ i : Fin N, ((absMultHeight (c i)) ^ D) ^ (di i) := by
          congr 1; refine Finset.prod_congr rfl fun i _ => by
            rw [hmahler_split (cK i) (Pi i) (hPi i)]
      _ ≤ A ^ D * ∏ i : Fin N, (H ^ D) ^ (di i) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun i _ => by
              have := one_le_absMultHeight (c i); positivity)
              fun i _ => pow_le_pow_left₀ (by have := one_le_absMultHeight (c i); positivity)
                (pow_le_pow_left₀ (zero_le_one.trans (one_le_absMultHeight (c i))) (hc i) D) (di i))
            (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) D)
      _ = (A * H ^ B) ^ D := by
          rw [mul_pow]; congr 1
          calc ∏ i : Fin N, (H ^ D) ^ (di i)
              = ∏ i : Fin N, H ^ (di i * D) :=
                Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
            _ = H ^ (∑ i : Fin N, di i * D) := Finset.prod_pow_eq_pow_sum Finset.univ (fun i => di i * D) H
            _ = H ^ (B * D) := by rw [← Finset.sum_mul]
            _ = (H ^ B) ^ D := pow_mul H B D
  have hpow_le : (absMultHeight (βK : Qbar)) ^ D ≤ (A * H ^ B) ^ D :=
    hHβ_le_Q.trans hQ_bound
  rw [← hβ_val, Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hD_pos.ne'
    (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (pow_nonneg (zero_le_one.trans hH) B))
    hpow_le

/-! ### Part 2. Jacobian criterion for `singularLocus` on equidimensional radical decompositions -/

open scoped Pointwise

lemma ringEquiv_maximalIdeal {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) (x : R₁) :
    e x ∈ IsLocalRing.maximalIdeal R₂ ↔ x ∈ IsLocalRing.maximalIdeal R₁ := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨fun ⟨u, hu⟩ => ⟨Units.map e.symm.toRingHom.toMonoidHom u,
    by simpa using congrArg e.symm hu⟩,
    fun ⟨u, hu⟩ => ⟨Units.map e.toRingHom.toMonoidHom u, by simpa using congrArg e hu⟩⟩

lemma finrank_eq_of_semilinear {K₁ K₂ V₁ V₂ : Type*} [Field K₁] [Field K₂]
    [AddCommGroup V₁] [Module K₁ V₁] [AddCommGroup V₂] [Module K₂ V₂]
    (σ : K₁ ≃+* K₂) (f : V₁ ≃+ V₂) (hsm : ∀ (c : K₁) (v : V₁), f (c • v) = σ c • f v) :
    Module.finrank K₁ V₁ = Module.finrank K₂ V₂ := by
  by_cases hfd : FiniteDimensional K₁ V₁
  · let b := Module.finBasis K₁ V₁
    have hli : LinearIndependent K₂ (fun i => f (b i)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 : f (∑ i, σ.symm (g i) • b i) = 0 := by
        rw [map_sum]; simp only [hsm, σ.apply_symm_apply]; exact hg
      have := Fintype.linearIndependent_iff.mp b.linearIndependent _
        (f.injective (h0.trans (map_zero f).symm))
      intro i; exact σ.symm.injective ((this i).trans (map_zero σ.symm).symm)
    have hsp : Submodule.span K₂ (Set.range fun i => f (b i)) = ⊤ := eq_top_iff.mpr fun w _ => by
      have hw := b.mem_span (f.symm w)
      have hrep : w = ∑ i, σ (b.repr (f.symm w) i) • f (b i) := by
        conv_lhs => rw [← f.apply_symm_apply w, ← b.sum_repr (f.symm w), map_sum]
        exact Finset.sum_congr rfl fun i _ => hsm _ _
      rw [hrep]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let b₂ : Module.Basis (Fin (Module.finrank K₁ V₁)) K₂ V₂ := Module.Basis.mk hli hsp.ge
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]
  · have hfd₂ : ¬ FiniteDimensional K₂ V₂ := fun h2 => hfd (by
      classical
      have : Module.Finite K₂ V₂ := h2; let b := Module.finBasis K₂ V₂
      refine Module.Finite.of_fg_top ⟨Finset.univ.image (fun i => f.symm (b i)),
        eq_top_iff.mpr fun v _ => ?_⟩
      have hrep : v = ∑ i, σ.symm (b.repr (f v) i) • f.symm (b i) := f.injective (by
        rw [map_sum]; simp only [hsm, σ.apply_symm_apply, f.apply_symm_apply]
        exact (b.sum_repr (f v)).symm)
      rw [hrep]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    rw [Module.finrank_of_not_finite hfd, Module.finrank_of_not_finite hfd₂]

noncomputable def cotangentAddMap {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (φ : A ≃+* B) :
    IsLocalRing.CotangentSpace A →+ IsLocalRing.CotangentSpace B :=
  let mA := IsLocalRing.maximalIdeal A
  let mB := IsLocalRing.maximalIdeal B
  let g : mA →+ mB :=
    { toFun := fun x => ⟨φ x.1, (ringEquiv_maximalIdeal φ x.1).mpr x.2⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1) }
  QuotientAddGroup.lift (mA • (⊤ : Submodule A mA)).toAddSubgroup
    ((mB • (⊤ : Submodule B mB)).mkQ.toAddMonoidHom.comp g) fun x hx =>
      (Submodule.Quotient.mk_eq_zero (mB • (⊤ : Submodule B mB))).mpr
        (Submodule.smul_induction_on hx
          (fun a ha b _ => by
            have hmul : g (a • b) = φ a • g b := Subtype.ext (map_mul φ a b.1)
            rw [hmul]
            exact Submodule.smul_mem_smul ((ringEquiv_maximalIdeal φ a).mpr ha) Submodule.mem_top)
          (fun _ _ hu hv => by
            have := (mB • (⊤ : Submodule B mB)).add_mem hu hv
            rwa [← map_add g] at this))

lemma cotangent_finrank_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    Module.finrank (IsLocalRing.ResidueField R₁) (IsLocalRing.CotangentSpace R₁) =
      Module.finrank (IsLocalRing.ResidueField R₂) (IsLocalRing.CotangentSpace R₂) := by
  let m₁ := IsLocalRing.maximalIdeal R₁
  let m₂ := IsLocalRing.maximalIdeal R₂
  have hm_map : m₁.map e.toRingHom = m₂ := by
    ext y; constructor
    · intro hy; refine Submodule.span_induction (fun _ ⟨x, hx, hxy⟩ =>
        hxy ▸ (ringEquiv_maximalIdeal e x).mpr hx) m₂.zero_mem
        (fun _ _ _ _ h1 h2 => m₂.add_mem h1 h2) (fun r _ _ h => m₂.mul_mem_left r h) hy
    · intro hy
      rw [← e.apply_symm_apply y]
      exact Ideal.mem_map_of_mem e.toRingHom
        ((ringEquiv_maximalIdeal e (e.symm y)).mp (by rwa [e.apply_symm_apply]))
  let σ : IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
    Ideal.quotientEquiv m₁ m₂ e hm_map.symm
  let fwd := cotangentAddMap e
  let bwd := cotangentAddMap e.symm
  let f : IsLocalRing.CotangentSpace R₁ ≃+ IsLocalRing.CotangentSpace R₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun q => by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        exact congrArg (Submodule.Quotient.mk (p := m₁ • (⊤ : Submodule R₁ m₁))) (Subtype.ext (e.symm_apply_apply x.1))
      right_inv := fun q => by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
        exact congrArg (Submodule.Quotient.mk (p := m₂ • (⊤ : Submodule R₂ m₂))) (Subtype.ext (e.apply_symm_apply y.1))
      map_add' := map_add fwd }
  refine finrank_eq_of_semilinear σ f fun c q => ?_
  rcases Ideal.Quotient.mk_surjective c with ⟨r, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  exact congrArg (Submodule.Quotient.mk (p := m₂ • (⊤ : Submodule R₂ m₂))) (Subtype.ext (map_mul e r x.1))

lemma isRegularLocalRing_iff_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    OMA.S_mo_178860.IsRegularLocalRing R₁ ↔ OMA.S_mo_178860.IsRegularLocalRing R₂ := by
  refine ⟨fun ⟨hn, hd⟩ => ?_, fun ⟨hn, hd⟩ => ?_⟩
  · have := hn
    exact ⟨isNoetherianRing_of_ringEquiv R₁ e,
      by rw [← cotangent_finrank_eq_of_ringEquiv e, hd, RingEquiv.ringKrullDim e.symm]⟩
  · have := hn
    exact ⟨isNoetherianRing_of_ringEquiv R₂ e.symm,
      by rw [cotangent_finrank_eq_of_ringEquiv e, hd, RingEquiv.ringKrullDim e]⟩

/-- Prime avoidance for `𝔪 \ (𝔪² ∪ ⋃_{P ∈ s} P)` where `s` is an antichain of primes strictly
smaller than `𝔪` and `𝔪 ≠ 𝔪²`. -/
lemma exists_mem_max_not_sq_not_primes {R : Type*} [CommRing R] [IsLocalRing R]
    (hneq : IsLocalRing.maximalIdeal R ≠ (IsLocalRing.maximalIdeal R) ^ 2)
    (s : Finset (Ideal R)) (hprime : ∀ P ∈ s, P.IsPrime)
    (hnle : ∀ P ∈ s, ¬ (IsLocalRing.maximalIdeal R ≤ P))
    (hanti : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → ¬ (Q ≤ P)) :
    ∃ x ∈ IsLocalRing.maximalIdeal R,
      x ∉ (IsLocalRing.maximalIdeal R) ^ 2 ∧ ∀ P ∈ s, x ∉ P := by
  classical
  let m := IsLocalRing.maximalIdeal R
  induction s using Finset.induction_on with
  | empty =>
    have hnot : ¬ (m ≤ m ^ 2) := fun h => hneq (le_antisymm h (Ideal.pow_le_self (by omega)))
    rcases Set.not_subset.mp hnot with ⟨x, hxm, hx2⟩
    exact ⟨x, hxm, hx2, by simp⟩
  | insert P₀ s hP₀s ih =>
    obtain ⟨x₁, hx₁m, hx₁2, hx₁s⟩ := ih
      (fun P hP => hprime P (Finset.mem_insert_of_mem hP))
      (fun P hP => hnle P (Finset.mem_insert_of_mem hP))
      (fun P hP Q hQ => hanti P (Finset.mem_insert_of_mem hP) Q (Finset.mem_insert_of_mem hQ))
    by_cases hx₁P₀ : x₁ ∉ P₀
    · exact ⟨x₁, hx₁m, hx₁2, fun P hP =>
        (Finset.mem_insert.mp hP).elim (fun h => h ▸ hx₁P₀) (hx₁s P)⟩
    push Not at hx₁P₀
    have hP₀p : P₀.IsPrime := hprime P₀ (Finset.mem_insert_self P₀ s)
    rcases Set.not_subset.mp (hnle P₀ (Finset.mem_insert_self P₀ s)) with ⟨m₀, hm₀, hm₀P₀⟩
    have hq_ex : ∀ Q : s, ∃ q ∈ Q.1, q ∉ P₀ := fun ⟨Q, hQ⟩ =>
      Set.not_subset.mp (hanti P₀ (Finset.mem_insert_self P₀ s) Q (Finset.mem_insert_of_mem hQ)
        fun h => hP₀s (h ▸ hQ))
    choose q hqQ hqP₀ using hq_ex
    let z : R := m₀ * ∏ Q : s, q Q
    have hzm : z ∈ m := m.mul_mem_right _ hm₀
    have hzP₀ : z ∉ P₀ := fun hz =>
      (hP₀p.mem_or_mem hz).elim hm₀P₀ fun hpr => by
        have hfin : ∀ t : Finset s, (∏ Q ∈ t, q Q) ∈ P₀ → ∃ Q ∈ t, q Q ∈ P₀ := fun t => by
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty]
            exact fun h1 => absurd (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one) hP₀p.ne_top
          | insert a t hat iht =>
            rw [Finset.prod_insert hat]
            exact fun h => (hP₀p.mem_or_mem h).elim
              (fun ha => ⟨a, Finset.mem_insert_self a t, ha⟩)
              (fun ht => let ⟨Q, hQt, hQP⟩ := iht ht; ⟨Q, Finset.mem_insert_of_mem hQt, hQP⟩)
        rcases hfin Finset.univ hpr with ⟨Q, _, hQP₀⟩
        exact hqP₀ Q hQP₀
    have hz2_m2 : z ^ 2 ∈ m ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hzm hzm
    have hz2_P₀ : z ^ 2 ∉ P₀ := fun h => hzP₀ (hP₀p.mem_of_pow_mem 2 h)
    refine ⟨x₁ + z ^ 2, m.add_mem hx₁m (Ideal.pow_le_self (show 2 ≠ 0 by omega) hz2_m2),
      fun h => hx₁2 (by simpa using (m ^ 2).sub_mem h hz2_m2), fun P hP => ?_⟩
    rcases Finset.mem_insert.mp hP with rfl | hPs
    · exact fun h => hz2_P₀ (by simpa using P.sub_mem h hx₁P₀)
    · have hzP : z ^ 2 ∈ P := by
        rw [sq]; refine P.mul_mem_left z (P.mul_mem_left m₀ ?_)
        rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ ⟨P, hPs⟩)]
        exact P.mul_mem_right _ (hqQ ⟨P, hPs⟩)
      exact fun h => hx₁s P hPs (by simpa using P.sub_mem h hzP)

lemma spanRank_span_finset_le {R : Type*} [CommRing R] (S : Finset R) :
    Cardinal.toENat (Submodule.spanRank (Ideal.span (S : Set R))) ≤ (S.card : ℕ∞) := by
  have hfg : (Ideal.span (S : Set R)).FG := ⟨S, rfl⟩
  rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr hfg, map_natCast]
  exact Nat.cast_le.mpr ((Submodule.spanFinrank_span_le_ncard_of_finite S.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]))

lemma local_dim_le_card_of_max_le_radical {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (S : Finset R)
    (hle : IsLocalRing.maximalIdeal R ≤ (Ideal.span (S : Set R)).radical)
    (hS : (S : Set R) ⊆ IsLocalRing.maximalIdeal R) :
    ringKrullDim R ≤ ((S.card : ℕ) : WithBot ℕ∞) := by
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hmp : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have hI_le : Ideal.span (S : Set R) ≤ m := Ideal.span_le.mpr hS
  have hI_ne : Ideal.span (S : Set R) ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hI_le
  have hht : Order.height (⟨m, hmp⟩ : PrimeSpectrum R) ≤ (S.card : ℕ∞) := by
    refine le_trans ?_ ((Ideal.height_le_spanRank_toENat _ hI_ne).trans (spanRank_span_finset_le S))
    have huniq : ∀ p ∈ (Ideal.span (S : Set R)).minimalPrimes, p = m := fun p hp =>
      le_antisymm (IsLocalRing.le_maximalIdeal hp.1.1.ne_top)
        (hle.trans ((Ideal.radical_mono hp.1.2).trans hp.1.1.radical.le))
    exact le_iInf₂ fun p hp => by
      have heq : (⟨p, hp.1.1⟩ : PrimeSpectrum R) = ⟨m, hmp⟩ := PrimeSpectrum.ext (huniq p hp)
      change Order.height (⟨m, hmp⟩ : PrimeSpectrum R) ≤ Order.height (⟨p, hp.1.1⟩ : PrimeSpectrum R)
      rw [heq]
  have : Nonempty (PrimeSpectrum R) := ⟨⟨m, hmp⟩⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun s => ?_)
  have hlast : s (Fin.last s.length) ≤ (⟨m, hmp⟩ : PrimeSpectrum R) :=
    IsLocalRing.le_maximalIdeal (s _).isPrime.ne_top
  exact (Order.length_le_height hlast).trans hht

lemma exists_sop_of_dim_le : ∀ (k : ℕ) {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R],
    ringKrullDim R ≤ ((k : ℕ) : WithBot ℕ∞) →
    ∃ S : Finset R, S.card ≤ k ∧ (S : Set R) ⊆ IsLocalRing.maximalIdeal R ∧
      IsLocalRing.maximalIdeal R ≤ (Ideal.span (S : Set R)).radical
  | 0, R, _, _, _, hdim => by
    refine ⟨∅, le_rfl, by simp, fun x hx => ?_⟩
    rw [Finset.coe_empty, Ideal.span_empty, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨_, hPp⟩
    have hPm : P = IsLocalRing.maximalIdeal R := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal hPp.ne_top)
      by_contra hnle
      have hlt : (⟨P, hPp⟩ : PrimeSpectrum R) <
          ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top)
          fun h => hnle (congrArg PrimeSpectrum.asIdeal h).ge
      let s : LTSeries (PrimeSpectrum R) :=
        { length := 1
          toFun := fun i => if i.1 = 0 then ⟨P, hPp⟩ else
            ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
          step := fun i => by
            have hi : i.1 = 0 := Fin.eq_zero i ▸ rfl
            have hi0 : i.castSucc.1 = 0 := hi
            have hi1 : i.succ.1 ≠ 0 := by change i.1 + 1 ≠ 0; omega
            dsimp only; rw [if_pos hi0, if_neg hi1]; exact hlt }
      have : Nonempty (PrimeSpectrum R) := ⟨⟨P, hPp⟩⟩
      rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hdim
      have h1 : (s.length : ℕ∞) ≤ 0 :=
        (le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : ℕ∞)) s).trans
          (WithBot.coe_le_coe.mp hdim)
      exact absurd h1 (by change ¬ ((1 : ℕ∞) ≤ 0); norm_num)
    rwa [hPm]
  | k + 1, R, _, _, _, hdim => by
    classical
    let m : Ideal R := IsLocalRing.maximalIdeal R
    have hmp : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    let bad : Finset (Ideal R) := hmin_fin.toFinset.filter (fun P => P ≠ m)
    by_cases hmem : (m : Set R) ⊆ ⋃ P ∈ (bad : Set (Ideal R)), (P : Set R)
    · obtain ⟨P, hPb, hmP⟩ := (Ideal.subset_union_prime (s := bad) (⊥ : Ideal R) (⊥ : Ideal R)
        (fun Q hQ _ _ => (hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ).1).1.1)).mp hmem
      exact absurd (le_antisymm (IsLocalRing.le_maximalIdeal
        (hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hPb).1).1.1.ne_top) hmP)
        (Finset.mem_filter.mp hPb).2
    · rcases Set.not_subset.mp hmem with ⟨y, hym, hynot⟩
      let Iy : Ideal R := Ideal.span ({y} : Set R)
      have hIy_le : Iy ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hym)
      have : Nontrivial (R ⧸ Iy) := Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hIy_le)
      let _ : IsLocalRing (R ⧸ Iy) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk Iy) Ideal.Quotient.mk_surjective
      have hdimQ : ringKrullDim (R ⧸ Iy) ≤ ((k : ℕ) : WithBot ℕ∞) := by
        have : Nonempty (PrimeSpectrum (R ⧸ Iy)) := ⟨⟨IsLocalRing.maximalIdeal _,
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩⟩
        have : Nonempty (PrimeSpectrum R) := ⟨⟨m, hmp⟩⟩
        rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hdim ⊢
        refine WithBot.coe_le_coe.mpr (iSup_le fun s : LTSeries (PrimeSpectrum (R ⧸ Iy)) => ?_)
        let P₀ : Ideal R := (s 0).asIdeal.comap (Ideal.Quotient.mk Iy)
        have : P₀.IsPrime := Ideal.IsPrime.comap _
        obtain ⟨Pmin, hPmin, hPmin_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P₀)
        have hyP₀ : y ∈ P₀ := by
          change Ideal.Quotient.mk Iy y ∈ (s 0).asIdeal
          have hy0 : Ideal.Quotient.mk Iy y = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton y))
          rw [hy0]
          exact (s 0).asIdeal.zero_mem
        rcases eq_or_ne Pmin m with rfl | hne
        · have hs0 : s.length = 0 := by
            by_contra hnz
            have hlt0 := s.strictMono (show (0 : Fin (s.length + 1)) < ⟨1, by omega⟩ from
              Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            have hP₀m : P₀ = m := le_antisymm (IsLocalRing.le_maximalIdeal ‹P₀.IsPrime›.ne_top) hPmin_le
            have hP₁m : (s ⟨1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk Iy) = m :=
              le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
                (hPmin_le.trans (Ideal.comap_mono hlt0.le))
            exact hlt0.ne (PrimeSpectrum.ext (by
              ext q; rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
              exact Ideal.ext_iff.mp (hP₀m.trans hP₁m.symm) a))
          simp [hs0]
        · have hy_not_Pmin : y ∉ Pmin := fun hyP => hynot (Set.mem_iUnion₂.mpr
            ⟨Pmin, Finset.mem_filter.mpr ⟨hmin_fin.mem_toFinset.mpr hPmin, hne⟩, hyP⟩)
          have hlt_min : (⟨Pmin, hPmin.1.1⟩ : PrimeSpectrum R) < ⟨P₀, inferInstance⟩ :=
            lt_of_le_of_ne hPmin_le fun h => hy_not_Pmin (by
              have he : Pmin = P₀ := congrArg PrimeSpectrum.asIdeal h; rwa [he])
          let sR : LTSeries (PrimeSpectrum R) :=
            { length := s.length + 1
              toFun := Fin.cases ⟨Pmin, hPmin.1.1⟩
                (fun i => ⟨(s i).asIdeal.comap (Ideal.Quotient.mk Iy), Ideal.IsPrime.comap _⟩)
              step := Fin.cases hlt_min fun i => by
                simp only [Fin.cases_succ, Fin.castSucc_succ]
                have hst := s.strictMono i.castSucc_lt_succ
                exact lt_of_le_of_ne (Ideal.comap_mono hst.le) fun heq => hst.ne (PrimeSpectrum.ext (by
                  ext q; rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
                  exact Ideal.ext_iff.mp heq a)) }
          have hle1 : (sR.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
            (le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : ℕ∞)) sR).trans
              (WithBot.coe_le_coe.mp hdim)
          have hnat : s.length + 1 ≤ k + 1 := Nat.cast_le.mp hle1
          exact Nat.cast_le.mpr (by omega)
      obtain ⟨T', hT'c, hT'm, hT'rad⟩ := exists_sop_of_dim_le k hdimQ
      choose lift hlift using fun q : T' => Ideal.Quotient.mk_surjective (I := Iy) q.1
      let S : Finset R := insert y (Finset.univ.image lift)
      refine ⟨S, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (by simpa using hT'c)) 1), fun r hr => ?_, fun r hr => ?_⟩
      · rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hym
        · rcases Finset.mem_image.mp hr' with ⟨q, _, rfl⟩
          by_contra hrm
          have hu := (IsLocalRing.notMem_maximalIdeal.mp hrm).map (Ideal.Quotient.mk Iy)
          rw [hlift q] at hu
          exact IsLocalRing.notMem_maximalIdeal.mpr hu (hT'm q.2)
      · have hq : Ideal.Quotient.mk Iy r ∈ IsLocalRing.maximalIdeal (R ⧸ Iy) :=
          mem_nonunits_iff.mpr fun hu => by
            rcases hu.exists_right_inv with ⟨v, hv⟩
            rcases Ideal.Quotient.mk_surjective v with ⟨b, rfl⟩
            have h1 : (1 : R) ∈ m := by
              simpa using m.sub_mem (m.mul_mem_right b hr) (hIy_le (Ideal.Quotient.eq.mp hv))
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
        rcases hT'rad hq with ⟨N, hN⟩
        have hmap : Ideal.span (T' : Set (R ⧸ Iy)) ≤ (Ideal.span (S : Set R)).map (Ideal.Quotient.mk Iy) := by
          rw [Ideal.span_le]; intro t ht
          have hsS : lift ⟨t, ht⟩ ∈ Ideal.span (S : Set R) := Ideal.subset_span
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift (Finset.mem_univ (⟨t, ht⟩ : T'))))
          have hteq : Ideal.Quotient.mk _ (lift ⟨t, ht⟩) = t := hlift ⟨t, ht⟩
          rw [← hteq]; exact Ideal.mem_map_of_mem _ hsS
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hmap hN)
          with ⟨s₀, hs₀, hs₀eq⟩
        have hiy : r ^ N - s₀ ∈ Ideal.span (S : Set R) :=
          (Ideal.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_insert_self y _)))
            (Ideal.Quotient.eq.mp hs₀eq.symm)
        exact ⟨N, by simpa using (Ideal.span (S : Set R)).add_mem hiy hs₀⟩

lemma local_dim_le_quotient_add_one {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 := by
  classical
  let Ix : Ideal R := Ideal.span ({x} : Set R)
  have hIx_le : Ix ≤ IsLocalRing.maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have : Nontrivial (R ⧸ Ix) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hIx_le)
  let _ : IsLocalRing (R ⧸ Ix) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Ix) Ideal.Quotient.mk_surjective
  cases hd : ringKrullDim (R ⧸ Ix) with
  | bot =>
    exfalso
    have : Nonempty (PrimeSpectrum (R ⧸ Ix)) := ⟨⟨IsLocalRing.maximalIdeal _,
      (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hd
    exact WithBot.coe_ne_bot hd
  | coe e =>
    cases e with
    | top => exact le_top
    | coe k =>
      obtain ⟨T', hT'c, hT'm, hT'rad⟩ := exists_sop_of_dim_le k hd.le
      choose lift hlift using fun q : T' => Ideal.Quotient.mk_surjective (I := Ix) q.1
      let S : Finset R := insert x (Finset.univ.image lift)
      have hSc : S.card ≤ k + 1 := (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (by simpa using hT'c)) 1)
      have hSm : (S : Set R) ⊆ IsLocalRing.maximalIdeal R := fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hx
        · rcases Finset.mem_image.mp hr' with ⟨q, _, rfl⟩
          by_contra hrm
          have hu := (IsLocalRing.notMem_maximalIdeal.mp hrm).map (Ideal.Quotient.mk Ix)
          rw [hlift q] at hu
          exact IsLocalRing.notMem_maximalIdeal.mpr hu (hT'm q.2)
      have hSrad : IsLocalRing.maximalIdeal R ≤ (Ideal.span (S : Set R)).radical := fun r hr => by
        have hq : Ideal.Quotient.mk Ix r ∈ IsLocalRing.maximalIdeal (R ⧸ Ix) :=
          mem_nonunits_iff.mpr fun hu => by
            rcases hu.exists_right_inv with ⟨v, hv⟩
            rcases Ideal.Quotient.mk_surjective v with ⟨b, rfl⟩
            have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
              simpa using (IsLocalRing.maximalIdeal R).sub_mem
                ((IsLocalRing.maximalIdeal R).mul_mem_right b hr) (hIx_le (Ideal.Quotient.eq.mp hv))
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        rcases hT'rad hq with ⟨N, hN⟩
        have hmap : Ideal.span (T' : Set (R ⧸ Ix)) ≤ (Ideal.span (S : Set R)).map (Ideal.Quotient.mk Ix) := by
          rw [Ideal.span_le]; intro t ht
          have hsS : lift ⟨t, ht⟩ ∈ Ideal.span (S : Set R) := Ideal.subset_span
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift (Finset.mem_univ (⟨t, ht⟩ : T'))))
          have hteq : Ideal.Quotient.mk _ (lift ⟨t, ht⟩) = t := hlift ⟨t, ht⟩
          rw [← hteq]; exact Ideal.mem_map_of_mem _ hsS
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hmap hN)
          with ⟨s₀, hs₀, hs₀eq⟩
        have hix : r ^ N - s₀ ∈ Ideal.span (S : Set R) :=
          (Ideal.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_insert_self x _)))
            (Ideal.Quotient.eq.mp hs₀eq.symm)
        exact ⟨N, by simpa using (Ideal.span (S : Set R)).add_mem hix hs₀⟩
      exact (local_dim_le_card_of_max_le_radical S hSrad hSm).trans
        (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hSc))

lemma dim_le_cotangent_finrank (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R ≤
      ((Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : ℕ) :
        WithBot ℕ∞) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  let b := Module.finBasis κ (IsLocalRing.CotangentSpace R)
  choose xm hxm using fun i => Submodule.Quotient.mk_surjective (m • (⊤ : Submodule R m)) (b i)
  let S : Finset R := Finset.univ.image fun i => (xm i).1
  have hspan : Ideal.span (S : Set R) = m := by
    let N : Submodule R R := Ideal.span (S : Set R)
    have hle : N ≤ m := Ideal.span_le.mpr fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact (xm i).2
    apply le_antisymm hle
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian m)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) fun r hr => ?_
    let q : IsLocalRing.CotangentSpace R := Submodule.Quotient.mk ⟨r, hr⟩
    choose c hc using fun i => Ideal.Quotient.mk_surjective (b.repr q i)
    let n₀ : R := ∑ i, c i * (xm i).1
    have hn₀N : n₀ ∈ N := Submodule.sum_mem N fun i _ =>
      Ideal.mul_mem_left N (c i) (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hq_eq : (Submodule.Quotient.mk ⟨n₀, hle hn₀N⟩ : IsLocalRing.CotangentSpace R) = q := by
      rw [← b.sum_repr q]
      have hns : (⟨n₀, hle hn₀N⟩ : m) = ∑ i, c i • xm i :=
        Subtype.ext (by simp [n₀])
      rw [hns]
      change (m • (⊤ : Submodule R m)).mkQ (∑ i, c i • xm i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsc : (m • (⊤ : Submodule R m)).mkQ (c i • xm i) =
          (Ideal.Quotient.mk m (c i)) •
            (Submodule.Quotient.mk (xm i) : IsLocalRing.CotangentSpace R) := rfl
      rw [hsc, hc i, hxm i]; rfl
    have hdiff : (⟨r - n₀, m.sub_mem hr (hle hn₀N)⟩ : m) ∈ m • (⊤ : Submodule R m) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hsub_m : (⟨r - n₀, m.sub_mem hr (hle hn₀N)⟩ : m) = ⟨r, hr⟩ - ⟨n₀, hle hn₀N⟩ := rfl
      rw [hsub_m]; change (m • (⊤ : Submodule R m)).mkQ _ = 0
      rw [map_sub]; exact sub_eq_zero.mpr hq_eq.symm
    have hdm : r - n₀ ∈ m • m := Submodule.smul_induction_on
      (p := fun w : m => w.1 ∈ m • m) hdiff
      (fun a ha u _ => Submodule.smul_mem_smul ha u.2)
      (fun _ _ h1 h2 => (m • m).add_mem h1 h2)
    rw [show r = n₀ + (r - n₀) by ring]; exact Submodule.add_mem_sup hn₀N hdm
  have hcard : S.card ≤ Module.finrank κ (IsLocalRing.CotangentSpace R) :=
    Finset.card_image_le.trans (by simp)
  exact (local_dim_le_card_of_max_le_radical S
    (fun r hr => ⟨1, by rw [pow_one, hspan]; exact hr⟩)
    (by rw [← Ideal.span_le, hspan])).trans
    (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hcard))

/-- **Auslander-Buchsbaum Elementary Regular-Domain Theorem**:
every regular local ring `(R, 𝔪, κ)` is an integral domain. -/
theorem isDomain_of_isRegularLocalRing :
    ∀ (r : ℕ) {R : Type*} [CommRing R] [IsLocalRing R],
      OMA.S_mo_178860.IsRegularLocalRing R →
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = r →
      IsDomain R
  | 0, R, _, _, ⟨hnoeth, _⟩, hr0 => by
    have := hnoeth
    let m := IsLocalRing.maximalIdeal R
    have hfd : FiniteDimensional (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
      inferInstance
    have hsub : Subsingleton (IsLocalRing.CotangentSpace R) :=
      Module.finrank_zero_iff.mp hr0
    have hle : m ≤ m • m := fun x hx => by
      have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : IsLocalRing.CotangentSpace R) = 0 :=
        @Subsingleton.elim (IsLocalRing.CotangentSpace R) hsub _ _
      have h0' : (⟨x, hx⟩ : m) ∈ m • (⊤ : Submodule R m) := (Submodule.Quotient.mk_eq_zero _).mp h0
      exact Submodule.smul_induction_on (p := fun w : m => w.1 ∈ m • m) h0'
        (fun a ha b _ => Submodule.smul_mem_smul ha b.2)
        (fun _ _ h1 h2 => (m • m).add_mem h1 h2)
    have hm0 : m = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m
      (IsNoetherian.noetherian m) hle
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm0).toField
    exact inferInstance
  | r + 1, R, _, _, ⟨hnoeth, hdim⟩, hr => by
    classical
    have := hnoeth
    rw [hr] at hdim
    let m := IsLocalRing.maximalIdeal R
    have hm_ne_sq : m ≠ m ^ 2 := fun heq => by
      have hsub : Subsingleton (IsLocalRing.CotangentSpace R) := ⟨fun a b => by
        rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
        refine (Submodule.Quotient.eq (m • (⊤ : Submodule R m))).mpr ?_
        have hxy : (x - y).1 ∈ m ^ 2 := heq ▸ (x - y).2
        rw [sq] at hxy
        have hsq_le : ∀ z ∈ m * m, ∀ hzm : z ∈ m, (⟨z, hzm⟩ : m) ∈ m • (⊤ : Submodule R m) :=
fun z hz => by
            have hpair : z ∈ m ∧ ∀ hzm : z ∈ m, (⟨z, hzm⟩ : m) ∈ m • (⊤ : Submodule R m) :=
              Submodule.mul_induction_on hz
                (fun u hu v hv => ⟨m.mul_mem_left u hv, fun _ =>
                  Submodule.smul_mem_smul hu (Submodule.mem_top : (⟨v, hv⟩ : m) ∈ ⊤)⟩)
                (fun u v ⟨hum, ihu⟩ ⟨hvm, ihv⟩ => ⟨m.add_mem hum hvm, fun _ =>
                  Submodule.add_mem _ (ihu hum) (ihv hvm)⟩)
            exact hpair.2
        exact hsq_le (x - y).1 hxy (x - y).2⟩
      have h0 : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hmin_prime : ∀ P ∈ hmin_fin.toFinset, P.IsPrime := fun P hP =>
      (hmin_fin.mem_toFinset.mp hP).1.1
    have hmin_nle : ∀ P ∈ hmin_fin.toFinset, ¬ (m ≤ P) := fun P hP hle => by
      have hPm := hmin_fin.mem_toFinset.mp hP
      have huniq : ∀ Q : Ideal R, Q.IsPrime → Q = m := fun Q hQp => by
        obtain ⟨P', hP'm, hP'Q⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
        by_cases he : P' = P
        · subst he; exact le_antisymm (IsLocalRing.le_maximalIdeal hQp.ne_top) (hle.trans hP'Q)
        · -- Wait: minimal primes can have multiple elements, only `P = m` implies `P` cannot exceed any minimal prime, so `P` IS isolated: check `P ≤ m` and `m ≤ P` => `P = m`, and EVERY prime `Q ≤ m = P` satisfies `Q = P` by minimality of `P`!
          have hQm : Q ≤ P := (IsLocalRing.le_maximalIdeal hQp.ne_top).trans hle
          exact (le_antisymm hQm (hPm.2 ⟨hQp, zero_le⟩ hQm)).trans
            (le_antisymm (IsLocalRing.le_maximalIdeal hPm.1.1.ne_top) hle)
      have : Subsingleton (PrimeSpectrum R) :=
        ⟨fun a b => PrimeSpectrum.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)⟩
      have : Nonempty (PrimeSpectrum R) := ⟨⟨m, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩⟩
      have hd0 : ringKrullDim R = 0 := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        refine congrArg WithBot.some (le_antisymm (iSup_le fun s => ?_) zero_le)
        by_contra hnz
        have hp : 0 < s.length := Nat.pos_of_ne_zero fun h => hnz (by simp [h])
        exact (s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from
          Fin.mk_lt_mk.mpr Nat.zero_lt_one)).ne (Subsingleton.elim _ _)
      rw [hd0] at hdim
      have : r + 1 = 0 := ENat.natCast_inj.mp (WithBot.coe_inj.mp hdim)
      omega
    have hmin_anti : ∀ P ∈ hmin_fin.toFinset, ∀ Q ∈ hmin_fin.toFinset, P ≠ Q → ¬ (Q ≤ P) :=
      fun P hP Q hQ hne hle =>
        hne (le_antisymm ((hmin_fin.mem_toFinset.mp hP).2 (hmin_fin.mem_toFinset.mp hQ).1 hle) hle)
    obtain ⟨x, hxm, hx2, hx_nmin⟩ :=
      exists_mem_max_not_sq_not_primes hm_ne_sq hmin_fin.toFinset hmin_prime hmin_nle hmin_anti
    -- Pass to the local quotient `Q := R ⧸ Ideal.span {x}`!
    let Ix : Ideal R := Ideal.span ({x} : Set R)
    have hIx_le : Ix ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    have : Nontrivial (R ⧸ Ix) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hIx_le)
    let _ : IsLocalRing (R ⧸ Ix) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk Ix) Ideal.Quotient.mk_surjective
    have hmaxQ : IsLocalRing.maximalIdeal (R ⧸ Ix) = m.map (Ideal.Quotient.mk Ix) := by
      symm; apply IsLocalRing.eq_maximalIdeal
      refine Ideal.Quotient.maximal_of_isField _ ?_
      let e : ((R ⧸ Ix) ⧸ m.map (Ideal.Quotient.mk Ix)) ≃+* (R ⧸ m) :=
        DoubleQuot.quotQuotEquivQuotOfLE hIx_le
      exact MulEquiv.isField (Field.toIsField (IsLocalRing.ResidueField R)) e.toMulEquiv
    -- Show `finrank (ResidueField (R ⧸ Ix)) (CotangentSpace (R ⧸ Ix)) = r`!
    let κ := IsLocalRing.ResidueField R
    let mQ := IsLocalRing.maximalIdeal (R ⧸ Ix)
    let xv : IsLocalRing.CotangentSpace R := Submodule.Quotient.mk ⟨x, hxm⟩
    have hxv_ne : xv ≠ 0 := by
      intro h0
      have h0 : (⟨x, hxm⟩ : m) ∈ m • (⊤ : Submodule R m) := (Submodule.Quotient.mk_eq_zero _).mp h0
      apply hx2; rw [sq]
      exact Submodule.smul_induction_on (p := fun w : m => w.1 ∈ m * m) h0
        (fun a ha b _ => Ideal.mul_mem_mul ha b.2)
        (fun _ _ h1 h2 => (m * m).add_mem h1 h2)
    -- Construct a semilinear isomorphism `CotangentSpace (R ⧸ Ix) ≃ CotangentSpace R ⧸ κ · [x]`!
    let σ : κ ≃+* IsLocalRing.ResidueField (R ⧸ Ix) :=
      ((DoubleQuot.quotQuotEquivQuotOfLE hIx_le).symm).trans (Ideal.quotEquivOfEq hmaxQ.symm)
    let V1 := IsLocalRing.CotangentSpace R ⧸
      Submodule.span κ ({xv} : Set (IsLocalRing.CotangentSpace R))
    have hfr_V1 : Module.finrank κ V1 = r := by
      have : FiniteDimensional κ (IsLocalRing.CotangentSpace R) :=
        Module.finite_of_finrank_pos (by rw [hr]; exact Nat.succ_pos r)
      have hadd2 := Submodule.finrank_quotient_add_finrank
        (Submodule.span κ ({xv} : Set (IsLocalRing.CotangentSpace R)))
      rw [hr, finrank_span_singleton hxv_ne] at hadd2
      exact Nat.add_right_cancel hadd2
    have hfr_Q : Module.finrank (IsLocalRing.ResidueField (R ⧸ Ix))
        (IsLocalRing.CotangentSpace (R ⧸ Ix)) = r := by
      have hmQ_of : ∀ {u : R}, u ∈ m → Ideal.Quotient.mk Ix u ∈ mQ := by
        intro u hu
        change Ideal.Quotient.mk Ix u ∈ IsLocalRing.maximalIdeal (R ⧸ Ix)
        rw [hmaxQ]; exact Ideal.mem_map_of_mem (Ideal.Quotient.mk Ix) hu
      let toCQ : m →+ IsLocalRing.CotangentSpace (R ⧸ Ix) :=
        { toFun := fun a => Submodule.Quotient.mk ⟨Ideal.Quotient.mk Ix a.1, hmQ_of a.2⟩
          map_zero' := Submodule.Quotient.mk_zero _
          map_add' := fun a b => by
            have hadd : (⟨Ideal.Quotient.mk Ix (a + b).1, hmQ_of (a + b).2⟩ : mQ) =
                (⟨Ideal.Quotient.mk Ix a.1, hmQ_of a.2⟩ : mQ) +
                ⟨Ideal.Quotient.mk Ix b.1, hmQ_of b.2⟩ :=
              Subtype.ext (map_add _ a.1 b.1)
            exact congrArg (Submodule.Quotient.mk (p := mQ • (⊤ : Submodule (R ⧸ Ix) mQ))) hadd }
      have htoCQ_ker1 : ∀ a ∈ m • (⊤ : Submodule R m), toCQ a = 0 := fun a ha =>
        Submodule.smul_induction_on ha
          (fun r hr b _ => (Submodule.Quotient.mk_eq_zero _).mpr (by
            have hrm : Ideal.Quotient.mk Ix r ∈ mQ := hmQ_of hr
            have hbm : Ideal.Quotient.mk Ix b.1 ∈ mQ := hmQ_of b.2
            have : (⟨Ideal.Quotient.mk Ix (r * b.1), hmQ_of (r • b).2⟩ : mQ) =
                Ideal.Quotient.mk Ix r • ⟨Ideal.Quotient.mk Ix b.1, hbm⟩ :=
              Subtype.ext (map_mul _ r b.1)
            exact this ▸ Submodule.smul_mem_smul hrm Submodule.mem_top))
          (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
      let lift1 : IsLocalRing.CotangentSpace R →+ IsLocalRing.CotangentSpace (R ⧸ Ix) :=
        QuotientAddGroup.lift (m • (⊤ : Submodule R m)).toAddSubgroup toCQ htoCQ_ker1
      have hsm1 : ∀ (c : κ) (v : IsLocalRing.CotangentSpace R),
          lift1 (c • v) = σ c • lift1 v := fun c v => by
        rcases Ideal.Quotient.mk_surjective c with ⟨a, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ v with ⟨b, rfl⟩
        exact congrArg (Submodule.Quotient.mk (p := mQ • ⊤)) (Subtype.ext (map_mul _ a b.1))
      have hker2 : ∀ v ∈ Submodule.span κ
          ({xv} : Set (IsLocalRing.CotangentSpace R)), lift1 v = 0 := fun v hv => by
        rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
        rw [hsm1]
        have hx0 : lift1 (Submodule.Quotient.mk ⟨x, hxm⟩) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (by
            have : (⟨Ideal.Quotient.mk Ix x, hmQ_of hxm⟩ : mQ) = 0 :=
              Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x))
            rw [this]; exact Submodule.zero_mem _)
        rw [hx0, smul_zero]
      let fwd : V1 →+ IsLocalRing.CotangentSpace (R ⧸ Ix) :=
        QuotientAddGroup.lift _ lift1 hker2
      have hbij : Function.Bijective fwd := by
        refine ⟨fun u₁ u₂ hu => ?_, fun w => ?_⟩
        · have hzero : ∀ u : V1, fwd u = 0 → u = 0 := fun u hu0 => by
            rcases Submodule.Quotient.mk_surjective _ u with ⟨v, rfl⟩
            rcases Submodule.Quotient.mk_surjective _ v with ⟨a, rfl⟩
            have hu0' : (⟨Ideal.Quotient.mk Ix a.1, hmQ_of a.2⟩ : mQ) ∈
                mQ • (⊤ : Submodule (R ⧸ Ix) mQ) := (Submodule.Quotient.mk_eq_zero _).mp hu0
            have hmem2 : Ideal.Quotient.mk Ix a.1 ∈ mQ ^ 2 := by
              rw [sq]
              exact Submodule.smul_induction_on (p := fun w : mQ => w.1 ∈ mQ * mQ) hu0'
                (fun c hc d _ => Ideal.mul_mem_mul hc d.2)
                (fun _ _ h1 h2 => (mQ * mQ).add_mem h1 h2)
            have hm2_map : mQ ^ 2 = (m ^ 2).map (Ideal.Quotient.mk Ix) := by
              change (IsLocalRing.maximalIdeal (R ⧸ Ix)) ^ 2 = _
              rw [hmaxQ, Ideal.map_pow]
            rw [hm2_map] at hmem2
            rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem2
              with ⟨b, hb, hba⟩
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hba.symm) with ⟨t, ht⟩
            have hbm : b ∈ m := Ideal.pow_le_self (by omega) hb
            have ha_eq : a = (⟨b, hbm⟩ : m) + t • (⟨x, hxm⟩ : m) := Subtype.ext (by
              change a.1 = b + t * x; linear_combination ht)
            have hb_mem : ∀ z ∈ m * m, ∃ hz : z ∈ m,
                (⟨z, hz⟩ : m) ∈ m • (⊤ : Submodule R m) := fun z hz2 =>
              Submodule.smul_induction_on
                (p := fun z : R => ∃ hz : z ∈ m, (⟨z, hz⟩ : m) ∈ m • (⊤ : Submodule R m)) hz2
                (fun c hc d hd => ⟨m.mul_mem_left c hd,
                  Submodule.smul_mem_smul hc (Submodule.mem_top : (⟨d, hd⟩ : m) ∈ ⊤)⟩)
                (fun _ _ ⟨hcm, hc⟩ ⟨hdm, hd⟩ =>
                  ⟨m.add_mem hcm hdm, (m • (⊤ : Submodule R m)).add_mem hc hd⟩)
            have hb0 : (Submodule.Quotient.mk ⟨b, hbm⟩ : IsLocalRing.CotangentSpace R) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr (hb_mem b (by rwa [← sq])).2
            refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
            rw [ha_eq, Submodule.Quotient.mk_add, hb0, zero_add]
            exact Submodule.mem_span_singleton.mpr ⟨Ideal.Quotient.mk m t, rfl⟩
          exact sub_eq_zero.mp (hzero (u₁ - u₂) (by rw [map_sub, hu, sub_self]))
        · rcases Submodule.Quotient.mk_surjective _ w with ⟨q, rfl⟩
          have hqm : q.1 ∈ m.map (Ideal.Quotient.mk Ix) := hmaxQ ▸ q.2
          rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hqm
            with ⟨a, ha, haq⟩
          refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨a, ha⟩), ?_⟩
          exact congrArg (Submodule.Quotient.mk (p := mQ • ⊤)) (Subtype.ext haq)
      rw [← hfr_V1]
      symm
      exact finrank_eq_of_semilinear σ (AddEquiv.ofBijective fwd hbij) fun c u => by
        rcases Submodule.Quotient.mk_surjective _ u with ⟨v, rfl⟩
        exact hsm1 c v
    -- Compute `ringKrullDim (R ⧸ Ix) = r` using Krull's principal ideal theorem!
    have hdim_Q : ringKrullDim (R ⧸ Ix) = ((r : ℕ) : WithBot ℕ∞) := by
      apply le_antisymm
      · simpa only [hfr_Q] using dim_le_cotangent_finrank (R ⧸ Ix)
      · have hkr : ringKrullDim R ≤ ringKrullDim (R ⧸ Ix) + 1 :=
          local_dim_le_quotient_add_one hxm
        rw [← hdim] at hkr
        cases hd : ringKrullDim (R ⧸ Ix) with
        | bot => rw [hd] at hkr; cases hkr
        | coe e =>
          cases e with
          | top => exact WithBot.coe_le_coe.mpr le_top
          | coe k =>
            rw [hd] at hkr
            have hk : r + 1 ≤ k + 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hkr)
            exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    have hreg_Q : OMA.S_mo_178860.IsRegularLocalRing (R ⧸ Ix) := ⟨inferInstance, by rw [hfr_Q, hdim_Q]⟩
    have hdom_Q : IsDomain (R ⧸ Ix) := isDomain_of_isRegularLocalRing r hreg_Q hfr_Q
    have hIx_prime : Ix.IsPrime := (Ideal.Quotient.isDomain_iff_prime Ix).mp hdom_Q
    obtain ⟨P, hPmin, hPIx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ix)
    have hx_not_P : x ∉ P := hx_nmin P (hmin_fin.mem_toFinset.mpr hPmin)
    have hP_smul : P ≤ Ix • P := fun y hy => by
      rcases Ideal.mem_span_singleton.mp (hPIx hy) with ⟨t, rfl⟩
      have htP : t ∈ P := (hPmin.1.1.mem_or_mem hy).resolve_left hx_not_P
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) htP
    have hP_bot : P = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot Ix P
      (IsNoetherian.noetherian P) hP_smul
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hIx_le)
    have hbot_p : (⊥ : Ideal R).IsPrime := hP_bot ▸ hPmin.1.1
    have : NoZeroDivisors R :=
      ⟨fun {a b} hab => hbot_p.mem_or_mem (by rwa [Ideal.mem_bot])⟩
    exact NoZeroDivisors.to_isDomain R

lemma ker_eq_max_of_surj {R L : Type*} [CommRing R] [IsLocalRing R] [Field L]
    (f : R →+* L) (hf : Function.Surjective f) :
    RingHom.ker f = IsLocalRing.maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField (RingHom.ker f)
    (MulEquiv.isField (Field.toIsField L)
      (RingHom.quotientKerEquivOfSurjective hf).toMulEquiv))

noncomputable def residueFieldEquivOfSurj {R L : Type*} [CommRing R] [IsLocalRing R] [Field L]
    (f : R →+* L) (hf : Function.Surjective f) :
    IsLocalRing.ResidueField R ≃+* L :=
  (Ideal.quotEquivOfEq (ker_eq_max_of_surj f hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective hf)

lemma mvPoly_taylor_mem_ker_sq {L : Type*} [Field L] {n : ℕ}
    (x : Fin n → L) (g : MvPolynomial (Fin n) L) :
    g - MvPolynomial.C (MvPolynomial.eval x g) -
      ∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g)) *
        (MvPolynomial.X j - MvPolynomial.C (x j)) ∈
      (RingHom.ker (MvPolynomial.eval x : MvPolynomial (Fin n) L →+* L)) ^ 2 := by
  let Mx : Ideal (MvPolynomial (Fin n) L) := RingHom.ker (MvPolynomial.eval x)
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add g₁ g₂ h₁ h₂ =>
    have heq : (g₁ + g₂) - MvPolynomial.C (MvPolynomial.eval x (g₁ + g₂)) -
        ∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j (g₁ + g₂))) *
          (MvPolynomial.X j - MvPolynomial.C (x j)) =
        (g₁ - MvPolynomial.C (MvPolynomial.eval x g₁) -
          ∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g₁)) *
            (MvPolynomial.X j - MvPolynomial.C (x j))) +
        (g₂ - MvPolynomial.C (MvPolynomial.eval x g₂) -
          ∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g₂)) *
            (MvPolynomial.X j - MvPolynomial.C (x j))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact (Mx ^ 2).add_mem h₁ h₂
  | mul_X g k ih =>
    have hgk : g - MvPolynomial.C (MvPolynomial.eval x g) ∈ Mx := by
      change MvPolynomial.eval x _ = 0; simp
    have hyk : MvPolynomial.X k - MvPolynomial.C (x k) ∈ Mx := by
      change MvPolynomial.eval x _ = 0; simp
    let rg := g - MvPolynomial.C (MvPolynomial.eval x g) -
      ∑ j : Fin n, MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g)) *
        (MvPolynomial.X j - MvPolynomial.C (x j))
    have hpd : ∀ j : Fin n,
        MvPolynomial.eval x (MvPolynomial.pderiv j (g * MvPolynomial.X k)) =
          MvPolynomial.eval x (MvPolynomial.pderiv j g) * x k +
          (if j = k then MvPolynomial.eval x g else 0) := fun j => by
      classical
      rw [Derivation.leibniz, map_add]
      simp only [smul_eq_mul, map_mul, MvPolynomial.eval_X]
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl, MvPolynomial.pderiv_X_self, map_one]; ring
      · rw [if_neg hjk, MvPolynomial.pderiv_X_of_ne (Ne.symm hjk), map_zero]; ring
    have hdecomp : g * MvPolynomial.X k -
        MvPolynomial.C (MvPolynomial.eval x (g * MvPolynomial.X k)) -
        ∑ j : Fin n,
          MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j (g * MvPolynomial.X k))) *
            (MvPolynomial.X j - MvPolynomial.C (x j)) =
        rg * MvPolynomial.C (x k) +
          (g - MvPolynomial.C (MvPolynomial.eval x g)) *
            (MvPolynomial.X k - MvPolynomial.C (x k)) := by
      simp only [hpd, map_mul, map_add, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
      have hite : (∑ j : Fin n, MvPolynomial.C (if j = k then MvPolynomial.eval x g else 0) *
          (MvPolynomial.X j - MvPolynomial.C (x j))) =
          MvPolynomial.C (MvPolynomial.eval x g) *
            (MvPolynomial.X k - MvPolynomial.C (x k)) := by
        classical
        rw [Finset.sum_eq_single k
          (fun j _ hjk => by rw [if_neg hjk, map_zero, zero_mul])
          (fun hk => absurd (Finset.mem_univ k) hk), if_pos rfl]
      have hsum_eq :
          ∑ j : Fin n,
            MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g)) *
              MvPolynomial.C (x k) * (MvPolynomial.X j - MvPolynomial.C (x j)) =
          (∑ j : Fin n,
            MvPolynomial.C (MvPolynomial.eval x (MvPolynomial.pderiv j g)) *
              (MvPolynomial.X j - MvPolynomial.C (x j))) * MvPolynomial.C (x k) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hite, hsum_eq]; dsimp only [rg]; ring
    rw [hdecomp, sq]
    exact (Mx * Mx).add_mem ((Mx * Mx).mul_mem_right _ (by rwa [← sq]))
      (Ideal.mul_mem_mul hgk hyk)

lemma exists_local_deriv_from_ideal {B L Q : Type*} [CommRing B] [Field L]
    [AddCommGroup Q] [Module L Q]
    (Px : Ideal B) [Px.IsPrime]
    (evB : B →+* L) (hmem_Px : ∀ b : B, b ∈ Px ↔ evB b = 0)
    (dB : B →+ Q) (hdB_mul : ∀ a b : B, dB (a * b) = evB a • dB b + evB b • dB a)
    (evLoc : Localization.AtPrime Px →+* L)
    (hevLoc_eq : ∀ b : B, evLoc (algebraMap B (Localization.AtPrime Px) b) = evB b) :
    ∃ dR : IsLocalRing.maximalIdeal (Localization.AtPrime Px) →+ Q,
      (∀ (r : IsLocalRing.maximalIdeal (Localization.AtPrime Px))
         (b : B) (_ : b ∈ Px) (s : Px.primeCompl),
        algebraMap B (Localization.AtPrime Px) s.1 * r.1 =
          algebraMap B (Localization.AtPrime Px) b →
        dR r = (evB s.1)⁻¹ • dB b) ∧
      (∀ r : IsLocalRing.maximalIdeal (Localization.AtPrime Px),
        ∃ (b : B) (_ : b ∈ Px) (s : Px.primeCompl),
          algebraMap B (Localization.AtPrime Px) s.1 * r.1 =
            algebraMap B (Localization.AtPrime Px) b) ∧
      (∀ (a : Localization.AtPrime Px)
         (r : IsLocalRing.maximalIdeal (Localization.AtPrime Px)),
        dR (a • r) = evLoc a • dR r) := by
  let R := Localization.AtPrime Px
  let ι : B →+* R := algebraMap B R
  let mR := IsLocalRing.maximalIdeal R
  have hmap_mR : Ideal.map ι Px = mR := Localization.AtPrime.map_eq_maximalIdeal
  have hmem_map : ∀ r : mR, r.1 ∈ Ideal.map ι Px := fun r => by rw [hmap_mR]; exact r.2
  have hs_ne : ∀ s : Px.primeCompl, evB s.1 ≠ 0 := fun s h0 => s.2 ((hmem_Px s.1).mpr h0)
  let dR_fun : mR → Q := fun r =>
    let p := (IsLocalization.mem_map_algebraMap_iff Px.primeCompl R).mp (hmem_map r)
    (evB p.choose.2.1)⁻¹ • dB p.choose.1.1
  have hdR_spec : ∀ (r : mR) (b : B) (_ : b ∈ Px) (s : Px.primeCompl),
      ι s.1 * r.1 = ι b → dR_fun r = (evB s.1)⁻¹ • dB b := fun r b hb s hsr => by
    let p := (IsLocalization.mem_map_algebraMap_iff Px.primeCompl R).mp (hmem_map r)
    have hp : ι p.choose.2.1 * r.1 = ι p.choose.1.1 := by rw [mul_comm]; exact p.choose_spec
    change (evB p.choose.2.1)⁻¹ • dB p.choose.1.1 = (evB s.1)⁻¹ • dB b
    have heqR : ι (s.1 * p.choose.1.1) = ι (p.choose.2.1 * b) := by
      rw [map_mul, map_mul, ← hp, ← hsr]; ring
    rcases (IsLocalization.eq_iff_exists Px.primeCompl R).mp heqR with ⟨t, ht⟩
    have hsb0 : evB b = 0 := (hmem_Px b).mp hb
    have hpb0 : evB p.choose.1.1 = 0 := (hmem_Px p.choose.1.1).mp p.choose.1.2
    have hd := congrArg dB ht
    simp only [hdB_mul, map_mul, hsb0, hpb0, mul_zero, zero_smul, add_zero] at hd
    have hd' : evB s.1 • dB p.choose.1.1 = evB p.choose.2.1 • dB b := by
      have h1 := congrArg ((evB t.1)⁻¹ • ·) hd
      simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hs_ne t), one_mul] using h1
    calc (evB p.choose.2.1)⁻¹ • dB p.choose.1.1
        = ((evB p.choose.2.1)⁻¹ * (evB s.1)⁻¹) • (evB s.1 • dB p.choose.1.1) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hs_ne s), mul_one]
      _ = ((evB p.choose.2.1)⁻¹ * (evB s.1)⁻¹) • (evB p.choose.2.1 • dB b) := by rw [hd']
      _ = (evB s.1)⁻¹ • dB b := by
          rw [smul_smul, mul_comm (evB p.choose.2.1)⁻¹, mul_assoc,
            inv_mul_cancel₀ (hs_ne p.choose.2), mul_one]
  have hmem_surj : ∀ r : mR, ∃ (b : B) (_ : b ∈ Px) (s : Px.primeCompl), ι s.1 * r.1 = ι b :=
    fun r => by
      rcases (IsLocalization.mem_map_algebraMap_iff Px.primeCompl R).mp (hmem_map r)
        with ⟨⟨b, s⟩, hbs⟩
      exact ⟨b.1, b.2, s, by rw [mul_comm]; exact hbs⟩
  let dR : mR →+ Q :=
    { toFun := dR_fun
      map_zero' := by rw [hdR_spec 0 0 Px.zero_mem 1 (by simp), map_zero, smul_zero]
      map_add' := fun r₁ r₂ => by
        obtain ⟨b₁, hb₁, s₁, h₁⟩ := hmem_surj r₁
        obtain ⟨b₂, hb₂, s₂, h₂⟩ := hmem_surj r₂
        have hs₁0 := hs_ne s₁
        have hs₂0 := hs_ne s₂
        rw [hdR_spec r₁ b₁ hb₁ s₁ h₁, hdR_spec r₂ b₂ hb₂ s₂ h₂,
          hdR_spec (r₁ + r₂) (s₂.1 * b₁ + s₁.1 * b₂)
            (Px.add_mem (Px.mul_mem_left _ hb₁) (Px.mul_mem_left _ hb₂)) (s₁ * s₂)
            (by change ι (s₁.1 * s₂.1) * (r₁.1 + r₂.1) = _
                simp only [map_add, map_mul]
                calc ι s₁.1 * ι s₂.1 * (r₁.1 + r₂.1)
                    = ι s₂.1 * (ι s₁.1 * r₁.1) + ι s₁.1 * (ι s₂.1 * r₂.1) := by ring
                  _ = ι s₂.1 * ι b₁ + ι s₁.1 * ι b₂ := by rw [h₁, h₂])]
        have hb₁0 : evB b₁ = 0 := (hmem_Px b₁).mp hb₁
        have hb₂0 : evB b₂ = 0 := (hmem_Px b₂).mp hb₂
        change (evB (s₁.1 * s₂.1))⁻¹ • dB (s₂.1 * b₁ + s₁.1 * b₂) = _
        simp only [map_add, hdB_mul, hb₁0, hb₂0, zero_smul, add_zero, map_mul, smul_add, smul_smul]
        congr 2
        · field_simp
        · field_simp }
  refine ⟨dR, hdR_spec, hmem_surj, fun a r => ?_⟩
  obtain ⟨⟨ba, sa⟩, ha⟩ := IsLocalization.surj Px.primeCompl a
  obtain ⟨b, hb, s, hr⟩ := hmem_surj r
  have hsa0 := hs_ne sa
  have hs0 := hs_ne s
  have hb0 : evB b = 0 := (hmem_Px b).mp hb
  have hev_a : evLoc a = evB ba * (evB sa.1)⁻¹ := by
    have hmul := congrArg evLoc ha
    rw [map_mul, hevLoc_eq, hevLoc_eq] at hmul
    rw [← hmul, mul_assoc, mul_inv_cancel₀ hsa0, mul_one]
  change dR_fun (a • r) = evLoc a • dR_fun r
  rw [hdR_spec r b hb s hr,
    hdR_spec (a • r) (ba * b) (Px.mul_mem_left ba hb) (sa * s)
      (by change ι (sa.1 * s.1) * (a * r.1) = ι (ba * b)
          rw [map_mul, map_mul]
          calc ι sa.1 * ι s.1 * (a * r.1) = (a * ι sa.1) * (ι s.1 * r.1) := by ring
            _ = ι ba * ι b := by rw [ha, hr])]
  change (evB (sa.1 * s.1))⁻¹ • dB (ba * b) = _
  rw [hdB_mul, hb0, zero_smul, add_zero, map_mul, hev_a, smul_smul, smul_smul]
  congr 1; field_simp

lemma cotangent_dR_inj_aux {L : Type*} [Field L] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) L) (x : Fin n → L)
    (hx : ∀ i : Fin u, MvPolynomial.eval x (h i) = 0)
    (Px : Ideal (MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range h))) [Px.IsPrime]
    (hPx : Px = Ideal.map (Ideal.Quotient.mk (Ideal.span (Set.range h)))
      (RingHom.ker (MvPolynomial.eval x)))
    (evB : (MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range h)) →+* L)
    (hmem_Px : ∀ b, b ∈ Px ↔ evB b = 0)
    (dB : (MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range h)) →+
      ((Fin n → L) ⧸ Submodule.span L (Set.range fun i : Fin u =>
        fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j (h i)))))
    (hdB_mk : ∀ g : MvPolynomial (Fin n) L,
      dB (Ideal.Quotient.mk (Ideal.span (Set.range h)) g) =
        Submodule.Quotient.mk (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g)))
    (r : IsLocalRing.maximalIdeal (Localization.AtPrime Px))
    (b : MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range h)) (hb : b ∈ Px)
    (s : Px.primeCompl)
    (hsr : algebraMap _ (Localization.AtPrime Px) s.1 * r.1 =
      algebraMap _ (Localization.AtPrime Px) b)
    (hq0 : (evB s.1)⁻¹ • dB b = 0) :
    r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Px) •
      (⊤ : Submodule (Localization.AtPrime Px)
        (IsLocalRing.maximalIdeal (Localization.AtPrime Px))) := by
  let S := MvPolynomial (Fin n) L
  let J : Ideal S := Ideal.span (Set.range h)
  let Mx : Ideal S := RingHom.ker (MvPolynomial.eval x)
  let R := Localization.AtPrime Px
  let ι := algebraMap (S ⧸ J) R
  let mR := IsLocalRing.maximalIdeal R
  let grad : S → (Fin n → L) := fun g j => MvPolynomial.eval x (MvPolynomial.pderiv j g)
  let W : Submodule L (Fin n → L) := Submodule.span L (Set.range fun i : Fin u => grad (h i))
  have hJ_le : J ≤ Mx := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have hgrad_add : ∀ a₁ a₂ : S, grad (a₁ + a₂) = grad a₁ + grad a₂ := fun a₁ a₂ =>
    funext fun j => by simp [grad, map_add]
  have hgrad_mul : ∀ a₁ a₂ : S,
      grad (a₁ * a₂) = MvPolynomial.eval x a₁ • grad a₂ + MvPolynomial.eval x a₂ • grad a₁ :=
    fun a₁ a₂ => funext fun j => by
      change MvPolynomial.eval x (MvPolynomial.pderiv j (a₁ * a₂)) =
        MvPolynomial.eval x a₁ * MvPolynomial.eval x (MvPolynomial.pderiv j a₂) +
        MvPolynomial.eval x a₂ * MvPolynomial.eval x (MvPolynomial.pderiv j a₁)
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hs0 : evB s.1 ≠ 0 := fun h0 => s.2 ((hmem_Px s.1).mpr h0)
  have hdB0 : dB b = 0 := by
    have h1 := congrArg (evB s.1 • ·) hq0
    simpa only [smul_smul, mul_inv_cancel₀ hs0, one_smul, smul_zero] using h1
  have hb' : b ∈ Ideal.map (Ideal.Quotient.mk J) Mx := hPx ▸ hb
  rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hb'
    with ⟨g, hgMx, hgb⟩
  rw [← hgb, hdB_mk] at hdB0; rw [← hgb] at hsr
  have hgrad_W : grad g ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hdB0
  have hexJ : ∀ v ∈ W, ∃ j₀ ∈ J, grad j₀ = v := fun v hv =>
    Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; exact ⟨h i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩)
      ⟨0, J.zero_mem, funext fun j => by simp [grad]⟩
      (fun _ _ _ _ ⟨j₁, hj₁, he₁⟩ ⟨j₂, hj₂, he₂⟩ =>
        ⟨j₁ + j₂, J.add_mem hj₁ hj₂, by rw [hgrad_add, he₁, he₂]⟩)
      (fun c _ _ ⟨j₁, hj₁, he₁⟩ =>
        ⟨MvPolynomial.C c * j₁, J.mul_mem_left _ hj₁, by
          have hj₁0 : MvPolynomial.eval x j₁ = 0 := hJ_le hj₁
          rw [hgrad_mul, MvPolynomial.eval_C, hj₁0, zero_smul, add_zero, he₁]⟩)
      hv
  obtain ⟨j₀, hj₀, hgj₀⟩ := hexJ (grad g) hgrad_W
  let g' : S := g - j₀
  have hg'0 : MvPolynomial.eval x g' = 0 := by
    have hg0 : MvPolynomial.eval x g = 0 := hgMx
    rw [map_sub, hg0, hJ_le hj₀, sub_zero]
  have hg'_grad : grad g' = 0 := by
    have h1 := hgrad_add g' j₀
    rw [show g' + j₀ = g by simp [g'], hgj₀] at h1
    exact add_right_cancel (h1.symm.trans (zero_add (grad g)).symm)
  have hg'_Mx2 : g' ∈ Mx ^ 2 := by
    have ht := mvPoly_taylor_mem_ker_sq x g'
    have hgr : ∀ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j g') = 0 :=
      congrFun hg'_grad
    simpa only [hg'0, hgr, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] using ht
  have hmk_eq : Ideal.Quotient.mk J g' = Ideal.Quotient.mk J g :=
    Ideal.Quotient.eq.mpr (by simpa [g'] using J.neg_mem hj₀)
  have hmap_mR : Ideal.map ι Px = mR := Localization.AtPrime.map_eq_maximalIdeal
  have hbmR2 : ι (Ideal.Quotient.mk J g') ∈ mR ^ 2 := by
    rw [sq] at hg'_Mx2 ⊢
    refine Submodule.mul_induction_on hg'_Mx2 (fun a₁ ha₁ a₂ ha₂ => ?_)
      (fun _ _ h1 h2 => by rw [map_add, map_add]; exact (mR * mR).add_mem h1 h2)
    rw [map_mul, map_mul]
    have hm1 : ι (Ideal.Quotient.mk J a₁) ∈ mR := by
      rw [← hmap_mR]; exact Ideal.mem_map_of_mem ι (hPx.symm ▸ Ideal.mem_map_of_mem _ ha₁)
    have hm2 : ι (Ideal.Quotient.mk J a₂) ∈ mR := by
      rw [← hmap_mR]; exact Ideal.mem_map_of_mem ι (hPx.symm ▸ Ideal.mem_map_of_mem _ ha₂)
    exact Ideal.mul_mem_mul hm1 hm2
  rcases (IsLocalization.map_units R s).exists_left_inv with ⟨su, hsu⟩
  have hr_mR2 : r.1 ∈ mR * mR := by
    rw [← sq]
    have hreq : r.1 = su * ι (Ideal.Quotient.mk J g') := by
      rw [hmk_eq, ← hsr, ← mul_assoc, hsu, one_mul]
    rw [hreq]; exact (mR ^ 2).mul_mem_left su hbmR2
  have hsmul' : ∀ w ∈ mR * mR, ∃ hw : w ∈ mR, (⟨w, hw⟩ : mR) ∈ mR • (⊤ : Submodule R mR) :=
    fun w hw => Submodule.mul_induction_on hw
      (fun c hc d hd => ⟨mR.mul_mem_left c hd,
        Submodule.smul_mem_smul hc (Submodule.mem_top : (⟨d, hd⟩ : mR) ∈ ⊤)⟩)
      (fun _ _ ⟨h1, hm1⟩ ⟨h2, hm2⟩ => ⟨mR.add_mem h1 h2,
        (mR • (⊤ : Submodule R mR)).add_mem hm1 hm2⟩)
  exact (hsmul' r.1 hr_mR2).2

lemma cotangent_finrank_from_dR {R L Q : Type*} [CommRing R] [IsLocalRing R] [Field L]
    [AddCommGroup Q] [Module L Q]
    (evLoc : R →+* L) (hevLoc_surj : Function.Surjective evLoc)
    (dR : IsLocalRing.maximalIdeal R →+ Q)
    (hdR_smul : ∀ (a : R) (r : IsLocalRing.maximalIdeal R), dR (a • r) = evLoc a • dR r)
    (hdR_inj : ∀ r : IsLocalRing.maximalIdeal R, dR r = 0 →
      r ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (IsLocalRing.maximalIdeal R)))
    (hdR_surj : Function.Surjective dR) :
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) =
      Module.finrank L Q := by
  let mR := IsLocalRing.maximalIdeal R
  have hker : RingHom.ker evLoc = mR := ker_eq_max_of_surj evLoc hevLoc_surj
  let σ : IsLocalRing.ResidueField R ≃+* L := residueFieldEquivOfSurj evLoc hevLoc_surj
  have hdR_ker : ∀ r ∈ mR • (⊤ : Submodule R mR), dR r = 0 := fun r hr =>
    Submodule.smul_induction_on hr
      (fun a ha b _ => by
        have ha0 : evLoc a = 0 := by rwa [← hker] at ha
        rw [hdR_smul, ha0, zero_smul])
      (fun _ _ hu hv => by rw [map_add, hu, hv, add_zero])
  let fwd : IsLocalRing.CotangentSpace R →+ Q :=
    QuotientAddGroup.lift (mR • (⊤ : Submodule R mR)).toAddSubgroup dR hdR_ker
  have hbij : Function.Bijective fwd :=
    ⟨fun q₁ q₂ hq => sub_eq_zero.mp (by
      rcases Submodule.Quotient.mk_surjective _ (q₁ - q₂) with ⟨r, hr⟩
      rw [← hr]; refine (Submodule.Quotient.mk_eq_zero _).mpr (hdR_inj r ?_)
      change fwd (Submodule.Quotient.mk r) = 0; rw [hr, map_sub, hq, sub_self]),
     fun w => let ⟨r, hr⟩ := hdR_surj w; ⟨Submodule.Quotient.mk r, hr⟩⟩
  exact finrank_eq_of_semilinear σ (AddEquiv.ofBijective fwd hbij) fun c q => by
    rcases Ideal.Quotient.mk_surjective c with ⟨a, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ q with ⟨r, rfl⟩
    exact hdR_smul a r

/-- Taylor-expansion computation of the Zariski cotangent dimension of `(L[x_1, ..., x_n] ⧸ J)_{P_x}`
at any `L`-rational point `x ∈ Z(J)`: `finrank = n - finrank_L (span {∇(h i)(x)})`. -/
lemma cotangent_finrank_mvPoly_atPrime {L : Type*} [Field L] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) L) (x : Fin n → L)
    (hx : ∀ i : Fin u, MvPolynomial.eval x (h i) = 0) :
    let J : Ideal (MvPolynomial (Fin n) L) := Ideal.span (Set.range h)
    let Mx : Ideal (MvPolynomial (Fin n) L) := RingHom.ker (MvPolynomial.eval x)
    let Px : Ideal (MvPolynomial (Fin n) L ⧸ J) := Ideal.map (Ideal.Quotient.mk J) Mx
    ∀ (_ : Px.IsPrime),
      Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime Px))
        (IsLocalRing.CotangentSpace (Localization.AtPrime Px)) =
      n - Module.finrank L
        (Submodule.span L (Set.range fun i : Fin u =>
          fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j (h i)))) := by
  intro J Mx Px hPxp
  let S := MvPolynomial (Fin n) L
  let B := S ⧸ J
  let R := Localization.AtPrime Px
  let ι : B →+* R := algebraMap B R
  let mR := IsLocalRing.maximalIdeal R
  have hJ_le : J ≤ Mx := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  -- Step 2: Evaluation of `L`-linear map `grad : S → (Fin n → L)` vanishes on `Mx^2` and maps `J` to `W`!
  let grad : S → (Fin n → L) := fun g j => MvPolynomial.eval x (MvPolynomial.pderiv j g)
  let W : Submodule L (Fin n → L) :=
    Submodule.span L (Set.range fun i : Fin u => grad (h i))
  have hgrad_add : ∀ a b : S, grad (a + b) = grad a + grad b := fun a b =>
    funext fun j => by simp [grad, map_add]
  have hgrad_mul : ∀ a b : S,
      grad (a * b) = MvPolynomial.eval x a • grad b + MvPolynomial.eval x b • grad a :=
    fun a b => funext fun j => by
      change MvPolynomial.eval x (MvPolynomial.pderiv j (a * b)) =
        MvPolynomial.eval x a * MvPolynomial.eval x (MvPolynomial.pderiv j b) +
        MvPolynomial.eval x b * MvPolynomial.eval x (MvPolynomial.pderiv j a)
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hgrad_J : ∀ g ∈ J, grad g ∈ W := fun g hg =>
    (Submodule.span_induction
      (p := fun g _ => MvPolynomial.eval x g = 0 ∧ grad g ∈ W)
          (by rintro _ ⟨i, rfl⟩; exact ⟨hx i, Submodule.subset_span ⟨i, rfl⟩⟩)
          ⟨map_zero _, by rw [show grad 0 = 0 from funext fun j => by simp [grad]]; exact W.zero_mem⟩
          (fun a b _ _ ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero],
            by rw [hgrad_add]; exact W.add_mem ha.2 hb.2⟩)
          (fun a b _ hb => ⟨by rw [smul_eq_mul, map_mul, hb.1, mul_zero],
            by rw [smul_eq_mul, hgrad_mul, hb.1, zero_smul, add_zero]
               exact W.smul_mem _ hb.2⟩)
      hg).2
  -- Step 3: Build residue isomorphism `evR : IsLocalRing.ResidueField R ≃+* L` and semilinear
  -- isomorphism `CotangentSpace R ≃ ((Fin n → L) ⧸ W)`!
  obtain ⟨evB, hevB_mk⟩ : ∃ f : B →+* L, ∀ g : S, f (Ideal.Quotient.mk J g) = MvPolynomial.eval x g :=
    ⟨Ideal.Quotient.lift J (MvPolynomial.eval x) fun g hg => hJ_le hg, fun _ => rfl⟩
  have hevB_ker : RingHom.ker evB = Px := by
    ext q; rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
    change evB (Ideal.Quotient.mk J g) = 0 ↔ Ideal.Quotient.mk J g ∈ Ideal.map (Ideal.Quotient.mk J) Mx
    rw [hevB_mk]
    constructor
    · intro hg; exact Ideal.mem_map_of_mem _ hg
    · intro hg
      rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hg with ⟨a, ha, hag⟩
      have hsub : MvPolynomial.eval x (g - a) = 0 := hJ_le (Ideal.Quotient.eq.mp hag.symm)
      have ha0 : MvPolynomial.eval x a = 0 := ha
      rw [map_sub, ha0, sub_zero] at hsub; exact hsub
  obtain ⟨evLoc, hevLoc_eq⟩ : ∃ f : R →+* L, ∀ b : B, f (ι b) = evB b :=
    ⟨IsLocalization.lift (M := Px.primeCompl) (g := evB) fun s =>
      isUnit_iff_ne_zero.mpr fun h0 =>
        s.2 (by have hm : s.1 ∈ RingHom.ker evB := h0; rwa [hevB_ker] at hm),
     fun _ => IsLocalization.lift_eq (M := Px.primeCompl) _ _⟩
  have hevLoc_surj : Function.Surjective evLoc := fun c =>
    ⟨ι (Ideal.Quotient.mk J (MvPolynomial.C c)), by
      rw [hevLoc_eq, hevB_mk]; exact MvPolynomial.eval_C c⟩
  have hmem_Px : ∀ b : B, b ∈ Px ↔ evB b = 0 := fun b => by rw [← hevB_ker]; rfl
  obtain ⟨dB, hdB_mk, hdB_mul⟩ : ∃ d : B →+ ((Fin n → L) ⧸ W),
      (∀ g : S, d (Ideal.Quotient.mk J g) = Submodule.Quotient.mk (grad g)) ∧
      (∀ a b : B, d (a * b) = evB a • d b + evB b • d a) := by
    let dS : S →+ ((Fin n → L) ⧸ W) :=
      { toFun := fun g => Submodule.Quotient.mk (grad g)
        map_zero' := by rw [show grad 0 = 0 from funext fun j => by simp [grad]]; rfl
        map_add' := fun a b => by rw [hgrad_add]; rfl }
    refine ⟨QuotientAddGroup.lift J.toAddSubgroup dS fun g hg =>
      (Submodule.Quotient.mk_eq_zero W).mpr (hgrad_J g hg), fun _ => rfl, fun a b => ?_⟩
    rcases Ideal.Quotient.mk_surjective a with ⟨ga, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨gb, rfl⟩
    change Submodule.Quotient.mk (grad (ga * gb)) = _
    rw [hgrad_mul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, hevB_mk, hevB_mk]
    rfl
  obtain ⟨dR, hdR_spec, hmem_mR_surj, hdR_smul⟩ :=
    exists_local_deriv_from_ideal Px evB hmem_Px dB hdB_mul evLoc hevLoc_eq
  have hfr : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) =
      Module.finrank L ((Fin n → L) ⧸ W) :=
    cotangent_finrank_from_dR evLoc hevLoc_surj dR hdR_smul
      (fun r hr0 => by
        obtain ⟨b, hb, s, hsr⟩ := hmem_mR_surj r
        rw [hdR_spec r b hb s hsr] at hr0
        exact cotangent_dR_inj_aux h x hx Px rfl evB hmem_Px dB hdB_mk r b hb s hsr hr0)
      (fun w => by
        rcases Submodule.Quotient.mk_surjective W w with ⟨v, rfl⟩
        let g : S :=
          ∑ j : Fin n, MvPolynomial.C (v j) * (MvPolynomial.X j - MvPolynomial.C (x j))
        have hgMx : g ∈ Mx := by change MvPolynomial.eval x g = 0; simp [g]
        have hmap_mR : Ideal.map ι Px = mR := Localization.AtPrime.map_eq_maximalIdeal
        have hrm : ι (Ideal.Quotient.mk J g) ∈ mR := by
          rw [← hmap_mR]; exact Ideal.mem_map_of_mem ι (Ideal.mem_map_of_mem _ hgMx)
        refine ⟨⟨ι (Ideal.Quotient.mk J g), hrm⟩, ?_⟩
        rw [hdR_spec _ (Ideal.Quotient.mk J g) (Ideal.mem_map_of_mem _ hgMx) 1 (by simp; rfl)]
        simp only [Submonoid.coe_one, map_one, inv_one, one_smul, hdB_mk]
        congr 1; ext j₀; classical
        have hpdg : MvPolynomial.pderiv j₀ g = MvPolynomial.C (v j₀) := by
          simp only [g, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C,
            add_zero, map_sub, MvPolynomial.pderiv_X, sub_zero, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change MvPolynomial.eval x (MvPolynomial.pderiv j₀ g) = v j₀
        rw [hpdg, MvPolynomial.eval_C])
  rw [hfr]
  have hadd := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun L] at hadd
  change Module.finrank L ((Fin n → L) ⧸ W) = n - Module.finrank L W
  omega

/-- Row-span dimension of `A : Matrix (Fin u) (Fin n) L` is `< c` iff every `c × c` minor of `A`
has determinant `0`. -/
lemma rowSpan_finrank_lt_iff_minors_zero {L : Type*} [Field L] {u n : ℕ}
    (A : Matrix (Fin u) (Fin n) L) (c : ℕ) :
    Module.finrank L (Submodule.span L (Set.range A)) < c ↔
      ∀ (r : Fin c → Fin u) (s : Fin c → Fin n), (A.submatrix r s).det = 0 := by
  classical
  constructor
  · intro hlt r s
    by_contra hdet
    -- If `det (A.submatrix r s) ≠ 0`, then `i ↦ A (r i)` are `c` linearly independent rows in `span (range A)`!
    have hli_sub : LinearIndependent L (A.submatrix r s) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hli : LinearIndependent L (fun i : Fin c => (⟨A (r i), Submodule.subset_span ⟨r i, rfl⟩⟩ :
        Submodule.span L (Set.range A))) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hval := congrArg Subtype.val hg
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
      exact Fintype.linearIndependent_iff.mp hli_sub g (funext fun j => by
        have := congrFun hval (s j)
        simpa [Finset.sum_apply] using this)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  · intro hall
    by_contra hge; push Not at hge
    -- Extract `r : Fin c → Fin u` with `LinearIndependent L (A ∘ r)`, then extract `s : Fin c → Fin n`!
    have hex_sub : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) L),
        c ≤ Module.finrank L (Submodule.span L (Set.range M)) →
        ∃ idx : Fin c → Fin p, LinearIndependent L (fun a : Fin c => M (idx a)) := by
      intro p q M hM
      have hstep : ∀ m ≤ p, ∃ T : Finset (Fin p),
          (T.card = m ∧ LinearIndependent L (fun i : T => M i.1)) ∨
          (LinearIndependent L (fun i : T => M i.1) ∧
            ∀ k : Fin p, M k ∈ Submodule.span L (Set.range fun i : T => M i.1)) := by
        intro m; induction m with
        | zero => intro _; exact ⟨∅, Or.inl ⟨rfl, linearIndependent_empty_type⟩⟩
        | succ m ihm =>
          intro hmp
          rcases ihm (by omega) with ⟨T, ⟨hTc, hTli⟩ | hdone⟩
          · by_cases hallM : ∀ k : Fin p, M k ∈ Submodule.span L (Set.range fun i : T => M i.1)
            · exact ⟨T, Or.inr ⟨hTli, hallM⟩⟩
            · push Not at hallM; rcases hallM with ⟨k, hk⟩
              have hkT : k ∉ T := fun hm => hk (Submodule.subset_span ⟨⟨k, hm⟩, rfl⟩)
              refine ⟨insert k T, Or.inl ⟨by rw [Finset.card_insert_of_notMem hkT, hTc], ?_⟩⟩
              rw [Fintype.linearIndependent_iff]; intro g hg
              have hsp : g ⟨k, Finset.mem_insert_self k T⟩ • M k +
                  ∑ i : T, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • M i.1 = 0 := by
                rw [← hg, Finset.univ_eq_attach]
                let F : Fin p → Fin q → L := fun x =>
                  if h : x ∈ insert k T then g ⟨x, h⟩ • M x else 0
                have hL : ∑ j ∈ (insert k T).attach, g j • M j.1 = ∑ x ∈ insert k T, F x := by
                  rw [← Finset.sum_attach (insert k T) F]
                  exact Finset.sum_congr rfl fun j _ => by dsimp only [F]; rw [dif_pos j.2]
                have hR : ∑ x ∈ T, F x = ∑ i : T, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • M i.1 := by
                  rw [← Finset.sum_attach T F, Finset.univ_eq_attach]
                  exact Finset.sum_congr rfl fun i _ => by
                    dsimp only [F]; rw [dif_pos (Finset.mem_insert_of_mem i.2)]
                symm
                calc ∑ j ∈ (insert k T).attach, g j • M j.1
                    = ∑ x ∈ insert k T, F x := hL
                  _ = F k + ∑ x ∈ T, F x := Finset.sum_insert hkT
                  _ = g ⟨k, Finset.mem_insert_self k T⟩ • M k +
                        ∑ i : T, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • M i.1 := by
                      rw [hR]; dsimp only [F]; rw [dif_pos (Finset.mem_insert_self k T)]
              by_cases hgk : g ⟨k, Finset.mem_insert_self k T⟩ = 0
              · rw [hgk, zero_smul, zero_add] at hsp
                have h0 := Fintype.linearIndependent_iff.mp hTli _ hsp
                rintro ⟨j, hj⟩
                rcases Finset.mem_insert.mp hj with rfl | hjT
                · exact hgk
                · exact h0 ⟨j, hjT⟩
              · exfalso; apply hk
                have h2 := congrArg ((g ⟨k, Finset.mem_insert_self k T⟩)⁻¹ • ·)
                  (eq_neg_of_add_eq_zero_left hsp)
                rw [inv_smul_smul₀ hgk, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
                rw [h2]
                exact Submodule.sum_mem _ fun i _ => by
                  rw [smul_smul]
                  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          · exact ⟨T, Or.inr hdone⟩
      obtain ⟨T, hTli, hallM⟩ : ∃ T : Finset (Fin p),
          LinearIndependent L (fun i : T => M i.1) ∧
          ∀ k : Fin p, M k ∈ Submodule.span L (Set.range fun i : T => M i.1) := by
        rcases hstep p le_rfl with ⟨T, ⟨hTc, hTli⟩ | hdone⟩
        · refine ⟨T, hTli, fun k => ?_⟩
          have hTeq : T = Finset.univ := Finset.eq_univ_of_card T (hTc.trans (Fintype.card_fin p).symm)
          exact Submodule.subset_span ⟨⟨k, hTeq ▸ Finset.mem_univ k⟩, rfl⟩
        · exact ⟨T, hdone⟩
      have hsp_eq : Submodule.span L (Set.range M) = Submodule.span L (Set.range fun i : T => M i.1) :=
        le_antisymm (Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ hallM k)
          (Submodule.span_mono fun _ ⟨i, hi⟩ => hi ▸ ⟨i.1, rfl⟩)
      have hcT : c ≤ T.card := by
        rw [hsp_eq, finrank_span_eq_card hTli, Fintype.card_coe] at hM; exact hM
      obtain ⟨T₀, hT₀, hT₀c⟩ := Finset.exists_subset_card_eq hcT
      let eT : Fin c ≃ T₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT₀c])).symm
      exact ⟨fun a => (eT a).1, hTli.comp (fun a => ⟨(eT a).1, hT₀ (eT a).2⟩)
        fun a b h => eT.injective (Subtype.ext (congrArg (fun z : T => z.1) h))⟩
    obtain ⟨r, hli_rows⟩ := hex_sub A hge
    -- Transpose `B := (A.submatrix r id)ᵀ : Matrix (Fin n) (Fin c) L` has rank `c`, so `c` independent rows!
    let B : Matrix (Fin n) (Fin c) L := fun j a => A (r a) j
    have hkerB : ∀ g : Fin c → L, (∀ j : Fin n, ∑ a : Fin c, g a * B j a = 0) → g = 0 := by
      intro g hg; funext a
      exact Fintype.linearIndependent_iff.mp hli_rows g (funext fun j => by
        simpa [Finset.sum_apply, B] using hg j) a
    have hfrB : Module.finrank L (Submodule.span L (Set.range B)) = c := by
      apply le_antisymm
      · exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun L).le
      · -- If `< c`, nonzero element in orthogonal complement contradicts `hkerB`!
        let Wb := Submodule.span L (Set.range B)
        let dualMap : (Fin c → L) →ₗ[L] Module.Dual L Wb :=
          { toFun := fun g =>
              { toFun := fun w => ∑ a : Fin c, g a * w.1 a
                map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
                map_smul' := fun t w => by simp [Finset.mul_sum, mul_left_comm] }
            map_add' := fun g₁ g₂ => LinearMap.ext fun w => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun t g => LinearMap.ext fun w => by simp [Finset.mul_sum, mul_assoc] }
        have hinj : Function.Injective dualMap := fun g₁ g₂ h => sub_eq_zero.mp (hkerB (g₁ - g₂)
          fun j => by
            have := LinearMap.congr_fun (show dualMap (g₁ - g₂) = 0 by rw [map_sub, h, sub_self])
              ⟨B j, Submodule.subset_span ⟨j, rfl⟩⟩
            exact this)
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rwa [Module.finrank_fin_fun L, Subspace.dual_finrank_eq] at hle
    obtain ⟨s, hli_cols⟩ := hex_sub B hfrB.ge
    have hdet_ne : Matrix.det (Matrix.transpose (A.submatrix r s)) ≠ 0 := by
        by_contra hd0
        obtain ⟨g, hg0, hmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd0
        exact hg0 (funext (Fintype.linearIndependent_iff.mp hli_cols g (funext fun a => by
          simpa [Matrix.vecMul, dotProduct, B] using congrFun hmul a)))
    rw [Matrix.det_transpose] at hdet_ne
    exact hdet_ne (hall r s)

/-- An ideal `J ⊆ L[x_1, ..., x_n]` is *Noether-equidimensional of dimension `k`* if `J` is radical
and every minimal prime `Q` of `J` admits an injective integral `L`-algebra homomorphism
`L[t_1, ..., t_k] →ₐ[L] L[x_1, ..., x_n] ⧸ Q`. -/
def IsNoetherEquidim {L : Type*} [Field L] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) L)) (k : ℕ) : Prop :=
  J.IsRadical ∧
  ∀ Q ∈ J.minimalPrimes,
    ∃ φ : MvPolynomial (Fin k) L →ₐ[L] (MvPolynomial (Fin n) L ⧸ Q),
      Function.Injective φ ∧ φ.toRingHom.IsIntegral

/-- Using Cohen-Seidenberg Going-Down over the integrally closed polynomial ring `L[t_1, ..., t_k]`
and incomparability, any Noether-equidimensional radical ideal `J` of dimension `k` has local Krull
dimension `k` at every `L`-rational point `x ∈ Z(J)`. -/
lemma krullDim_atPrime_of_isNoetherEquidim {L : Type*} [Field L] {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) L)} (hJ : IsNoetherEquidim J k)
    (x : Fin n → L) (hx : ∀ g ∈ J, MvPolynomial.eval x g = 0) :
    let Mx : Ideal (MvPolynomial (Fin n) L) := RingHom.ker (MvPolynomial.eval x)
    let Px : Ideal (MvPolynomial (Fin n) L ⧸ J) := Ideal.map (Ideal.Quotient.mk J) Mx
    ∀ (_ : Px.IsPrime),
      ringKrullDim (Localization.AtPrime Px) = ((k : ℕ) : WithBot ℕ∞) := by
  intro Mx Px hPxp
  let S := MvPolynomial (Fin n) L
  let B := S ⧸ J
  let R := Localization.AtPrime Px
  have hJ_le : J ≤ Mx := hx
  have hMx_max : Mx.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField L)
      (RingHom.quotientKerEquivOfSurjective (fun c =>
        ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)).toMulEquiv)
  -- Pick a minimal prime `Q₀` of `J` contained in `Mx`!
  obtain ⟨Q₀, hQ₀m, hQ₀Mx⟩ := Ideal.exists_minimalPrimes_le hJ_le
  apply le_antisymm
  · -- Upper bound: any strict chain of primes in `R` corresponds to `J ≤ U_0 < ... < U_r ≤ Mx`;
    -- pick `Q ∈ J.minimalPrimes` with `Q ≤ U_0`, project along `φ : L[t_1..t_k] ↪ S ⧸ Q`, get `r ≤ k`!
    have : Nonempty (PrimeSpectrum R) := ⟨⟨IsLocalRing.maximalIdeal R,
      (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun s => ?_)
    let pull : PrimeSpectrum R → Ideal S := fun p =>
      (p.asIdeal.comap (algebraMap B R)).comap (Ideal.Quotient.mk J)
    have hpull_p : ∀ p : PrimeSpectrum R, (pull p).IsPrime := fun p => by
      have := p.isPrime
      have : (p.asIdeal.comap (algebraMap B R)).IsPrime := Ideal.IsPrime.comap _
      exact Ideal.IsPrime.comap _
    have hpull_J : ∀ p : PrimeSpectrum R, J ≤ pull p := fun p g hg => by
      change algebraMap B R (Ideal.Quotient.mk J g) ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]; exact p.asIdeal.zero_mem
    have hpull_lt : ∀ {p₁ p₂ : PrimeSpectrum R}, p₁ < p₂ → pull p₁ < pull p₂ :=
      fun {p₁ p₂} hlt => lt_of_le_of_ne
        (Ideal.comap_mono (Ideal.comap_mono hlt.le)) fun heq => hlt.ne (PrimeSpectrum.ext (by
          have hc : p₁.asIdeal.comap (algebraMap B R) = p₂.asIdeal.comap (algebraMap B R) := by
            ext q; rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
            exact Ideal.ext_iff.mp heq g
          rw [← IsLocalization.map_under Px.primeCompl R p₁.asIdeal,
              ← IsLocalization.map_under Px.primeCompl R p₂.asIdeal]
          exact congrArg (Ideal.map (algebraMap B R)) hc))
    obtain ⟨Q, hQm, hQle⟩ := Ideal.exists_minimalPrimes_le (hpull_J (s ⟨0, Nat.zero_lt_succ _⟩))
    have : Q.IsPrime := hQm.1.1
    obtain ⟨φ, hφ_inj, hφ_int⟩ := hJ.2 Q hQm
    let _ : Algebra (MvPolynomial (Fin k) L) (S ⧸ Q) := φ.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin k) L) (S ⧸ Q) :=
      ⟨hφ_int⟩
    let sA : LTSeries (PrimeSpectrum (MvPolynomial (Fin k) L)) :=
      { length := s.length
        toFun := fun i =>
          have hle_i : Q ≤ pull (s i) := by
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hip
            · have : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
              exact this ▸ hQle
            · exact hQle.trans (hpull_lt (s.strictMono
                (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) < i from
                  Fin.mk_lt_mk.mpr hip))).le
          have := hpull_p (s i)
          have hmp : ((pull (s i)).map (Ideal.Quotient.mk Q)).IsPrime :=
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rwa [Ideal.mk_ker])
          ⟨((pull (s i)).map (Ideal.Quotient.mk Q)).comap φ.toRingHom, Ideal.IsPrime.comap _⟩
        step := fun i => by
          have hle_a : Q ≤ pull (s i.castSucc) := by
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hip
            · exact (show i.castSucc = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hi0) ▸ hQle
            · exact hQle.trans (hpull_lt (s.strictMono (Fin.mk_lt_mk.mpr hip))).le
          have hltS : pull (s i.castSucc) < pull (s i.succ) :=
            hpull_lt (s.strictMono i.castSucc_lt_succ)
          have hle_b : Q ≤ pull (s i.succ) := hle_a.trans hltS.le
          let Ia : Ideal (S ⧸ Q) := (pull (s i.castSucc)).map (Ideal.Quotient.mk Q)
          let Ib : Ideal (S ⧸ Q) := (pull (s i.succ)).map (Ideal.Quotient.mk Q)
          have := hpull_p (s i.castSucc); have := hpull_p (s i.succ)
          have : Ia.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rwa [Ideal.mk_ker])
          have : Ib.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rwa [Ideal.mk_ker])
          have hltQ : Ia < Ib := lt_of_le_of_ne (Ideal.map_mono hltS.le) fun heq => by
            rcases Set.not_subset.mp (fun h => hltS.not_ge h) with ⟨g, hgb, hga⟩
            have hmem_a : Ideal.Quotient.mk Q g ∈ Ia := heq.symm ▸ Ideal.mem_map_of_mem _ hgb
            rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem_a
              with ⟨g', hg'a, hgg'⟩
            have hsub := hle_a (Ideal.Quotient.eq.mp hgg'.symm)
            exact hga (by have := (pull (s i.castSucc)).add_mem hg'a hsub; rwa [add_sub_cancel] at this)
          exact lt_of_le_of_ne (Ideal.comap_mono hltQ.le) fun heq =>
            hltQ.ne (by
              exfalso
              rcases Set.not_subset.mp (fun h => hltQ.not_ge h) with ⟨y, hyb, hya⟩
              obtain ⟨P, hPmon, hPev⟩ := hφ_int y
              have hex : ∃ d : ℕ, ∃ g : Polynomial (MvPolynomial (Fin k) L),
                  g.Monic ∧ g.natDegree = d ∧
                  Polynomial.eval₂ φ.toRingHom y g ∈ Ia :=
                ⟨P.natDegree, P, hPmon, rfl, hPev.symm ▸ Ia.zero_mem⟩
              classical
              let d := Nat.find hex
              obtain ⟨g, hgmon, hgd, hgev⟩ := Nat.find_spec hex
              have hd_pos : 0 < d := by
                by_contra h0
                have hd0 : d = 0 := by omega
                rw [Polynomial.eq_one_of_monic_natDegree_zero hgmon (hgd.trans hd0),
                  Polynomial.eval₂_one] at hgev
                exact ‹Ia.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Ia hgev isUnit_one)
              have hc0_b : g.coeff 0 ∈ Ib.under (MvPolynomial (Fin k) L) := by
                change φ (g.coeff 0) ∈ Ib
                have hsp : Polynomial.eval₂ φ.toRingHom y g =
                    φ (g.coeff 0) + y * ∑ j ∈ Finset.range d, φ (g.coeff (j + 1)) * y ^ j := by
                  rw [Polynomial.eval₂_eq_sum_range, hgd, Finset.sum_range_succ', pow_zero, mul_one,
                    add_comm, Finset.mul_sum]
                  exact congrArg (φ (g.coeff 0) + ·)
                    (Finset.sum_congr rfl fun j _ => by
                      change φ (g.coeff (j + 1)) * y ^ (j + 1) = y * (φ (g.coeff (j + 1)) * y ^ j)
                      rw [pow_succ]; ring)
                have hmem : Polynomial.eval₂ φ.toRingHom y g ∈ Ib := hltQ.le hgev
                rw [hsp] at hmem
                have hy_in : y * ∑ j ∈ Finset.range d, φ (g.coeff (j + 1)) * y ^ j ∈ Ib :=
                  Ib.mul_mem_right _ hyb
                have hsub := Ib.sub_mem hmem hy_in
                rwa [add_sub_cancel_right] at hsub
              have hc0_a : φ (g.coeff 0) ∈ Ia := by
                change g.coeff 0 ∈ Ia.comap φ.toRingHom
                have hcb : g.coeff 0 ∈ Ib.comap φ.toRingHom := hc0_b
                have heq' : Ia.comap φ.toRingHom = Ib.comap φ.toRingHom := heq
                rw [heq']; exact hcb
              let g' : Polynomial (MvPolynomial (Fin k) L) :=
                ∑ j ∈ Finset.range d, Polynomial.monomial j (g.coeff (j + 1))
              have hg'_deg : g'.natDegree = d - 1 := by
                have hlc1 : g.coeff g.natDegree = 1 := hgmon.leadingCoeff
                rw [hgd] at hlc1
                apply le_antisymm
                · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
                  have := Finset.mem_range.mp hj
                  exact (Polynomial.natDegree_monomial_le (a := g.coeff (j + 1)) (m := j)).trans (by omega)
                · refine Polynomial.le_natDegree_of_ne_zero ?_
                  simp only [g', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
                  have hd_pos : 0 < d := by omega
                  rw [Finset.sum_eq_single (d - 1)
                    (fun b _ hb => if_neg hb)
                    (fun hnm => absurd (Finset.mem_range.mpr (Nat.sub_lt hd_pos Nat.one_pos)) hnm),
                    if_pos rfl, Nat.sub_add_cancel hd_pos, hlc1]
                  exact one_ne_zero
              have hg'_mon : g'.Monic := by
                rw [Polynomial.Monic, Polynomial.leadingCoeff, hg'_deg]
                simp only [g', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
                  Finset.sum_ite_eq', Finset.mem_range, show d - 1 < d by omega, ↓reduceIte,
                  show d - 1 + 1 = d by omega]
                have hlc1 : g.coeff g.natDegree = 1 := hgmon.leadingCoeff
                rwa [hgd] at hlc1
              have hg'_ev : y * Polynomial.eval₂ φ.toRingHom y g' ∈ Ia := by
                have hsp : Polynomial.eval₂ φ.toRingHom y g =
                    φ (g.coeff 0) + y * Polynomial.eval₂ φ.toRingHom y g' := by
                  rw [Polynomial.eval₂_eq_sum_range, hgd, Finset.sum_range_succ', pow_zero, mul_one,
                    add_comm]
                  congr 1
                  simp only [g', Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
                    Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
                have := Ia.sub_mem hgev hc0_a
                rwa [hsp, add_sub_cancel_left] at this
              have hg'_in : Polynomial.eval₂ φ.toRingHom y g' ∈ Ia :=
                (‹Ia.IsPrime›.mem_or_mem hg'_ev).resolve_left hya
              exact Nat.find_min hex (show d - 1 < d by omega) ⟨g', hg'_mon, hg'_deg, hg'_in⟩) }
    have hdimA : ringKrullDim (MvPolynomial (Fin k) L) = ((k : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_fin, zero_add]
    have : Nonempty (PrimeSpectrum (MvPolynomial (Fin k) L)) := ⟨sA ⟨0, Nat.zero_lt_succ _⟩⟩
    have hleA : ((s.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin k) L) := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun t : LTSeries _ => (t.length : ℕ∞)) sA)
    rw [hdimA] at hleA; exact WithBot.coe_le_coe.mp hleA
  · -- Lower bound: `φ : L[t_1..t_k] ↪ S ⧸ Q₀` is injective integral, `L[t_1..t_k]` is integrally
    -- closed, and `(Mx/Q₀) ∩ L[t_1..t_k] = ker (eval a)` contains a strict chain of length `k`,
    -- which lifts by Going-Down to a strict chain of length `k` inside `Mx/Q₀`, hence in `R`!
    have : Q₀.IsPrime := hQ₀m.1.1
    obtain ⟨φ, hφ_inj, hφ_int⟩ := hJ.2 Q₀ hQ₀m
    let A := MvPolynomial (Fin k) L
    let _ : Algebra A (S ⧸ Q₀) := φ.toRingHom.toAlgebra
    have : Algebra.IsIntegral A (S ⧸ Q₀) := ⟨hφ_int⟩
    have : FaithfulSMul A (S ⧸ Q₀) := (faithfulSMul_iff_algebraMap_injective A (S ⧸ Q₀)).mpr hφ_inj
    let evQ₀ : (S ⧸ Q₀) →ₐ[L] L :=
      Ideal.Quotient.liftₐ Q₀ (MvPolynomial.aeval x) fun g hg => hQ₀Mx hg
    let a : Fin k → L := fun i => evQ₀ (φ (MvPolynomial.X i))
    have hcomp_ev : evQ₀.comp φ = MvPolynomial.aeval a :=
      MvPolynomial.algHom_ext fun i => by simp [a]
    let MQ : Ideal (S ⧸ Q₀) := Mx.map (Ideal.Quotient.mk Q₀)
    have : MQ.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    have hMQ_under : MQ.under A = RingHom.ker (MvPolynomial.eval a) := by
      ext p; change φ p ∈ MQ ↔ MvPolynomial.eval a p = 0
      have hev : MvPolynomial.eval a p = evQ₀ (φ p) :=
        (AlgHom.congr_fun hcomp_ev p).symm
      rw [hev]
      rcases Ideal.Quotient.mk_surjective (φ p) with ⟨g, hg⟩
      rw [← hg]; change _ ↔ MvPolynomial.eval x g = 0
      constructor
      · intro hm
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm
          with ⟨g', hg', hgg'⟩
        have hsub : MvPolynomial.eval x (g - g') = 0 := hQ₀Mx (Ideal.Quotient.eq.mp hgg'.symm)
        have hg'0 : MvPolynomial.eval x g' = 0 := hg'
        rw [map_sub, hg'0, sub_zero] at hsub; exact hsub
      · intro hgx; exact Ideal.mem_map_of_mem _ hgx
    -- Strict prime chain `pA j = span {X i - C (a i) | i.1 < j}` (`0 ≤ j ≤ k`) in `A`!
    let pA : ℕ → Ideal A := fun j =>
      Ideal.span {f : A | ∃ i : Fin k, i.1 < j ∧ f = MvPolynomial.X i - MvPolynomial.C (a i)}
    have hpA_prime : ∀ j ≤ k, (pA j).IsPrime := fun j _ => by
      -- `pA j = ker (aeval (fun i => if i.1 < j then C (a i) else X i))` into the domain `A`!
      classical
      let πj : A →ₐ[L] A := MvPolynomial.aeval
        (fun i : Fin k => if i.1 < j then MvPolynomial.C (a i) else MvPolynomial.X i)
      suffices heq : pA j = RingHom.ker πj.toRingHom by
        rw [heq]; exact RingHom.ker_isPrime _
      apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨i, hij, rfl⟩
        change πj (MvPolynomial.X i - MvPolynomial.C (a i)) = 0
        rw [map_sub]
        have h1 : πj (MvPolynomial.X i) = MvPolynomial.C (a i) := by
          change MvPolynomial.aeval _ (MvPolynomial.X i) = _
          rw [MvPolynomial.aeval_X, if_pos hij]
        have h2 : πj (MvPolynomial.C (a i)) = MvPolynomial.C (a i) := by
          change MvPolynomial.aeval _ (MvPolynomial.C (a i)) = _
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [h1, h2, sub_self]
      · -- Shift variables `Y i = X i - C (a i)`: `p = πj p + (terms in pA j)`!
        intro p hp
        have hmod : ∀ q : A, q - πj q ∈ pA j := fun q =>
          MvPolynomial.induction_on (motive := fun q : A => q - πj q ∈ pA j) q
            (fun c => by
              have hc : πj (MvPolynomial.C c) = MvPolynomial.C c := by
                change MvPolynomial.aeval _ (MvPolynomial.C c) = _
                rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
              rw [hc, sub_self]; exact (pA j).zero_mem)
            (fun q₁ q₂ h₁ h₂ => by
              rw [map_add, show q₁ + q₂ - (πj q₁ + πj q₂) = (q₁ - πj q₁) + (q₂ - πj q₂) by ring]
              exact (pA j).add_mem h₁ h₂)
            (fun q i ih => by
              rw [map_mul]
              have hXi : MvPolynomial.X i - πj (MvPolynomial.X i) ∈ pA j := by
                have hX : πj (MvPolynomial.X i) =
                    if i.1 < j then MvPolynomial.C (a i) else MvPolynomial.X i :=
                  MvPolynomial.aeval_X _ i
                rw [hX]
                by_cases hij : i.1 < j
                · rw [if_pos hij]; exact Ideal.subset_span ⟨i, hij, rfl⟩
                · rw [if_neg hij, sub_self]; exact (pA j).zero_mem
              have : q * MvPolynomial.X i - πj q * πj (MvPolynomial.X i) =
                  (q - πj q) * MvPolynomial.X i + πj q * (MvPolynomial.X i - πj (MvPolynomial.X i)) := by ring
              rw [this]
              exact (pA j).add_mem ((pA j).mul_mem_right _ ih) ((pA j).mul_mem_left _ hXi))
        have h0 : πj p = 0 := hp
        simpa [h0] using hmod p
    have hpA_lt : ∀ j < k, pA j < pA (j + 1) := fun j hj => by
      refine lt_of_le_of_ne (Ideal.span_mono fun _ ⟨i, hi, hf⟩ => ⟨i, by omega, hf⟩) fun heq => ?_
      classical
      let i₀ : Fin k := ⟨j, hj⟩
      have hmem : MvPolynomial.X i₀ - MvPolynomial.C (a i₀) ∈ pA j :=
        heq.symm ▸ Ideal.subset_span ⟨i₀, by simp [i₀], rfl⟩
      let evj : A →+* L := MvPolynomial.eval (fun i : Fin k => if i = i₀ then a i₀ + 1 else a i)
      have hzero : ∀ g ∈ pA j, evj g = 0 := fun g hg =>
        Submodule.span_induction
          (by rintro _ ⟨i, hi, rfl⟩
              have hne : i ≠ i₀ := fun h => by subst h; simp [i₀] at hi
              change MvPolynomial.eval _ (MvPolynomial.X i - MvPolynomial.C (a i)) = 0
              rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, if_neg hne, sub_self])
          (map_zero evj)
          (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          (fun r _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero])
          hg
      have h0 := hzero _ hmem
      change MvPolynomial.eval _ (MvPolynomial.X i₀ - MvPolynomial.C (a i₀)) = 0 at h0
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, if_pos rfl,
        add_sub_cancel_left] at h0
      exact one_ne_zero h0
    have hpA_top : pA k = MQ.under A := by
      rw [hMQ_under]; apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨i, _, rfl⟩
        change MvPolynomial.eval a _ = 0; simp
      · intro p hp
        have hmod : ∀ q : A, q - MvPolynomial.C (MvPolynomial.eval a q) ∈ pA k := fun q =>
          MvPolynomial.induction_on (motive := fun q : A => q - MvPolynomial.C (MvPolynomial.eval a q) ∈ pA k) q
            (fun c => by rw [MvPolynomial.eval_C, sub_self]; exact (pA k).zero_mem)
            (fun q₁ q₂ h₁ h₂ => by
              rw [map_add, map_add, show q₁ + q₂ - (MvPolynomial.C (MvPolynomial.eval a q₁) +
                MvPolynomial.C (MvPolynomial.eval a q₂)) =
                (q₁ - MvPolynomial.C (MvPolynomial.eval a q₁)) +
                (q₂ - MvPolynomial.C (MvPolynomial.eval a q₂)) by ring]
              exact (pA k).add_mem h₁ h₂)
            (fun q i ih => by
              have hXi : MvPolynomial.X i - MvPolynomial.C (a i) ∈ pA k :=
                Ideal.subset_span ⟨i, i.2, rfl⟩
              rw [map_mul, MvPolynomial.eval_X, map_mul]
              have : q * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a q) * MvPolynomial.C (a i) =
                  (q - MvPolynomial.C (MvPolynomial.eval a q)) * MvPolynomial.X i +
                  MvPolynomial.C (MvPolynomial.eval a q) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by ring
              rw [this]
              exact (pA k).add_mem ((pA k).mul_mem_right _ ih) ((pA k).mul_mem_left _ hXi))
        have h0 : MvPolynomial.eval a p = 0 := hp
        simpa [h0] using hmod p
    -- Lift `pA k > pA (k - 1) > ... > pA 0` to `MQ = qQ 0 > qQ 1 > ... > qQ k` by Going-Down!
    have hgd : ∀ m ≤ k, ∃ chain : Fin (m + 1) → Ideal (S ⧸ Q₀),
        chain 0 = MQ ∧
        (∀ i : Fin (m + 1), (chain i).IsPrime ∧ (chain i).under A = pA (k - i.1)) ∧
        (∀ i : Fin m, chain i.succ < chain i.castSucc) := by
      intro m; induction m with
      | zero =>
        intro _
        exact ⟨fun _ => MQ, rfl, fun i => by
          have hi : i.1 = 0 := by omega
          exact ⟨inferInstance, by rw [hi, Nat.sub_zero, hpA_top]⟩, fun i => Fin.elim0 i⟩
      | succ m ih =>
        intro hmk
        obtain ⟨ch, hch0, hchp, hchlt⟩ := ih (by omega)
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have : (ch last).IsPrime := (hchp last).1
        have : (ch last).LiesOver (pA (k - m)) := ⟨(hchp last).2.symm⟩
        have : (pA (k - m)).IsPrime := hpA_prime _ (by omega)
        have : (pA (k - (m + 1))).IsPrime := hpA_prime _ (by omega)
        have : Algebra.HasGoingDown A (S ⧸ Q₀) := inferInstance
        have hltA : pA (k - (m + 1)) < pA (k - m) := by
          rw [show k - m = (k - (m + 1)) + 1 by omega]; exact hpA_lt _ (by omega)
        obtain ⟨Qnext, hQlt, hQp, hQover⟩ :=
          Ideal.exists_ideal_lt_liesOver_of_lt (ch last) hltA
        refine ⟨Fin.snoc ch Qnext, by simp [Fin.snoc, hch0], fun i => ?_, fun i => ?_⟩
        · refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Fin.val_last]; exact ⟨hQp, hQover.1.symm⟩
          · intro j; simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hchp j
        · refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
            exact hQlt
          · intro j
            rw [show j.castSucc.succ = j.succ.castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hchlt j
    obtain ⟨ch, hch0, hchp, hchlt⟩ := hgd k le_rfl
    -- Reverse `ch` and push to `R = Localization.AtPrime Px`!
    let toB : Ideal (S ⧸ Q₀) → Ideal B := fun I =>
      (I.comap (Ideal.Quotient.mk Q₀)).map (Ideal.Quotient.mk J)
    have htoB_spec : ∀ i : Fin (k + 1),
        (toB (ch i)).IsPrime ∧ toB (ch i) ≤ Px := fun i => by
      have := (hchp i).1
      have : ((ch i).comap (Ideal.Quotient.mk Q₀)).IsPrime := Ideal.IsPrime.comap _
      have hJle : J ≤ (ch i).comap (Ideal.Quotient.mk Q₀) := fun g hg => by
        change Ideal.Quotient.mk Q₀ g ∈ ch i
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hQ₀m.1.2 hg)]; exact (ch i).zero_mem
      have hle_MQ : ch i ≤ MQ := by
        rw [← hch0]
        have hanti : ∀ a b : Fin (k + 1), a.1 ≤ b.1 → ch b ≤ ch a := by
          intro a b hab
          have hstep : ∀ d (u : ℕ) (hu : u + d < k + 1),
              ch ⟨u + d, hu⟩ ≤ ch ⟨u, by omega⟩ := by
            intro d; induction d with
            | zero => intro _ _; exact le_rfl
            | succ d ihd =>
              intro u hu
              exact (hchlt ⟨u + d, by omega⟩).le.trans (ihd u (by omega))
          have := hstep (b.1 - a.1) a.1 (by omega)
          have heq_ab : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le hab
          have hu_lt : a.1 + (b.1 - a.1) < k + 1 := heq_ab.symm ▸ b.2
          have h1 := hstep (b.1 - a.1) a.1 hu_lt
          have hfe : (⟨a.1 + (b.1 - a.1), hu_lt⟩ : Fin (k + 1)) = b := Fin.ext heq_ab
          rwa [hfe] at h1
        exact hanti 0 i (Nat.zero_le _)
      have hle_Mx : (ch i).comap (Ideal.Quotient.mk Q₀) ≤ Mx := fun g hg => by
        rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hle_MQ hg)
          with ⟨g', hg', hgg'⟩
        have hsub : MvPolynomial.eval x (g - g') = 0 := hQ₀Mx (Ideal.Quotient.eq.mp hgg'.symm)
        have hg'0 : MvPolynomial.eval x g' = 0 := hg'
        change MvPolynomial.eval x g = 0; rw [map_sub, hg'0, sub_zero] at hsub; exact hsub
      exact ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]),
        Ideal.map_mono hle_Mx⟩
    let toR : Fin (k + 1) → PrimeSpectrum R := fun i =>
      let idx : Fin (k + 1) := i.rev
      have hsp := htoB_spec idx
      have hdisj : Disjoint (Px.primeCompl : Set B) (toB (ch idx) : Set B) :=
        Set.disjoint_left.mpr fun _ (hs : _ ∉ Px) hb => hs (hsp.2 hb)
      ⟨(toB (ch idx)).map (algebraMap B R),
        IsLocalization.isPrime_of_isPrime_disjoint _ R _ hsp.1 hdisj⟩
    let sR : LTSeries (PrimeSpectrum R) :=
      { length := k
        toFun := toR
        step := fun i => by
          have hrev_lt : ch i.castSucc.rev < ch i.succ.rev := by
            have h1 : i.castSucc.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).succ :=
              Fin.ext (by simp [Fin.rev]; omega)
            have h2 : i.succ.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).castSucc :=
              Fin.ext (by simp [Fin.rev]; omega)
            rw [h1, h2]; exact hchlt _
          have hltB : toB (ch i.castSucc.rev) < toB (ch i.succ.rev) :=
            lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hrev_lt.le)) fun heq => by
              rcases Set.not_subset.mp (fun h => hrev_lt.not_ge h) with ⟨q, hq2, hq1⟩
              rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
              have hm : Ideal.Quotient.mk J g ∈ toB (ch i.castSucc.rev) :=
                heq.symm ▸ Ideal.mem_map_of_mem _ hq2
              rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm
                with ⟨g', hg'1, hgg'⟩
              have hsub : Ideal.Quotient.mk Q₀ (g - g') = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr (hQ₀m.1.2 (Ideal.Quotient.eq.mp hgg'.symm))
              have hgg'Q : Ideal.Quotient.mk Q₀ g = Ideal.Quotient.mk Q₀ g' :=
                sub_eq_zero.mp (by rwa [← map_sub])
              exact hq1 (hgg'Q ▸ hg'1)
          refine lt_of_le_of_ne (Ideal.map_mono hltB.le) fun heq => hltB.ne ?_
          have h1 := htoB_spec i.castSucc.rev; have h2 := htoB_spec i.succ.rev
          have hd1 : Disjoint (Px.primeCompl : Set B) (toB (ch i.castSucc.rev) : Set B) :=
            Set.disjoint_left.mpr fun _ (hs : _ ∉ Px) hb => hs (h1.2 hb)
          have hd2 : Disjoint (Px.primeCompl : Set B) (toB (ch i.succ.rev) : Set B) :=
            Set.disjoint_left.mpr fun _ (hs : _ ∉ Px) hb => hs (h2.2 hb)
          have hc := congrArg (Ideal.under B) heq
          rwa [IsLocalization.under_map_of_isPrime_disjoint _ R h1.1 hd1,
            IsLocalization.under_map_of_isPrime_disjoint _ R h2.1 hd2] at hc }
    have : Nonempty (PrimeSpectrum R) := ⟨toR 0⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun t : LTSeries _ => (t.length : ℕ∞)) sR)

/-- If `I ≤ J ≤ M` are ideals in a commutative ring `S` with `M` prime, and `w ∉ M` satisfies
`w * g ∈ I` for every `g ∈ J`, then `(S ⧸ I)_{M/I} ≃+* (S ⧸ J)_{M/J}`. -/
noncomputable def quotAtPrimeEquivOfAnn {S : Type*} [CommRing S]
    (I J M : Ideal S) [M.IsPrime]
    [(Ideal.map (Ideal.Quotient.mk I) M).IsPrime]
    [(Ideal.map (Ideal.Quotient.mk J) M).IsPrime]
    (hIJ : I ≤ J) (hJM : J ≤ M)
    {w : S} (hwM : w ∉ M) (hw_ann : ∀ g ∈ J, w * g ∈ I) :
    Localization.AtPrime (Ideal.map (Ideal.Quotient.mk I) M) ≃+*
      Localization.AtPrime (Ideal.map (Ideal.Quotient.mk J) M) := by
  have hIM : I ≤ M := hIJ.trans hJM
  let PI : Ideal (S ⧸ I) := Ideal.map (Ideal.Quotient.mk I) M
  let PJ : Ideal (S ⧸ J) := Ideal.map (Ideal.Quotient.mk J) M
  have hmem_iff : ∀ {K : Ideal S} (hKM : K ≤ M) (g : S),
      Ideal.Quotient.mk K g ∈ Ideal.map (Ideal.Quotient.mk K) M ↔ g ∈ M := fun hKM g => by
    refine ⟨fun hm => ?_, fun hg => Ideal.mem_map_of_mem _ hg⟩
    rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm with ⟨m, hm, he⟩
    have hsub : g - m ∈ M := hKM (Ideal.Quotient.eq.mp he.symm)
    simpa using M.add_mem hsub hm
  let π : (S ⧸ I) →+* (S ⧸ J) := Ideal.Quotient.factor hIJ
  let fwd : Localization.AtPrime PI →+* Localization.AtPrime PJ :=
    IsLocalization.lift (M := PI.primeCompl)
      (g := (algebraMap (S ⧸ J) (Localization.AtPrime PJ)).comp π) fun s => by
        rcases Ideal.Quotient.mk_surjective s.1 with ⟨g, hg⟩
        have hgM : g ∉ M := fun hm => s.2 (hg ▸ (hmem_iff hIM g).mpr hm)
        rw [← hg]
        exact IsLocalization.map_units (Localization.AtPrime PJ)
          (⟨Ideal.Quotient.mk J g, fun hm => hgM ((hmem_iff hJM g).mp hm)⟩ : PJ.primeCompl)
  let wI : PI.primeCompl := ⟨Ideal.Quotient.mk I w, fun hm => hwM ((hmem_iff hIM w).mp hm)⟩
  let toLocI : (S ⧸ J) →+* Localization.AtPrime PI :=
    Ideal.Quotient.lift J
      ((algebraMap (S ⧸ I) (Localization.AtPrime PI)).comp (Ideal.Quotient.mk I))
      fun g hg => by
        refine (IsLocalization.map_units (Localization.AtPrime PI) wI).mul_left_cancel ?_
        change algebraMap (S ⧸ I) (Localization.AtPrime PI) wI.1 *
          algebraMap (S ⧸ I) (Localization.AtPrime PI) (Ideal.Quotient.mk I g) = _ * 0
        rw [mul_zero, ← map_mul]
        have h0 : wI.1 * Ideal.Quotient.mk I g = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (hw_ann g hg)
        rw [h0, map_zero]
  let bwd : Localization.AtPrime PJ →+* Localization.AtPrime PI :=
    IsLocalization.lift (M := PJ.primeCompl) (g := toLocI) fun s => by
      rcases Ideal.Quotient.mk_surjective s.1 with ⟨g, hg⟩
      have hgM : g ∉ M := fun hm => s.2 (hg ▸ (hmem_iff hJM g).mpr hm)
      rw [← hg]
      exact IsLocalization.map_units (Localization.AtPrime PI)
        (⟨Ideal.Quotient.mk I g, fun hm => hgM ((hmem_iff hIM g).mp hm)⟩ : PI.primeCompl)
  refine RingEquiv.ofRingHom fwd bwd
    (IsLocalization.ringHom_ext PJ.primeCompl (RingHom.ext fun q => ?_))
    (IsLocalization.ringHom_ext PI.primeCompl (RingHom.ext fun q => ?_))
  · rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
    dsimp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsLocalization.lift_eq (M := PJ.primeCompl)]
    change fwd (algebraMap (S ⧸ I) (Localization.AtPrime PI) (Ideal.Quotient.mk I g)) = _
    rw [IsLocalization.lift_eq (M := PI.primeCompl)]; rfl
  · rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
    dsimp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsLocalization.lift_eq (M := PI.primeCompl)]
    change bwd (algebraMap (S ⧸ J) (Localization.AtPrime PJ) (Ideal.Quotient.mk J g)) = _
    rw [IsLocalization.lift_eq (M := PJ.primeCompl)]; rfl

/-- **Full Equidimensional-Radical Jacobian Characterization of `singularLocus V`**:
Suppose `V ⊆ ℚ̄^n` is decomposed as `V = ⋃_{β : Fin t} Z(h β)` where each ideal
`J β = span (range (h β))` is Noether-equidimensional of dimension `k β ≤ n` and no minimal prime
of `J β` contains `J γ` for `γ ≠ β`. Then `x ∈ singularLocus V` iff either `x ∈ Z(h β) ∩ Z(h γ)`
for some `β ≠ γ`, or `x ∈ Z(h β)` and all `(n - k β) × (n - k β)` minors of the Jacobian matrix
`(∂_{x_j} (h β i)(x))` vanish! -/
theorem singularLocus_eq_of_equidim_decomp {n t : ℕ}
    (V : Set (Fin n → Qbar)) (u : Fin t → ℕ)
    (h : ∀ β : Fin t, Fin (u β) → MvPolynomial (Fin n) Qbar)
    (k : Fin t → ℕ) (hkn : ∀ β, k β ≤ n)
    (hV : V = {x | ∃ β : Fin t, ∀ i : Fin (u β), MvPolynomial.eval x (h β i) = 0})
    (heq : ∀ β : Fin t, IsNoetherEquidim (Ideal.span (Set.range (h β))) (k β))
    (hnc : ∀ (β γ : Fin t), β ≠ γ →
      ∀ Q ∈ (Ideal.span (Set.range (h β))).minimalPrimes,
        ¬ (Ideal.span (Set.range (h γ)) ≤ Q)) :
    singularLocus V =
      {x | (∃ (β γ : Fin t), β ≠ γ ∧
              (∀ i, MvPolynomial.eval x (h β i) = 0) ∧
              (∀ i, MvPolynomial.eval x (h γ i) = 0)) ∨
           (∃ β : Fin t, (∀ i, MvPolynomial.eval x (h β i) = 0) ∧
              ∀ (r : Fin (n - k β) → Fin (u β)) (s : Fin (n - k β) → Fin n),
                (Matrix.of (fun a b =>
                  MvPolynomial.eval x (MvPolynomial.pderiv (s b) (h β (r a))))).det = 0)} := by
  classical
  let S := MvPolynomial (Fin n) Qbar
  let J : Fin t → Ideal S := fun β => Ideal.span (Set.range (h β))
  -- By Hilbert's Nullstellensatz, `vanishingIdeal V = ⨅ β, J β`!
  have hIV : vanishingIdeal V = ⨅ β : Fin t, J β := by
    apply le_antisymm
    · rw [vanishingIdeal, Ideal.span_le]; intro g hg
      refine Ideal.mem_iInf.mpr fun β => ?_
      have hJβ_zero : ∀ x : Fin n → Qbar, (∀ p ∈ J β, MvPolynomial.eval x p = 0) →
          MvPolynomial.eval x g = 0 := fun x hx =>
        hg x (by rw [hV]; exact ⟨β, fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)⟩)
      -- Hilbert's Nullstellensatz: `g ∈ (J β).radical = J β`!
      have hrad : g ∈ (J β).radical := by
        have hns := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := Qbar) (K := Qbar) (J β)
        rw [← hns]
        exact fun x hx => hJβ_zero x fun p hp => hx p hp
      exact (heq β).1 hrad
    · intro g hg
      refine Ideal.subset_span fun x hx => ?_
      rw [hV] at hx; rcases hx with ⟨β, hxβ⟩
      have hgβ : g ∈ J β := (Ideal.mem_iInf.mp hg) β
      exact Submodule.span_induction
        (by rintro _ ⟨i, rfl⟩; exact hxβ i)
        (map_zero _)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero])
        hgβ
  ext x
  let Mx : Ideal S := RingHom.ker (MvPolynomial.eval x)
  have hMx_p : Mx.IsPrime := RingHom.ker_isPrime _
  have hJ_le_iff : ∀ β, J β ≤ Mx ↔ ∀ i, MvPolynomial.eval x (h β i) = 0 := fun β =>
    ⟨fun hl i => hl (Ideal.subset_span ⟨i, rfl⟩),
     fun hi => Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hi i)⟩
  have hPx_prime : x ∈ V → (pointIdeal V x).IsPrime := fun hxV =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]; exact Ideal.span_le.mpr fun g hg => hg x hxV)
  constructor
  · rintro ⟨hxV, hnsing⟩
    have hPxp := hPx_prime hxV
    have hnot_reg : ¬ OMA.S_mo_178860.IsRegularLocalRing (Localization.AtPrime (pointIdeal V x)) := hnsing hPxp
    have hxV' := hxV; rw [hV] at hxV'; rcases hxV' with ⟨β, hxβ⟩
    by_cases hother : ∃ γ : Fin t, β ≠ γ ∧ ∀ i, MvPolynomial.eval x (h γ i) = 0
    · rcases hother with ⟨γ, hne, hxγ⟩
      exact Or.inl ⟨β, γ, hne, hxβ, hxγ⟩
    · push Not at hother
      right; refine ⟨β, hxβ, ?_⟩
      -- Local rings `(S ⧸ I(V))_{pointIdeal V x}` and `(S ⧸ J β)_{Pxβ}` are isomorphic!
      let Pxβ : Ideal (S ⧸ J β) := Ideal.map (Ideal.Quotient.mk (J β)) Mx
      have hPxβ_p : Pxβ.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact (hJ_le_iff β).mpr hxβ)
      choose iγ hiγ using fun γ : {γ : Fin t // β ≠ γ} => hother γ.1 γ.2
      let w : S := ∏ γ : {γ : Fin t // β ≠ γ}, h γ.1 (iγ γ)
      have hw_not_Mx : w ∉ Mx := fun hm => by
        change MvPolynomial.eval x w = 0 at hm
        rw [map_prod, Finset.prod_eq_zero_iff] at hm
        rcases hm with ⟨γ, _, h0⟩; exact hiγ γ h0
      have hw_ann : ∀ g ∈ J β, w * g ∈ vanishingIdeal V := fun g hg => by
        rw [hIV, Ideal.mem_iInf]; intro γ
        by_cases hβγ : β = γ
        · subst hβγ; exact (J β).mul_mem_left w hg
        · rcases Finset.dvd_prod_of_mem (fun c : {γ : Fin t // β ≠ γ} => h c.1 (iγ c))
              (Finset.mem_univ ⟨γ, hβγ⟩) with ⟨u, hu⟩
          have hw' : w = h γ (iγ ⟨γ, hβγ⟩) * u := hu
          rw [hw', mul_assoc]
          exact (J γ).mul_mem_right _ (Ideal.subset_span ⟨iγ ⟨γ, hβγ⟩, rfl⟩)
      have hIV_le_Jβ : vanishingIdeal V ≤ J β := fun g hg => by
        rw [hIV] at hg; exact Ideal.mem_iInf.mp hg β
      have hJβ_le_Mx : J β ≤ Mx := (hJ_le_iff β).mpr hxβ
      have _ : (Ideal.map (Ideal.Quotient.mk (vanishingIdeal V)) Mx).IsPrime := hPxp
      let eLoc : Localization.AtPrime (pointIdeal V x) ≃+* Localization.AtPrime Pxβ :=
        quotAtPrimeEquivOfAnn (vanishingIdeal V) (J β) Mx hIV_le_Jβ hJβ_le_Mx hw_not_Mx hw_ann
      have hnot_regβ : ¬ OMA.S_mo_178860.IsRegularLocalRing (Localization.AtPrime Pxβ) :=
        fun hr => hnot_reg ((isRegularLocalRing_iff_of_ringEquiv eLoc).mpr hr)
      have hnoethβ : IsNoetherianRing (Localization.AtPrime Pxβ) :=
        IsLocalization.isNoetherianRing Pxβ.primeCompl _ inferInstance
      have hdimβ := krullDim_atPrime_of_isNoetherEquidim (heq β) x ((hJ_le_iff β).mpr hxβ) hPxβ_p
      have hcotβ := cotangent_finrank_mvPoly_atPrime (h β) x hxβ hPxβ_p
      let A : Matrix (Fin (u β)) (Fin n) Qbar :=
        fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (h β i))
      have hlt_rank : Module.finrank Qbar (Submodule.span Qbar (Set.range A)) < n - k β := by
        by_contra hge; push Not at hge
        have hle_cot : (k β : WithBot ℕ∞) ≤
            ((n - Module.finrank Qbar (Submodule.span Qbar (Set.range A)) : ℕ) : WithBot ℕ∞) := by
          have hdc := dim_le_cotangent_finrank (Localization.AtPrime Pxβ)
          rwa [hdimβ, hcotβ] at hdc
        have hle_nat : k β ≤ n - Module.finrank Qbar (Submodule.span Qbar (Set.range A)) :=
          Nat.cast_le.mp (WithBot.coe_le_coe.mp hle_cot)
        have hknβ := hkn β
        have heq_cot : n - Module.finrank Qbar (Submodule.span Qbar (Set.range A)) = k β := by omega
        exact hnot_regβ ⟨hnoethβ, by rw [hcotβ, hdimβ]; exact_mod_cast heq_cot⟩
      exact (rowSpan_finrank_lt_iff_minors_zero A (n - k β)).mp hlt_rank
  · intro hcond
    rcases hcond with ⟨β, γ, hne, hxβ, hxγ⟩ | ⟨β, hxβ, hmin⟩
    · -- Two components `Z(J β)` and `Z(J γ)` meet at `x` => `𝒪_{V, x}` is NOT an integral domain!
      have hxV : x ∈ V := by rw [hV]; exact ⟨β, hxβ⟩
      refine ⟨hxV, fun hPxp hreg => ?_⟩
      have hdom : IsDomain (Localization.AtPrime (pointIdeal V x)) :=
        isDomain_of_isRegularLocalRing _ hreg rfl
      obtain ⟨Qβ, hQβm, hQβMx⟩ := Ideal.exists_minimalPrimes_le ((hJ_le_iff β).mpr hxβ)
      obtain ⟨Qγ, hQγm, hQγMx⟩ := Ideal.exists_minimalPrimes_le ((hJ_le_iff γ).mpr hxγ)
      -- Use primality of `P₀ = ker(S → Localization.AtPrime (pointIdeal V x))`!
      -- Even simpler: in `R := Localization.AtPrime (pointIdeal V x)`, `(0)` is prime (`IsDomain R`),
      -- so `P₀ := ker (S → CoordRing V → R)` is a PRIME ideal of `S` with `I(V) ≤ P₀ ≤ Mx`!
      -- Since `∏_α J α ≤ ⨅_α J α = I(V) ≤ P₀` and `P₀` is prime, `J α₀ ≤ P₀` for some `α₀`;
      -- on the other hand `P₀ ≤ Qβ` and `P₀ ≤ Qγ` (since `Qβ, Qγ ≤ Mx` contain `I(V)`)!
      let φS : S →+* Localization.AtPrime (pointIdeal V x) :=
        (algebraMap (CoordRing V) _).comp (Ideal.Quotient.mk (vanishingIdeal V))
      let P₀ : Ideal S := RingHom.ker φS
      have hP₀_p : P₀.IsPrime := RingHom.ker_isPrime φS
      have hP₀_le : ∀ {Q : Ideal S}, Q.IsPrime → vanishingIdeal V ≤ Q → Q ≤ Mx → P₀ ≤ Q := by
        intro Q hQp hIQ hQM g hg
        rcases (IsLocalization.eq_iff_exists (pointIdeal V x).primeCompl (Localization.AtPrime (pointIdeal V x))).mp
          (show algebraMap _ _ (Ideal.Quotient.mk (vanishingIdeal V) g) = algebraMap _ _ 0 by
            rw [map_zero]; exact hg) with ⟨s, hs⟩
        rcases Ideal.Quotient.mk_surjective s.1 with ⟨gs, hgs⟩
        rw [← hgs, mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hs
        have hgs_nQ : gs ∉ Q := fun hgsQ => s.2 (hgs ▸ Ideal.mem_map_of_mem _ (hQM hgsQ))
        exact (hQp.mem_or_mem (hIQ hs)).resolve_left hgs_nQ
      have hIV_le_Qβ : vanishingIdeal V ≤ Qβ :=
        hIV ▸ (iInf_le J β).trans hQβm.1.2
      have hIV_le_Qγ : vanishingIdeal V ≤ Qγ :=
        hIV ▸ (iInf_le J γ).trans hQγm.1.2
      have hP₀_Qβ : P₀ ≤ Qβ := hP₀_le hQβm.1.1 hIV_le_Qβ hQβMx
      have hP₀_Qγ : P₀ ≤ Qγ := hP₀_le hQγm.1.1 hIV_le_Qγ hQγMx
      -- Since `⨅ α, J α = I(V) ≤ P₀` and `P₀` is prime, `∃ α, J α ≤ P₀`!
      have hex_α : ∃ α : Fin t, J α ≤ P₀ := by
        by_contra hall; push Not at hall
        choose pα hpαJ hpαn using fun α : Fin t => Set.not_subset.mp (hall α)
        have hprod : ∏ α : Fin t, pα α ∈ vanishingIdeal V := by
          rw [hIV, Ideal.mem_iInf]; intro α
          rcases Finset.dvd_prod_of_mem pα (Finset.mem_univ α) with ⟨u, hu⟩
          rw [hu]; exact (J α).mul_mem_right _ (hpαJ α)
        have hprod_P₀ : ∏ α : Fin t, pα α ∈ P₀ := by
          change φS (∏ α : Fin t, pα α) = 0
          simp only [φS, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hprod, map_zero]
        obtain ⟨α, _, hα⟩ := hP₀_p.prod_mem_iff.mp hprod_P₀
        exact hpαn α hα
      rcases hex_α with ⟨α, hJα_P₀⟩
      by_cases hαβ : α = β
      · exact hnc γ β hne.symm Qγ hQγm ((hαβ ▸ hJα_P₀).trans hP₀_Qγ)
      · exact hnc β α (Ne.symm hαβ) Qβ hQβm (hJα_P₀.trans hP₀_Qβ)
    · -- Jacobian rank `< n - k β` at `x ∈ Z(J β)`!
      have hxV : x ∈ V := by rw [hV]; exact ⟨β, hxβ⟩
      refine ⟨hxV, fun hPxp hreg => ?_⟩
      by_cases hother : ∃ γ : Fin t, β ≠ γ ∧ ∀ i, MvPolynomial.eval x (h γ i) = 0
      · -- Same 2-component domain contradiction!
        rcases hother with ⟨γ, hne, hxγ⟩
        have hdom : IsDomain (Localization.AtPrime (pointIdeal V x)) :=
          isDomain_of_isRegularLocalRing _ hreg rfl
        obtain ⟨Qβ, hQβm, hQβMx⟩ := Ideal.exists_minimalPrimes_le ((hJ_le_iff β).mpr hxβ)
        obtain ⟨Qγ, hQγm, hQγMx⟩ := Ideal.exists_minimalPrimes_le ((hJ_le_iff γ).mpr hxγ)
        let φS : S →+* Localization.AtPrime (pointIdeal V x) :=
          (algebraMap (CoordRing V) _).comp (Ideal.Quotient.mk (vanishingIdeal V))
        let P₀ : Ideal S := RingHom.ker φS
        have hP₀_p : P₀.IsPrime := RingHom.ker_isPrime φS
        have hP₀_le : ∀ {Q : Ideal S}, Q.IsPrime → vanishingIdeal V ≤ Q → Q ≤ Mx → P₀ ≤ Q := by
          intro Q hQp hIQ hQM g hg
          rcases (IsLocalization.eq_iff_exists (pointIdeal V x).primeCompl (Localization.AtPrime (pointIdeal V x))).mp
            (show algebraMap _ _ (Ideal.Quotient.mk (vanishingIdeal V) g) = algebraMap _ _ 0 by
              rw [map_zero]; exact hg) with ⟨s, hs⟩
          rcases Ideal.Quotient.mk_surjective s.1 with ⟨gs, hgs⟩
          rw [← hgs, mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hs
          exact (hQp.mem_or_mem (hIQ hs)).resolve_left
            fun hgsQ => s.2 (hgs ▸ Ideal.mem_map_of_mem _ (hQM hgsQ))
        have hP₀_Qβ := hP₀_le hQβm.1.1 (hIV ▸ (iInf_le J β).trans hQβm.1.2) hQβMx
        have hP₀_Qγ := hP₀_le hQγm.1.1 (hIV ▸ (iInf_le J γ).trans hQγm.1.2) hQγMx
        have hex_α : ∃ α : Fin t, J α ≤ P₀ := by
          by_contra hall; push Not at hall
          choose pα hpαJ hpαn using fun α : Fin t => Set.not_subset.mp (hall α)
          have hprod : ∏ α : Fin t, pα α ∈ P₀ := by
            have hmem : ∏ α : Fin t, pα α ∈ vanishingIdeal V := by
              rw [hIV, Ideal.mem_iInf]; intro α
              rcases Finset.dvd_prod_of_mem pα (Finset.mem_univ α) with ⟨u, hu⟩
              rw [hu]; exact (J α).mul_mem_right _ (hpαJ α)
            change φS (∏ α : Fin t, pα α) = 0
            simp only [φS, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
          obtain ⟨α, _, hα⟩ := hP₀_p.prod_mem_iff.mp hprod
          exact hpαn α hα
        rcases hex_α with ⟨α, hJα_P₀⟩
        by_cases hαβ : α = β
        · exact hnc γ β hne.symm Qγ hQγm ((hαβ ▸ hJα_P₀).trans hP₀_Qγ)
        · exact hnc β α (Ne.symm hαβ) Qβ hQβm (hJα_P₀.trans hP₀_Qβ)
      · -- Unique component `β` through `x`: `𝒪_{V, x} ≃ (S ⧸ J β)_{Pxβ}`, so `cotangent > k β = dim`!
        push Not at hother
        let Pxβ : Ideal (S ⧸ J β) := Ideal.map (Ideal.Quotient.mk (J β)) Mx
        have hPxβ_p : Pxβ.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact (hJ_le_iff β).mpr hxβ)
        choose iγ hiγ using fun γ : {γ : Fin t // β ≠ γ} => hother γ.1 γ.2
        let w : S := ∏ γ : {γ : Fin t // β ≠ γ}, h γ.1 (iγ γ)
        have hw_not_Mx : w ∉ Mx := fun hm => by
          change MvPolynomial.eval x w = 0 at hm
          rw [map_prod, Finset.prod_eq_zero_iff] at hm
          rcases hm with ⟨γ, _, h0⟩; exact hiγ γ h0
        have hw_ann : ∀ g ∈ J β, w * g ∈ vanishingIdeal V := fun g hg => by
          rw [hIV, Ideal.mem_iInf]; intro γ
          by_cases hβγ : β = γ
          · subst hβγ; exact (J β).mul_mem_left w hg
          · rcases Finset.dvd_prod_of_mem (fun c : {γ : Fin t // β ≠ γ} => h c.1 (iγ c))
                (Finset.mem_univ ⟨γ, hβγ⟩) with ⟨u, hu⟩
            have hw' : w = h γ (iγ ⟨γ, hβγ⟩) * u := hu
            rw [hw', mul_assoc]
            exact (J γ).mul_mem_right _ (Ideal.subset_span ⟨iγ ⟨γ, hβγ⟩, rfl⟩)
        have hIV_le_Jβ : vanishingIdeal V ≤ J β := fun g hg => by
          rw [hIV] at hg; exact Ideal.mem_iInf.mp hg β
        have hJβ_le_Mx : J β ≤ Mx := (hJ_le_iff β).mpr hxβ
        have _ : (Ideal.map (Ideal.Quotient.mk (vanishingIdeal V)) Mx).IsPrime := hPx_prime hxV
        let eLoc : Localization.AtPrime (pointIdeal V x) ≃+* Localization.AtPrime Pxβ :=
          quotAtPrimeEquivOfAnn (vanishingIdeal V) (J β) Mx hIV_le_Jβ hJβ_le_Mx hw_not_Mx hw_ann
        have hregβ : OMA.S_mo_178860.IsRegularLocalRing (Localization.AtPrime Pxβ) :=
          (isRegularLocalRing_iff_of_ringEquiv
            (R₁ := Localization.AtPrime (pointIdeal V x))
            (R₂ := Localization.AtPrime Pxβ) eLoc).mp hreg
        have hdimβ := krullDim_atPrime_of_isNoetherEquidim (heq β) x ((hJ_le_iff β).mpr hxβ) hPxβ_p
        have hcotβ := cotangent_finrank_mvPoly_atPrime (h β) x hxβ hPxβ_p
        let A : Matrix (Fin (u β)) (Fin n) Qbar :=
          fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (h β i))
        have hlt_rk : Module.finrank Qbar (Submodule.span Qbar (Set.range A)) < n - k β :=
          (rowSpan_finrank_lt_iff_minors_zero A (n - k β)).mpr hmin
        have heq_nat : n - Module.finrank Qbar (Submodule.span Qbar (Set.range A)) = k β := by
          have := hregβ.2; rw [hcotβ, hdimβ] at this
          exact ENat.natCast_inj.mp (WithBot.coe_inj.mp this)
        have := hkn β; omega

/-! ### Part 3. Nagata Noether normalization, Grothendieck generic freeness, and spreading out -/

/-- Projection of `MvPolynomial (Fin (m + 1)) R` to a univariate polynomial in `X (Fin.last m)`
with coefficients in `MvPolynomial (Fin m) R`. -/
noncomputable def toLastPoly {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i)))

/-- Embedding of `MvPolynomial (Fin m) R` into `MvPolynomial (Fin (m + 1)) R` on the first `m`
variables. -/
noncomputable def initMvEmb {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename Fin.castSucc

/-- Inverse of `toLastPoly m`. -/
noncomputable def fromLastPoly {R : Type*} [CommRing R] (m : ℕ)
    (p : Polynomial (MvPolynomial (Fin m) R)) : MvPolynomial (Fin (m + 1)) R :=
  Polynomial.eval₂ (initMvEmb m).toRingHom (MvPolynomial.X (Fin.last m)) p

lemma fromLastPoly_toLastPoly {R : Type*} [CommRing R] (m : ℕ)
    (f : MvPolynomial (Fin (m + 1)) R) :
    fromLastPoly m (toLastPoly m f) = f := by
  let ψ : Polynomial (MvPolynomial (Fin m) R) →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    { Polynomial.eval₂RingHom (initMvEmb m).toRingHom (MvPolynomial.X (Fin.last m)) with
      commutes' := fun r => by simp [initMvEmb] }
  change (ψ.comp (toLastPoly m)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => ?_) f
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [ψ, toLastPoly, initMvEmb]
  · simp [ψ, toLastPoly, initMvEmb]

lemma toLastPoly_fromLastPoly {R : Type*} [CommRing R] (m : ℕ)
    (p : Polynomial (MvPolynomial (Fin m) R)) :
    toLastPoly m (fromLastPoly m p) = p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 =>
    simp only [fromLastPoly, Polynomial.eval₂_add, map_add]
    exact congrArg₂ (· + ·) h1 h2
  | monomial d g =>
    simp only [fromLastPoly, Polynomial.eval₂_monomial, map_mul, map_pow]
    have hg : toLastPoly m (initMvEmb m g) = Polynomial.C g := by
      change ((toLastPoly m).comp (initMvEmb m)) g =
        (Polynomial.CAlgHom.comp (AlgHom.id R _)) g
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) g
      simp [toLastPoly, initMvEmb]
    have hX : toLastPoly (R := R) m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
      simp [toLastPoly]
    change toLastPoly m (initMvEmb m g) * (toLastPoly m (MvPolynomial.X (Fin.last m))) ^ d = _
    rw [hg, hX, Polynomial.C_mul_X_pow_eq_monomial]

/-- Universal invertible polynomial coordinate change on `Fin n` defined over `ℤ`, hence
commuting with `MvPolynomial.map φ` for every ring homomorphism `φ : R →+* S`. -/
structure IntPolyAuto (n : ℕ) where
  fwd : Fin n → MvPolynomial (Fin n) ℤ
  bwd : Fin n → MvPolynomial (Fin n) ℤ
  bwd_fwd : ∀ i : Fin n, MvPolynomial.eval₂ MvPolynomial.C bwd (fwd i) = MvPolynomial.X i
  fwd_bwd : ∀ i : Fin n, MvPolynomial.eval₂ MvPolynomial.C fwd (bwd i) = MvPolynomial.X i

noncomputable def IntPolyAuto.fwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (σ.fwd i))

noncomputable def IntPolyAuto.bwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (σ.bwd i))

lemma intPoly_subst_map {n : ℕ} {R : Type*} [CommRing R]
    (τ : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => MvPolynomial.map (Int.castRingHom R) (τ i))
      (MvPolynomial.map (Int.castRingHom R) p) =
    MvPolynomial.map (Int.castRingHom R) (MvPolynomial.eval₂ MvPolynomial.C τ p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.map_C, MvPolynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h1 h2 =>
    simp only [map_add, MvPolynomial.eval₂_add, h1, h2]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.aeval_X, hp]

lemma IntPolyAuto.bwdHom_fwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin n) R) :
    σ.bwdHom R (σ.fwdHom R f) = f := by
  change ((σ.bwdHom R).comp (σ.fwdHom R)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply, AlgHom.id_apply, fwdHom, bwdHom, MvPolynomial.aeval_X]
  rw [intPoly_subst_map, σ.bwd_fwd, MvPolynomial.map_X]

lemma IntPolyAuto.fwdHom_bwdHom {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin n) R) :
    σ.fwdHom R (σ.bwdHom R f) = f := by
  change ((σ.fwdHom R).comp (σ.bwdHom R)) f = AlgHom.id R _ f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply, AlgHom.id_apply, fwdHom, bwdHom, MvPolynomial.aeval_X]
  rw [intPoly_subst_map, σ.fwd_bwd, MvPolynomial.map_X]

noncomputable def IntPolyAuto.equiv {n : ℕ} (σ : IntPolyAuto n) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (σ.fwdHom R) (σ.bwdHom R)
    (AlgHom.ext (σ.fwdHom_bwdHom R)) (AlgHom.ext (σ.bwdHom_fwdHom R))

lemma IntPolyAuto.fwdHom_map {n : ℕ} (σ : IntPolyAuto n) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (σ.fwdHom R f) = σ.fwdHom S (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [fwdHom, MvPolynomial.algebraMap_eq]
  | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.map_X, fwdHom, MvPolynomial.aeval_X] at hf ⊢
    rw [hf, MvPolynomial.map_map, Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]

lemma IntPolyAuto.bwdHom_map {n : ℕ} (σ : IntPolyAuto n) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (σ.bwdHom R f) = σ.bwdHom S (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [bwdHom, MvPolynomial.algebraMap_eq]
  | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.map_X, bwdHom, MvPolynomial.aeval_X] at hf ⊢
    rw [hf, MvPolynomial.map_map, Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]

noncomputable def IntPolyAuto.refl (n : ℕ) : IntPolyAuto n where
  fwd := MvPolynomial.X
  bwd := MvPolynomial.X
  bwd_fwd := fun i => by simp
  fwd_bwd := fun i => by simp

noncomputable def IntPolyAuto.trans {n : ℕ} (σ τ : IntPolyAuto n) : IntPolyAuto n where
  fwd := fun i => τ.fwdHom ℤ (σ.fwd i)
  bwd := fun i => σ.bwdHom ℤ (τ.bwd i)
  bwd_fwd := fun i => by
    have hcomp : ∀ p : MvPolynomial (Fin n) ℤ,
        MvPolynomial.eval₂ MvPolynomial.C (fun j => σ.bwdHom ℤ (τ.bwd j)) p =
          σ.bwdHom ℤ (τ.bwdHom ℤ p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C z =>
        rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      | add p₁ p₂ h1 h2 => simp only [MvPolynomial.eval₂_add, map_add, h1, h2]
      | mul_X p j hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp]
        congr 1
        have hX : τ.bwdHom ℤ (MvPolynomial.X j) = τ.bwd j := by
          change MvPolynomial.aeval _ (MvPolynomial.X j) = _
          rw [MvPolynomial.aeval_X, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, MvPolynomial.map_id]
        rw [hX]
    change MvPolynomial.eval₂ MvPolynomial.C (fun j => σ.bwdHom ℤ (τ.bwd j)) (τ.fwdHom ℤ (σ.fwd i)) = _
    have h1 : σ.bwdHom ℤ (σ.fwd i) = MvPolynomial.X i := by
      have := σ.bwdHom_fwdHom ℤ (MvPolynomial.X i)
      have hX : σ.fwdHom ℤ (MvPolynomial.X i) = σ.fwd i := by
        change MvPolynomial.aeval _ (MvPolynomial.X i) = _
        rw [MvPolynomial.aeval_X, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, MvPolynomial.map_id]
      rwa [hX] at this
    rw [hcomp, τ.bwdHom_fwdHom ℤ, h1]
  fwd_bwd := fun i => by
    have hcomp : ∀ p : MvPolynomial (Fin n) ℤ,
        MvPolynomial.eval₂ MvPolynomial.C (fun j => τ.fwdHom ℤ (σ.fwd j)) p =
          τ.fwdHom ℤ (σ.fwdHom ℤ p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C z =>
        rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      | add p₁ p₂ h1 h2 => simp only [MvPolynomial.eval₂_add, map_add, h1, h2]
      | mul_X p j hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp]
        congr 1
        have hX : σ.fwdHom ℤ (MvPolynomial.X j) = σ.fwd j := by
          change MvPolynomial.aeval _ (MvPolynomial.X j) = _
          rw [MvPolynomial.aeval_X, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, MvPolynomial.map_id]
        rw [hX]
    change MvPolynomial.eval₂ MvPolynomial.C (fun j => τ.fwdHom ℤ (σ.fwd j)) (σ.bwdHom ℤ (τ.bwd i)) = _
    have h1 : τ.fwdHom ℤ (τ.bwd i) = MvPolynomial.X i := by
      have := τ.fwdHom_bwdHom ℤ (MvPolynomial.X i)
      have hX : τ.bwdHom ℤ (MvPolynomial.X i) = τ.bwd i := by
        change MvPolynomial.aeval _ (MvPolynomial.X i) = _
        rw [MvPolynomial.aeval_X, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, MvPolynomial.map_id]
      rwa [hX] at this
    rw [hcomp, σ.fwdHom_bwdHom ℤ, h1]

lemma IntPolyAuto.trans_fwdHom {n : ℕ} (σ τ : IntPolyAuto n) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin n) R) :
    (σ.trans τ).fwdHom R f = τ.fwdHom R (σ.fwdHom R f) := by
  change (σ.trans τ).fwdHom R f = ((τ.fwdHom R).comp (σ.fwdHom R)) f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [trans, fwdHom, MvPolynomial.aeval_X, AlgHom.comp_apply]
  exact IntPolyAuto.fwdHom_map τ (Int.castRingHom R) (σ.fwd i)

noncomputable def IntPolyAuto.liftInit {m : ℕ} (σ : IntPolyAuto m) : IntPolyAuto (m + 1) where
  fwd := Fin.lastCases (MvPolynomial.X (Fin.last m)) (fun i => initMvEmb m (σ.fwd i))
  bwd := Fin.lastCases (MvPolynomial.X (Fin.last m)) (fun i => initMvEmb m (σ.bwd i))
  bwd_fwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp only [Fin.lastCases_castSucc]
    have h : ∀ p : MvPolynomial (Fin m) ℤ,
        MvPolynomial.eval₂ MvPolynomial.C
          (Fin.lastCases (MvPolynomial.X (Fin.last m)) (fun t => initMvEmb m (σ.bwd t)))
          (initMvEmb m p) =
        initMvEmb m (MvPolynomial.eval₂ MvPolynomial.C σ.bwd p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C z =>
        change MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.C z)) =
          MvPolynomial.rename Fin.castSucc (MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.C z))
        rw [MvPolynomial.rename_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.rename_C]
      | add p₁ p₂ h1 h2 => simp only [map_add, MvPolynomial.eval₂_add, h1, h2]
      | mul_X p t hp =>
        rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, map_mul, hp]
        congr 1
        change MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.X t)) = _
        rw [MvPolynomial.rename_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, Fin.lastCases_castSucc]
    rw [h, σ.bwd_fwd]; simp [initMvEmb]
  fwd_bwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp only [Fin.lastCases_castSucc]
    have h : ∀ p : MvPolynomial (Fin m) ℤ,
        MvPolynomial.eval₂ MvPolynomial.C
          (Fin.lastCases (MvPolynomial.X (Fin.last m)) (fun t => initMvEmb m (σ.fwd t)))
          (initMvEmb m p) =
        initMvEmb m (MvPolynomial.eval₂ MvPolynomial.C σ.fwd p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C z =>
        change MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.C z)) =
          MvPolynomial.rename Fin.castSucc (MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.C z))
        rw [MvPolynomial.rename_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.rename_C]
      | add p₁ p₂ h1 h2 => simp only [map_add, MvPolynomial.eval₂_add, h1, h2]
      | mul_X p t hp =>
        rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, map_mul, hp]
        congr 1
        change MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.X t)) = _
        rw [MvPolynomial.rename_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, Fin.lastCases_castSucc]
    rw [h, σ.fwd_bwd]; simp [initMvEmb]

lemma IntPolyAuto.liftInit_initMvEmb {m : ℕ} (σ : IntPolyAuto m) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin m) R) :
    σ.liftInit.fwdHom R (initMvEmb m f) = initMvEmb m (σ.fwdHom R f) := by
  change ((σ.liftInit.fwdHom R).comp (initMvEmb m)) f = ((initMvEmb m).comp (σ.fwdHom R)) f
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply, liftInit, fwdHom, initMvEmb, MvPolynomial.rename_X,
    MvPolynomial.aeval_X, Fin.lastCases_castSucc]
  exact MvPolynomial.map_rename (Int.castRingHom R) Fin.castSucc (σ.fwd i)

lemma IntPolyAuto.liftInit_last {m : ℕ} (σ : IntPolyAuto m) (R : Type*) [CommRing R] :
    σ.liftInit.fwdHom R (MvPolynomial.X (Fin.last m)) = MvPolynomial.X (Fin.last m) := by
  simp [liftInit, fwdHom]

/-- Nagata coordinate automorphism `X_i ↦ X_i + X_m^(D^(i+1))` (`i < m`), `X_m ↦ X_m`. -/
noncomputable def IntPolyAuto.nagata (m D : ℕ) : IntPolyAuto (m + 1) where
  fwd := Fin.lastCases (MvPolynomial.X (Fin.last m))
    (fun i => MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)))
  bwd := Fin.lastCases (MvPolynomial.X (Fin.last m))
    (fun i => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)))
  bwd_fwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow]
  fwd_bwd := fun j => by
    refine Fin.lastCases (by simp) (fun i => ?_) j
    simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow]

/-- Base-`D` uniqueness of Nagata weights. -/
lemma nagata_weight_inj {D : ℕ} :
    ∀ {k : ℕ} {a b : Fin k → ℕ}, (∀ i, a i < D) → (∀ i, b i < D) →
      (∑ i : Fin k, a i * D ^ i.1) = (∑ i : Fin k, b i * D ^ i.1) → a = b
  | 0, a, b, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, a, b, ha, hb, heq => by
    have hsplit : ∀ c : Fin (k + 1) → ℕ,
        (∑ i : Fin (k + 1), c i * D ^ i.1) =
          c 0 + D * ∑ j : Fin k, c j.succ * D ^ j.1 := fun c => by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      refine congrArg (c 0 + ·) (Finset.sum_congr rfl fun j _ => by ring)
    rw [hsplit a, hsplit b] at heq
    have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % D) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0),
        Nat.mod_eq_of_lt (hb 0)] at hm
      exact hm
    have hrest : (∑ j : Fin k, a j.succ * D ^ j.1) = ∑ j : Fin k, b j.succ * D ^ j.1 :=
      Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel (h0 ▸ heq))
    have htl := nagata_weight_inj (fun j => ha j.succ) (fun j => hb j.succ) hrest
    funext i
    refine Fin.cases h0 (fun j => congrFun htl j) i

/-- Nagata's normalization lemma over an arbitrary commutative ring `R`: for any nonzero
`f : MvPolynomial (Fin (m + 1)) R` and `D = f.totalDegree + 1`, the transformed polynomial
`toLastPoly m ((nagata m D).fwdHom R f)` has highest degree `E` with leading coefficient `C a₀`
where `a₀` is a nonzero `R`-coefficient of `f` (and all coefficients of degree `> E` vanish). -/
lemma nagata_toLastPoly_last (R : Type*) [CommRing R] (m D : ℕ) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X (Fin.last m))) =
      Polynomial.X := by
  have h1 : (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X (Fin.last m)) =
      MvPolynomial.X (Fin.last m) :=
    (MvPolynomial.aeval_X _ (Fin.last m)).trans (by
      change MvPolynomial.map _ (Fin.lastCases _ _ (Fin.last m)) = _
      rw [Fin.lastCases_last, MvPolynomial.map_X])
  rw [h1]; exact (MvPolynomial.aeval_X _ (Fin.last m)).trans Fin.lastCases_last

lemma nagata_toLastPoly_castSucc (R : Type*) [CommRing R] (m D : ℕ) (i : Fin m) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X i.castSucc)) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1)) := by
  have h1 : (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.X i.castSucc) =
      MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m) ^ (D ^ (i.1 + 1)) :=
    (MvPolynomial.aeval_X _ i.castSucc).trans (by
      change MvPolynomial.map _ (Fin.lastCases _ _ i.castSucc) = _
      rw [Fin.lastCases_castSucc, map_add, map_pow, MvPolynomial.map_X, MvPolynomial.map_X])
  rw [h1, map_add, map_pow]
  dsimp only [toLastPoly]
  rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc, MvPolynomial.aeval_X, Fin.lastCases_last]

lemma nagata_monomial_expand {R : Type*} [CommRing R] (m D : ℕ) (s : Fin (m + 1) →₀ ℕ) (c : R) :
    toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s c)) =
      Polynomial.C (MvPolynomial.C c) *
        (Polynomial.X ^ s (Fin.last m) *
          ∏ i : Fin m,
            (Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc) := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, map_mul]
  have hC : toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.C c)) =
      Polynomial.C (MvPolynomial.C c) := by
    rw [show (IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.C c) = MvPolynomial.C c from
      AlgHom.commutes _ c]
    exact AlgHom.commutes (toLastPoly m) c
  rw [hC]; refine congrArg (Polynomial.C (MvPolynomial.C c) * ·) ?_
  rw [Finsupp.prod, map_prod, map_prod,
    Finset.prod_subset (Finset.subset_univ s.support)
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj, pow_zero, map_one, map_one]),
    Fin.prod_univ_castSucc, mul_comm]
  simp only [map_pow, nagata_toLastPoly_last, nagata_toLastPoly_castSucc]

lemma nagata_leading_coeff {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) R} (hf : f ≠ 0) :
    ∃ (E : ℕ) (a₀ : R), a₀ ≠ 0 ∧
      (toLastPoly m ((IntPolyAuto.nagata m (f.totalDegree + 1)).fwdHom R f)).coeff E =
        MvPolynomial.C a₀ ∧
      ∀ j : ℕ, E < j →
        (toLastPoly m ((IntPolyAuto.nagata m (f.totalDegree + 1)).fwdHom R f)).coeff j = 0 := by
  classical
  let D : ℕ := f.totalDegree + 1
  let wt : (Fin (m + 1) →₀ ℕ) → ℕ := fun s =>
    s (Fin.last m) + ∑ i : Fin m, s i.castSucc * D ^ (i.1 + 1)
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨s₀, hs₀, hmax⟩ := f.support.exists_max_image wt hsupp
  have hwt_lt_of_ne : ∀ s ∈ f.support, s ≠ s₀ → wt s < wt s₀ := fun s hs hne => by
    refine lt_of_le_of_ne (hmax s hs) fun heq => hne ?_
    let vec : (Fin (m + 1) →₀ ℕ) → (Fin (m + 1) → ℕ) :=
      fun t => Fin.cases (t (Fin.last m)) (fun i => t i.castSucc)
    have hbd : ∀ t ∈ f.support, ∀ j : Fin (m + 1), vec t j < D := fun t ht j => by
      have htd : ∀ u : Fin (m + 1), t u ≤ f.totalDegree := fun u => by
        refine le_trans ?_ (MvPolynomial.le_totalDegree ht)
        by_cases hu : u ∈ t.support
        · exact Finset.single_le_sum (f := fun v => t v) (fun _ _ => Nat.zero_le _) hu
        · simp [Finsupp.notMem_support_iff.mp hu]
      refine Fin.cases ?_ (fun i => ?_) j
      · exact Nat.lt_succ_of_le (htd (Fin.last m))
      · exact Nat.lt_succ_of_le (htd i.castSucc)
    have hsum : ∀ t, (∑ j : Fin (m + 1), vec t j * D ^ j.1) = wt t := fun t => by
      rw [Fin.sum_univ_succ]
      simp [vec, wt]
    have hv := nagata_weight_inj (hbd s hs) (hbd s₀ hs₀) ((hsum s).trans (heq.trans (hsum s₀).symm))
    ext u
    refine Fin.lastCases ?_ (fun i => ?_) u
    · exact congrFun hv 0
    · exact congrFun hv i.succ
  -- Monomial term analysis: `(X^w + C g)^e` has `coeff (e * w) = 1` and `coeff j = 0` for `j > e * w`!
  have hpow_lead : ∀ (w e : ℕ) (g : MvPolynomial (Fin m) R), 0 < w →
      ((Polynomial.C g + Polynomial.X ^ w) ^ e).coeff (e * w) = 1 ∧
      ∀ j, e * w < j → ((Polynomial.C g + Polynomial.X ^ w) ^ e).coeff j = 0 := by
    intro w e g hw
    induction e with
    | zero =>
      refine ⟨by simp, fun j hj => ?_⟩
      simp only [pow_zero, Polynomial.coeff_one]
      exact if_neg (show j ≠ 0 by omega)
    | succ e ih =>
      have hmul_hi : ∀ (p : Polynomial (MvPolynomial (Fin m) R)) (N : ℕ),
          (∀ j, N < j → p.coeff j = 0) →
          (p * (Polynomial.C g + Polynomial.X ^ w)).coeff (N + w) = p.coeff N ∧
          ∀ j, N + w < j → (p * (Polynomial.C g + Polynomial.X ^ w)).coeff j = 0 := by
        intro p N hp
        simp only [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X_pow]
        refine ⟨?_, fun j hj => ?_⟩
        · rw [hp (N + w) (by omega), zero_mul, zero_add]
        · rw [hp j (by omega), zero_mul, zero_add]
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hle
          · exact hp (j - w) (by omega)
          · rfl
      have ⟨h1, h2⟩ := hmul_hi _ (e * w) ih.2
      rw [show (e + 1) * w = e * w + w by ring, pow_succ]
      exact ⟨h1.trans ih.1, h2⟩
  have hprod_lead : ∀ (l : List (Polynomial (MvPolynomial (Fin m) R) × ℕ)),
      (∀ q ∈ l, q.1.coeff q.2 = 1 ∧ ∀ j, q.2 < j → q.1.coeff j = 0) →
      (l.map Prod.fst).prod.coeff (l.map Prod.snd).sum = 1 ∧
      ∀ j, (l.map Prod.snd).sum < j → (l.map Prod.fst).prod.coeff j = 0 := by
    intro l
    induction l with
    | nil =>
      intro _; refine ⟨by simp, fun j hj => ?_⟩
      simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
      exact if_neg hj.ne'
    | cons hd tl ih =>
      intro hl
      have ⟨hh1, hh2⟩ := hl hd List.mem_cons_self
      have ⟨ht1, ht2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem hd hq))
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (hd.2, (tl.map Prod.snd).sum)]
        · rw [hh1, ht1, mul_one]
        · rintro ⟨u, v⟩ huv hne
          have huv' : u + v = hd.2 + (tl.map Prod.snd).sum := by simpa using huv
          by_cases hu : hd.2 < u
          · rw [hh2 u hu, zero_mul]
          · rw [ht2 v (by have : u ≠ hd.2 := fun h => hne (Prod.ext h (by omega)); omega), mul_zero]
        · intro hnm; exact absurd (by simp) hnm
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
        have huv' : u + v = j := by simpa using huv
        by_cases hu : hd.2 < u
        · rw [hh2 u hu, zero_mul]
        · rw [ht2 v (by omega), mul_zero]
  have hD_pos : 0 < D := Nat.succ_pos _
  have hmon_lead : ∀ s : Fin (m + 1) →₀ ℕ,
      let ps := toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s (f.coeff s)))
      ps.coeff (wt s) = MvPolynomial.C (f.coeff s) ∧
      ∀ j, wt s < j → ps.coeff j = 0 := by
    intro s
    have hexp := nagata_monomial_expand m D s (f.coeff s)
    let l : List (Polynomial (MvPolynomial (Fin m) R) × ℕ) :=
      (Polynomial.X ^ s (Fin.last m), s (Fin.last m)) ::
      (List.finRange m).map (fun i : Fin m =>
        ((Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc,
         s i.castSucc * D ^ (i.1 + 1)))
    have hl_prod : (l.map Prod.fst).prod =
        Polynomial.X ^ s (Fin.last m) *
          ∏ i : Fin m,
            (Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.1 + 1))) ^ s i.castSucc := by
      dsimp only [l]; rw [List.map_cons, List.prod_cons, List.map_map, Fin.prod_univ_def]; rfl
    have hl_sum : (l.map Prod.snd).sum = wt s := by
      dsimp only [l, wt]; rw [List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_def]; rfl
    have ⟨h1, h2⟩ := hprod_lead l (by
      intro q hq
      simp only [l, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨i, _, rfl⟩
      · exact ⟨by simp, fun j hj => by simp [Polynomial.coeff_X_pow, if_neg hj.ne.symm]⟩
      · exact hpow_lead _ _ _ (pow_pos hD_pos _))
    rw [hl_prod, hl_sum] at h1 h2
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hexp, Polynomial.coeff_C_mul, h1, mul_one]
    · rw [hexp, Polynomial.coeff_C_mul, h2 j hj, mul_zero]
  let P := toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R f)
  have hP_sum : P = ∑ s ∈ f.support,
      toLastPoly m ((IntPolyAuto.nagata m D).fwdHom R (MvPolynomial.monomial s (f.coeff s))) := by
    dsimp only [P]
    conv_lhs => rw [MvPolynomial.as_sum f]
    simp only [map_sum]
  refine ⟨wt s₀, f.coeff s₀, MvPolynomial.mem_support_iff.mp hs₀, ?_, fun j hj => ?_⟩
  · change P.coeff (wt s₀) = _; rw [hP_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single s₀]
    · exact (hmon_lead s₀).1
    · intro s hs hne; exact (hmon_lead s).2 (wt s₀) (hwt_lt_of_ne s hs hne)
    · intro hns; exact absurd hs₀ hns
  · change P.coeff j = 0; rw [hP_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun s hs =>
      (hmon_lead s).2 j (lt_of_le_of_lt (hmax s hs) hj)

/-- Embedding `MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin n) R` on the first `k ≤ n` variables. -/
noncomputable def firstMvEmb {R : Type*} [CommRing R] {k n : ℕ} (hk : k ≤ n) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.rename (Fin.castLE hk)

lemma firstMvEmb_map {R S : Type*} [CommRing R] [CommRing S] {k n : ℕ} (hk : k ≤ n)
    (φ : R →+* S) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.map φ (firstMvEmb hk p) = firstMvEmb hk (MvPolynomial.map φ p) :=
  MvPolynomial.map_rename φ (Fin.castLE hk) p

/-- Noether normalization for any proper prime ideal `𝔭 ⊆ K[X_0, ..., X_{n-1}]` via a universal
`ℤ`-automorphism `σ : IntPolyAuto n`. -/
lemma noether_norm_intAuto {K : Type*} [Field K] :
    ∀ {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin n) K)), 𝔭.IsPrime →
      ∃ (k : ℕ) (hk : k ≤ n) (σ : IntPolyAuto n)
        (M : Fin n → Polynomial (MvPolynomial (Fin k) K)),
        (∀ p : MvPolynomial (Fin k) K,
          firstMvEmb hk p ∈ Ideal.map (σ.fwdHom K).toRingHom 𝔭 → p = 0) ∧
        (∀ j : Fin n, (M j).Monic ∧
          Polynomial.eval₂ (firstMvEmb hk).toRingHom (MvPolynomial.X j) (M j) ∈
            Ideal.map (σ.fwdHom K).toRingHom 𝔭)
  | 0, 𝔭, h𝔭 => by
    refine ⟨0, le_rfl, IntPolyAuto.refl 0, fun j => Fin.elim0 j, fun p hp => ?_,
      fun j => Fin.elim0 j⟩
    have hmap : Ideal.map ((IntPolyAuto.refl 0).fwdHom K).toRingHom 𝔭 = 𝔭 := by
      have hid : ((IntPolyAuto.refl 0).fwdHom K).toRingHom = RingHom.id _ :=
        RingHom.ext fun f => by
          change (IntPolyAuto.refl 0).fwdHom K f = AlgHom.id K _ f
          exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => Fin.elim0 i) f
      rw [hid, Ideal.map_id]
    have hfst : firstMvEmb (le_rfl : 0 ≤ 0) p = p := by
      change (firstMvEmb le_rfl) p = AlgHom.id K _ p
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => Fin.elim0 i) p
    rw [hmap, hfst] at hp
    have hpC : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      ext s; rw [Subsingleton.elim s 0, MvPolynomial.coeff_C, if_pos rfl]
    rw [hpC] at hp ⊢
    by_contra hc
    have hc0 : MvPolynomial.coeff 0 p ≠ 0 := fun h => hc (by simp [h])
    exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hp
      (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (MvPolynomial.coeff 0 p)⁻¹,
        by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, map_one]⟩))
  | m + 1, 𝔭, h𝔭 => by
    by_cases hbot : 𝔭 = ⊥
    · subst hbot
      refine ⟨m + 1, le_rfl, IntPolyAuto.refl (m + 1),
        fun j => Polynomial.X - Polynomial.C (MvPolynomial.X j), fun p hp => ?_, fun j => ?_⟩
      · rw [Ideal.map_bot, Ideal.mem_bot] at hp
        have hfst : firstMvEmb (le_rfl : m + 1 ≤ m + 1) p = p := by
          simp [firstMvEmb, Fin.castLE_rfl]
        rwa [hfst] at hp
      · refine ⟨Polynomial.monic_X_sub_C _, ?_⟩
        simp [firstMvEmb, Fin.castLE_rfl]
    · obtain ⟨f, hf𝔭, hf0⟩ : ∃ f ∈ 𝔭, f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (le_antisymm (fun g hg => hall g hg) zero_le)
      let σ₁ := IntPolyAuto.nagata m (f.totalDegree + 1)
      obtain ⟨E, a₀, ha₀, hlead, hhi⟩ := nagata_leading_coeff hf0
      let 𝔭₁ : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.map (σ₁.fwdHom K).toRingHom 𝔭
      have h𝔭₁ : 𝔭₁.IsPrime :=
        Ideal.map_isPrime_of_equiv (σ₁.equiv K).toRingEquiv
      let g₁ : Polynomial (MvPolynomial (Fin m) K) :=
        Polynomial.C (MvPolynomial.C a₀⁻¹) * toLastPoly m (σ₁.fwdHom K f)
      have hg₁_mon : g₁.Monic := by
        have hce : g₁.coeff E = 1 := by
          dsimp only [g₁]
          rw [Polynomial.coeff_C_mul, hlead, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha₀, map_one]
        have hgt : ∀ j, E < j → g₁.coeff j = 0 := fun j hj => by
          dsimp only [g₁]
          rw [Polynomial.coeff_C_mul, hhi j hj, mul_zero]
        have hdeg : g₁.natDegree = E :=
          le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
            (Polynomial.le_natDegree_of_ne_zero (by rw [hce]; exact one_ne_zero))
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hce]
      have hg₁_mem : fromLastPoly m g₁ ∈ 𝔭₁ := by
        have hmul : fromLastPoly m g₁ =
            initMvEmb m (MvPolynomial.C a₀⁻¹) * fromLastPoly m (toLastPoly m (σ₁.fwdHom K f)) := by
          dsimp only [g₁, fromLastPoly]; rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]; rfl
        rw [hmul, fromLastPoly_toLastPoly]
        exact 𝔭₁.mul_mem_left _ (Ideal.mem_map_of_mem _ hf𝔭)
      let 𝔭₀ : Ideal (MvPolynomial (Fin m) K) := Ideal.comap (initMvEmb m).toRingHom 𝔭₁
      have h𝔭₀ : 𝔭₀.IsPrime := Ideal.IsPrime.comap (initMvEmb m).toRingHom
      obtain ⟨k, hkm, σ₀, M₀, hdisj₀, hmon₀⟩ := noether_norm_intAuto 𝔭₀ h𝔭₀
      let hk : k ≤ m + 1 := Nat.le_succ_of_le hkm
      let σ : IntPolyAuto (m + 1) := σ₁.trans σ₀.liftInit
      let 𝔭' : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.map (σ.fwdHom K).toRingHom 𝔭
      have h𝔭'_eq : 𝔭' = Ideal.map (σ₀.liftInit.fwdHom K).toRingHom 𝔭₁ := by
        ext h; simp only [𝔭', 𝔭₁, Ideal.map_map]; exact Iff.of_eq (congrArg (h ∈ Ideal.map · 𝔭) (RingHom.ext fun u => σ₁.trans_fwdHom σ₀.liftInit K u))
      have hfirst_eq : ∀ p : MvPolynomial (Fin k) K,
          initMvEmb m (firstMvEmb hkm p) = firstMvEmb hk p := fun p => by
        simp only [initMvEmb, firstMvEmb, MvPolynomial.rename_rename]; rfl
      have hinit_mem : ∀ q : MvPolynomial (Fin m) K,
          q ∈ Ideal.map (σ₀.fwdHom K).toRingHom 𝔭₀ ↔ initMvEmb m q ∈ 𝔭' := fun q => by
        rw [h𝔭'_eq]
        constructor
        · intro hq
          rcases (Ideal.mem_map_iff_of_surjective _ (σ₀.equiv K).surjective).mp hq
            with ⟨q₀, hq₀, rfl⟩
          change initMvEmb m (σ₀.fwdHom K q₀) ∈ _
          rw [← σ₀.liftInit_initMvEmb]
          exact Ideal.mem_map_of_mem _ hq₀
        · intro hq
          have hpre : σ₀.bwdHom K q ∈ 𝔭₀ := by
            change initMvEmb m (σ₀.bwdHom K q) ∈ 𝔭₁
            rcases (Ideal.mem_map_iff_of_surjective _ (σ₀.liftInit.equiv K).surjective).mp hq
              with ⟨w, hw, hwq⟩
            have heq : σ₀.liftInit.fwdHom K (initMvEmb m (σ₀.bwdHom K q)) =
                σ₀.liftInit.fwdHom K w := by
              rw [σ₀.liftInit_initMvEmb, σ₀.fwdHom_bwdHom]; exact hwq.symm
            rwa [(σ₀.liftInit.equiv K).injective heq]
          have := Ideal.mem_map_of_mem (σ₀.fwdHom K).toRingHom hpre
          change σ₀.fwdHom K (σ₀.bwdHom K q) ∈ _ at this
          rwa [σ₀.fwdHom_bwdHom] at this
      have hdisj' : ∀ p : MvPolynomial (Fin k) K, firstMvEmb hk p ∈ 𝔭' → p = 0 :=
        fun p hp => hdisj₀ p ((hinit_mem _).mpr (by rwa [hfirst_eq]))
      have hM_init : ∀ i : Fin m, (M₀ i).Monic ∧
          Polynomial.eval₂ (firstMvEmb hk).toRingHom (MvPolynomial.X i.castSucc) (M₀ i) ∈ 𝔭' :=
        fun i => ⟨(hmon₀ i).1, by
          have hm := (hinit_mem _).mp (hmon₀ i).2
          have hev : initMvEmb m
              (Polynomial.eval₂ (firstMvEmb hkm).toRingHom (MvPolynomial.X i) (M₀ i)) =
              Polynomial.eval₂ (firstMvEmb hk).toRingHom (MvPolynomial.X i.castSucc) (M₀ i) := by
            have h1 := Polynomial.hom_eval₂ (M₀ i) (firstMvEmb hkm).toRingHom (initMvEmb m).toRingHom (MvPolynomial.X i)
            rw [show (initMvEmb m).toRingHom.comp (firstMvEmb hkm).toRingHom = (firstMvEmb hk).toRingHom from
              RingHom.ext hfirst_eq, show (initMvEmb m).toRingHom (MvPolynomial.X i) = MvPolynomial.X i.castSucc from
              MvPolynomial.rename_X Fin.castSucc i] at h1
            exact h1
          rwa [← hev]⟩
      -- Transitivity of integrality yields a monic `M_last ∈ K[X_0..X_{k-1}][T]` for `X (Fin.last m)`!
      let Rk := MvPolynomial (Fin k) K
      let Rm := MvPolynomial (Fin m) K
      let Q' := MvPolynomial (Fin (m + 1)) K ⧸ 𝔭'
      let φk : Rk →+* Q' := (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hk).toRingHom
      let φm : Rm →+* Q' := (Ideal.Quotient.mk 𝔭').comp (initMvEmb m).toRingHom
      let ψkm : Rk →+* Rm := (firstMvEmb hkm).toRingHom
      have hφm_comp : φm.comp ψkm = φk := RingHom.ext fun p =>
        congrArg (Ideal.Quotient.mk 𝔭') (hfirst_eq p)
      let _ : Algebra Rk Q' := φk.toAlgebra
      let subRm : Subring Q' := φm.range
      let _ : Algebra Rk subRm := (φm.rangeRestrict.comp ψkm).toAlgebra
      let _ : Algebra subRm Q' := subRm.subtype.toAlgebra
      have : IsScalarTower Rk subRm Q' := IsScalarTower.of_algebraMap_eq fun r =>
        (RingHom.congr_fun hφm_comp r).symm
      have hint_sub : ∀ y : subRm, IsIntegral Rk y.1 := by
        let subAlg : Subalgebra Rk Q' :=
          Algebra.adjoin Rk (Set.range fun i : Fin m => Ideal.Quotient.mk 𝔭' (MvPolynomial.X i.castSucc))
        have hsub_int : ∀ z ∈ subAlg, IsIntegral Rk z := fun z hz =>
          Algebra.adjoin_induction
            (fun _ ⟨i, hi⟩ => hi ▸ ⟨M₀ i, (hM_init i).1, by
              change Polynomial.eval₂ φk (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i.castSucc)) (M₀ i) = 0
              rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
              exact (hM_init i).2⟩)
            (fun r => isIntegral_algebraMap)
            (fun _ _ _ _ => IsIntegral.add)
            (fun _ _ _ _ => IsIntegral.mul) hz
        rintro ⟨_, ⟨q, rfl⟩⟩
        suffices hmem : φm q ∈ subAlg from hsub_int (φm q) hmem
        induction q using MvPolynomial.induction_on with
        | C c =>
          have : φm (MvPolynomial.C c) = algebraMap Rk Q' (MvPolynomial.C c) := by
            change Ideal.Quotient.mk 𝔭' (MvPolynomial.rename Fin.castSucc (MvPolynomial.C c)) =
              Ideal.Quotient.mk 𝔭' (MvPolynomial.rename (Fin.castLE hk) (MvPolynomial.C c))
            rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
          rw [this]; exact subAlg.algebraMap_mem _
        | add q₁ q₂ h1 h2 => rw [map_add]; exact subAlg.add_mem h1 h2
        | mul_X q i hq =>
          rw [map_mul]; refine subAlg.mul_mem hq ?_
          exact Algebra.subset_adjoin ⟨i, congrArg (Ideal.Quotient.mk 𝔭') (MvPolynomial.rename_X Fin.castSucc i).symm⟩
      let g₂ : Polynomial Rm := g₁.map (σ₀.fwdHom K).toRingHom
      have hg₂_mon : g₂.Monic := hg₁_mon.map _
      have hg₂_mem : Polynomial.eval₂ (initMvEmb m).toRingHom
          (MvPolynomial.X (Fin.last m)) g₂ ∈ 𝔭' := by
        rw [h𝔭'_eq]
        have heq : σ₀.liftInit.fwdHom K (fromLastPoly m g₁) =
            Polynomial.eval₂ (initMvEmb m).toRingHom (MvPolynomial.X (Fin.last m)) g₂ := by
          dsimp only [fromLastPoly, g₂]
          have h1 := Polynomial.hom_eval₂ g₁ (initMvEmb m).toRingHom (σ₀.liftInit.fwdHom K).toRingHom (MvPolynomial.X (Fin.last m))
          rw [show (σ₀.liftInit.fwdHom K).toRingHom (MvPolynomial.X (Fin.last m)) =
              MvPolynomial.X (Fin.last m) from σ₀.liftInit_last K,
            show (σ₀.liftInit.fwdHom K).toRingHom.comp (initMvEmb m).toRingHom =
              (initMvEmb m).toRingHom.comp (σ₀.fwdHom K).toRingHom from
              RingHom.ext (σ₀.liftInit_initMvEmb K), ← Polynomial.eval₂_map] at h1
          exact h1
        rw [← heq]; exact Ideal.mem_map_of_mem _ hg₁_mem
      have hlast_int :
          let _ : Algebra Rk Q' := φk.toAlgebra
          IsIntegral Rk (Ideal.Quotient.mk 𝔭' (MvPolynomial.X (Fin.last m))) := by
        have : Algebra.IsIntegral Rk subRm := ⟨fun y => by
          obtain ⟨P, hPm, hP0⟩ := hint_sub y
          refine ⟨P, hPm, Subtype.ext ?_⟩
          have hmv := Polynomial.hom_eval₂ P (algebraMap Rk subRm) subRm.subtype y
          change (Polynomial.eval₂ (algebraMap Rk subRm) y P).1 = 0
          change subRm.subtype (Polynomial.eval₂ (algebraMap Rk subRm) y P) = 0
          rw [hmv, show subRm.subtype.comp (algebraMap Rk subRm) = algebraMap Rk Q' from
            RingHom.ext fun r => RingHom.congr_fun hφm_comp r]
          exact hP0⟩
        have hint_over : IsIntegral subRm (Ideal.Quotient.mk 𝔭' (MvPolynomial.X (Fin.last m))) :=
          ⟨g₂.map φm.rangeRestrict, hg₂_mon.map _, by
            rw [Polynomial.eval₂_map]
            change Polynomial.eval₂ φm (Ideal.Quotient.mk 𝔭' (MvPolynomial.X (Fin.last m))) g₂ = 0
            rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
            exact hg₂_mem⟩
        exact isIntegral_trans _ hint_over
      obtain ⟨Mlast, hMlast_mon, hMlast_ev⟩ := hlast_int
      have hMlast_mem : Polynomial.eval₂ (firstMvEmb hk).toRingHom
          (MvPolynomial.X (Fin.last m)) Mlast ∈ 𝔭' := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]; exact hMlast_ev
      refine ⟨k, hk, σ, Fin.lastCases Mlast M₀, hdisj', fun j => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.lastCases_last] using And.intro hMlast_mon hMlast_mem
      · simpa only [Fin.lastCases_castSucc] using hM_init i

/-! #### Grothendieck generic freeness for cyclic `A[X_0, ..., X_{n-1}]`-modules -/

/-- A short exact sequence of `R`-modules with free kernel and free cokernel has free middle term. -/
lemma module_free_of_ses {R N M P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.ker g = LinearMap.range f)
    (hN : Module.Free R N) (hP : Module.Free R P) :
    Module.Free R M := by
  have _ := hN; have _ := hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs : ∀ p, g (s p) = p := fun p => LinearMap.congr_fun hs p
  have hbij : Function.Bijective
      (LinearMap.coprod f s : N × P →ₗ[R] M) := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ heq
      simp only [LinearMap.coprod_apply] at heq
      have hgp : p₁ = p₂ := by
        have := congrArg g heq
        have hfn : ∀ n, g (f n) = 0 := fun n => LinearMap.mem_ker.mp (hex ▸ ⟨n, rfl⟩)
        simpa [map_add, hfn, hgs] using this
      subst hgp
      exact Prod.ext (hf (add_right_cancel heq)) rfl
    · have hk : x - s (g x) ∈ LinearMap.range f := by
        rw [← hex, LinearMap.mem_ker, map_sub, hgs, sub_self]
      rcases hk with ⟨n, hn⟩
      exact ⟨(n, g x), by simp [LinearMap.coprod_apply, hn]⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.coprod f s) hbij)

/-- Extending a free localization `LocalizedModule (powers q₁) M` to `powers (q₁ * q₂)`. -/
lemma module_free_away_mul_left {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {q₁ : A} (q₂ : A)
    (hfree : Module.Free (Localization.Away q₁) (LocalizedModule (Submonoid.powers q₁) M)) :
    Module.Free (Localization.Away (q₁ * q₂)) (LocalizedModule (Submonoid.powers (q₁ * q₂)) M) := by
  classical
  have _ := hfree
  let S₁ := Submonoid.powers q₁
  let S := Submonoid.powers (q₁ * q₂)
  let A₁ := Localization.Away q₁
  let Aq := Localization.Away (q₁ * q₂)
  have hS₁ : ∀ s : S₁, IsUnit (algebraMap A Aq s.1) := by
    rintro ⟨_, k, rfl⟩
    have hu : IsUnit (algebraMap A Aq (q₁ * q₂)) :=
      IsLocalization.map_units Aq (⟨q₁ * q₂, ⟨1, pow_one _⟩⟩ : S)
    rcases hu with ⟨u, hu⟩
    rw [map_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨algebraMap A Aq q₂ * ↑(u⁻¹), by
      rw [← mul_assoc, ← map_mul, ← hu, Units.mul_inv]⟩).pow k
  let ρ : A₁ →+* Aq := IsLocalization.lift (M := S₁) hS₁
  have hρ : ∀ a : A, ρ (algebraMap A A₁ a) = algebraMap A Aq a :=
    IsLocalization.lift_eq (M := S₁) hS₁
  let b := Module.Free.chooseBasis A₁ (LocalizedModule S₁ M)
  let ι := Module.Free.ChooseBasisIndex A₁ (LocalizedModule S₁ M)
  -- Direct basis proof without `LocalizedModule.lift`: pick representatives `b i = mk (m_i) (s_i)`!
  have hto : ∀ w : LocalizedModule S₁ M, ∃ (m : M) (k : ℕ),
      w = LocalizedModule.mk m (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁) := fun w => by
    induction w using LocalizedModule.induction_on with
    | h m t => rcases t with ⟨_, k, rfl⟩; exact ⟨m, k, rfl⟩
  choose bm bk hbm using fun i : ι => hto (b i)
  let v : ι → LocalizedModule S M := fun i =>
    LocalizedModule.mk (q₂ ^ bk i • bm i) (⟨(q₁ * q₂) ^ bk i, ⟨bk i, rfl⟩⟩ : S)
  have hv_eq : ∀ (x : M) (k : ℕ),
      LocalizedModule.mk (q₂ ^ k • x) ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) =
        ∑ i ∈ (b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))).support,
          ρ (b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁)) i) • v i := by
    intro x k
    let c := b.repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))
    have hrep := b.linearCombination_repr (LocalizedModule.mk x (⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁))
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    -- Clear all `A₁`-denominators of `c i` (`i ∈ c.support`) simultaneously by `q₁ ^ K`!
    have hci : ∀ i : ι, ∃ (a : A) (r : ℕ),
        c i = IsLocalization.mk' A₁ a (⟨q₁ ^ r, r, rfl⟩ : S₁) := fun i => by
      obtain ⟨p, ha⟩ := IsLocalization.surj S₁ (c i)
      rcases p.2.2 with ⟨r, hr⟩
      have ha' : c i * algebraMap A A₁ (⟨q₁ ^ r, ⟨r, rfl⟩⟩ : S₁).1 = algebraMap A A₁ p.1 := by
        simpa only [hr] using ha
      exact ⟨p.1, r, IsLocalization.eq_mk'_iff_mul_eq.mpr ha'⟩
    choose ca cr hca using hci
    let R : ℕ := k + c.support.sup (fun i => cr i + bk i)
    have hkR : k ≤ R := Nat.le_add_right k _
    have hmul_eq :
        LocalizedModule.mk (q₁ ^ (R - k) • x) (1 : S₁) =
        LocalizedModule.mk (∑ i ∈ c.support,
          (ca i * q₁ ^ (R - cr i - bk i)) • bm i) (1 : S₁) := by
      have hR : (q₁ ^ (R + k) : A) • (∑ i ∈ c.support, c i • b i) =
          LocalizedModule.mk (∑ i ∈ c.support,
            (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) := by
        rw [Finset.smul_sum, show LocalizedModule.mk (∑ i ∈ c.support, (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) = ∑ i ∈ c.support, LocalizedModule.mk ((ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k) • bm i) (1 : S₁) from map_sum (LocalizedModule.mkLinearMap S₁ M) _ _]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : cr i + bk i ≤ R :=
          le_trans (Finset.le_sup (f := fun i => cr i + bk i) hi) (Nat.le_add_left _ _)
        rw [hca i, hbm i]
        rw [← algebraMap_smul A₁ (q₁ ^ (R + k)), smul_smul]
        have ha1 : algebraMap A A₁ (q₁ ^ (R + k)) *
            IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
            algebraMap A A₁ (ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ k * q₁ ^ bk i) := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
          refine congrArg (algebraMap A A₁) ?_
          have hex : R + k = (R - cr i - bk i) + k + bk i + cr i := by omega
          rw [hex, pow_add, pow_add, pow_add]; ring
        rw [ha1, algebraMap_smul]
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def]; rw [smul_smul]; exact congrArg (· • bm i) (by ring)⟩
      have hboth := congrArg ((q₁ ^ (R + k) : A) • ·) hrep
      dsimp only [c] at hR hboth
      rw [hR] at hboth
      have hL2 : (q₁ ^ (R + k) : A) • LocalizedModule.mk x ((⟨q₁ ^ k, ⟨k, rfl⟩⟩ : S₁) : S₁) =
          LocalizedModule.mk ((q₁ ^ (R - k) * q₁ ^ k) • x) (1 : S₁) := by
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by
          simp only [one_smul, Submonoid.smul_def, ← mul_smul]
          refine congrArg (· • x) ?_
          have hRk : R = R - k + k := by omega
          conv_lhs => rw [hRk]
          simp only [pow_add]; ring⟩
      rw [hL2] at hboth
      rcases LocalizedModule.mk_eq.mp hboth.symm with ⟨⟨_, t, rfl⟩, ht⟩
      simp only [one_smul] at ht
      rw [LocalizedModule.mk_eq]
      refine ⟨(⟨q₁ ^ (t + k), ⟨t + k, rfl⟩⟩ : S₁), ?_⟩
      simp only [one_smul]
      change (q₁ ^ (t + k) : A) • (q₁ ^ (R - k) • x) = (q₁ ^ (t + k) : A) • ∑ i ∈ c.support, _
      change (q₁ ^ t : A) • ((q₁ ^ (R - k) * q₁ ^ k) • x) =
        (q₁ ^ t : A) • ∑ i ∈ c.support, _ at ht
      rw [Finset.smul_sum] at ht ⊢
      refine Eq.trans ?_ (ht.trans ?_)
      · simp only [pow_add, ← mul_smul]; congr 1; ring
      · refine Finset.sum_congr rfl fun i _ => by simp only [pow_add, ← mul_smul]; congr 1; ring
    rcases LocalizedModule.mk_eq.mp hmul_eq with ⟨⟨_, t, rfl⟩, ht⟩
    simp only [one_smul] at ht
    -- Multiply `ht` by `q₂ ^ (t + R)` and divide by `(q₁ * q₂) ^ (t + R)` in `LocalizedModule S M`!
    have hunit : IsUnit (algebraMap A Aq ((q₁ * q₂) ^ (t + R))) :=
      IsLocalization.map_units Aq (⟨(q₁ * q₂) ^ (t + R), ⟨t + R, rfl⟩⟩ : S)
    refine hunit.smul_left_cancel.mp ?_
    have hLHS : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) •
        LocalizedModule.mk (q₂ ^ k • x) (⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) =
        LocalizedModule.mk ((q₂ ^ (t + R) * q₁ ^ t * q₁ ^ (R - k)) • x) (1 : S) := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, by
        simp only [one_smul, Submonoid.smul_def, ← mul_smul]
        refine congrArg (· • x) ?_
        have hRk : t + R = t + (R - k) + k := by omega
        rw [hRk]
        simp only [mul_pow, pow_add]; ring⟩
    have hht : q₁ ^ t • (q₁ ^ (R - k) • x) =
        q₁ ^ t • ∑ i ∈ c.support, (ca i * q₁ ^ (R - cr i - bk i)) • bm i := ht
    rw [hLHS, show (q₂ ^ (t + R) * q₁ ^ t * q₁ ^ (R - k)) • x =
        q₂ ^ (t + R) • (q₁ ^ t • (q₁ ^ (R - k) • x)) by
          simp only [← mul_smul]; exact congrArg (· • x) (by ring),
      hht, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    have hms1 := map_sum (LocalizedModule.mkLinearMap S M)
      (fun i => q₂ ^ (t + R) • (q₁ ^ t • ((ca i * q₁ ^ (R - cr i - bk i)) • bm i))) c.support
    change LocalizedModule.mk _ (1 : S) = _ at hms1
    rw [hms1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : cr i + bk i ≤ R := le_trans (Finset.le_sup (f := fun i => cr i + bk i) hi) (Nat.le_add_left _ _)
    dsimp only [c, v]; rw [hca i, smul_smul]
    have hρ_eq : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) *
        ρ (IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁)) =
        algebraMap A Aq (q₂ ^ (t + R) * q₁ ^ t * ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ bk i) := by
      have h1 : algebraMap A A₁ (q₁ ^ (t + R)) *
          IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
          algebraMap A A₁ (q₁ ^ t * ca i * q₁ ^ (R - cr i - bk i) * q₁ ^ bk i) := by
        have hmul1 : algebraMap A A₁ (q₁ ^ (t + R)) *
              IsLocalization.mk' A₁ (ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) =
            IsLocalization.mk' A₁ (q₁ ^ (t + R) * ca i) (⟨q₁ ^ cr i, ⟨cr i, rfl⟩⟩ : S₁) :=
          IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _
        rw [hmul1, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
        refine congrArg (algebraMap A A₁) ?_
        have hex : t + R = t + (R - cr i - bk i) + bk i + cr i := by omega
        rw [hex, pow_add, pow_add, pow_add]; ring
      have h2 := congrArg (fun z => algebraMap A Aq (q₂ ^ (t + R)) * ρ z) h1
      simp only [map_mul, hρ, ← mul_assoc] at h2
      have hsw : algebraMap A Aq ((q₁ * q₂) ^ (t + R)) =
          algebraMap A Aq (q₂ ^ (t + R)) * algebraMap A Aq (q₁ ^ (t + R)) := by
        rw [← map_mul]; exact congrArg (algebraMap A Aq) (by rw [mul_pow, mul_comm])
      rw [hsw, mul_assoc]
      rw [mul_assoc] at h2
      rw [h2]; simp only [map_mul, map_pow]
    symm; rw [smul_smul, hρ_eq, algebraMap_smul, LocalizedModule.smul'_mk]
    change LocalizedModule.mk _ (⟨(q₁ * q₂) ^ bk i, ⟨bk i, rfl⟩⟩ : S) =
      LocalizedModule.mk _ (1 : S)
    rw [LocalizedModule.mk_eq]
    refine ⟨1, by simp only [one_smul, Submonoid.smul_def, ← mul_smul]
                  exact congrArg (· • bm i) (by simp only [mul_pow, pow_add]; ring)⟩
  have hsp : Submodule.span Aq (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ => by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rcases s with ⟨_, k, rfl⟩
      have hz : LocalizedModule.mk m ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) =
          IsLocalization.mk' Aq 1 ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S) •
            LocalizedModule.mk (q₂ ^ 0 • m) (⟨(q₁ * q₂) ^ 0, ⟨0, rfl⟩⟩ : S) := by
        simp only [pow_zero, one_smul]
        have hu := IsLocalization.map_units Aq ((⟨(q₁ * q₂) ^ k, ⟨k, rfl⟩⟩ : S) : S)
        refine hu.smul_left_cancel.mp ?_
        rw [smul_smul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
          IsLocalization.mk'_self' Aq, one_smul]
        rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩
      rw [hz, hv_eq m 0]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hli : LinearIndependent Aq v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    -- Clear `Aq`-denominators of `g j` (`j ∈ s`) by `(q₁ * q₂) ^ K`!
    have hgj : ∀ j : ι, ∃ (a : A) (r : ℕ),
        g j = IsLocalization.mk' Aq a ((⟨(q₁ * q₂) ^ r, ⟨r, rfl⟩⟩ : S) : S) := fun j => by
      obtain ⟨p, ha⟩ := IsLocalization.surj S (g j)
      rcases p.2.2 with ⟨r, hr⟩
      have ha' : g j * algebraMap A Aq (⟨(q₁ * q₂) ^ r, ⟨r, rfl⟩⟩ : S).1 = algebraMap A Aq p.1 := by
        simpa only [hr] using ha
      exact ⟨p.1, r, IsLocalization.eq_mk'_iff_mul_eq.mpr ha'⟩
    choose ga gr hga using hgj
    let R : ℕ := s.sup (fun j => gr j + bk j)
    have hzero : LocalizedModule.mk
        (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
        (1 : S) = 0 := by
      have h1 := congrArg (algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) • ·) hsum
      rw [smul_zero, Finset.smul_sum] at h1
      have h2 : ∑ j ∈ s, algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) • (g j • v j) =
          LocalizedModule.mk
            (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j)
            (1 : S) := by
        rw [show LocalizedModule.mk (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j) (1 : S) = ∑ j ∈ s, LocalizedModule.mk ((ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R)) • bm j) (1 : S) from map_sum (LocalizedModule.mkLinearMap S M) _ _]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : gr j + bk j ≤ R := Finset.le_sup (f := fun j => gr j + bk j) hj
        dsimp only [v]; rw [hga j, smul_smul]
        have haq : algebraMap A Aq (q₁ ^ R * q₂ ^ (2 * R)) *
            IsLocalization.mk' Aq (ga j) (⟨(q₁ * q₂) ^ gr j, ⟨gr j, rfl⟩⟩ : S) =
            algebraMap A Aq
              (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ (bk j + R) * q₁ ^ bk j) := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
          refine congrArg (algebraMap A Aq) ?_
          have hR1 : R = (R - gr j - bk j) + bk j + gr j := by omega
          have hR2 : 2 * R = (R - gr j - bk j) + (bk j + R) + gr j := by omega
          rw [show q₁ ^ R * q₂ ^ (2 * R) = q₁ ^ ((R - gr j - bk j) + bk j + gr j) *
            q₂ ^ ((R - gr j - bk j) + (bk j + R) + gr j) by rw [← hR1, ← hR2]]
          simp only [mul_pow, pow_add]; ring
        rw [haq, algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def, ← mul_smul]
                      exact congrArg (· • bm j) (by simp only [mul_pow, pow_add]; ring)⟩
      rw [h2] at h1
      rw [← LocalizedModule.zero_mk (1 : S)] at h1
      rcases LocalizedModule.mk_eq.mp h1 with ⟨⟨_, t, rfl⟩, ht⟩
      simp only [one_smul, smul_zero] at ht
      have h0S : LocalizedModule.mk
          (∑ j ∈ s, (ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
          (1 : S) = 0 := by
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        refine ⟨(⟨(q₁ * q₂) ^ (t + R), ⟨t + R, rfl⟩⟩ : S), ?_⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def, Finset.smul_sum] at ht ⊢
        have hqr := congrArg (q₁ ^ R • ·) ht
        simp only [smul_zero, Finset.smul_sum] at hqr
        rw [← hqr]; refine Finset.sum_congr rfl fun j _ => ?_
        repeat rw [smul_smul]
        exact congrArg (· • bm j) (by simp only [mul_pow, pow_add]; ring)
      exact h0S
    rw [← LocalizedModule.zero_mk (1 : S)] at hzero
    rcases LocalizedModule.mk_eq.mp hzero with ⟨⟨_, t, rfl⟩, ht⟩
    simp only [one_smul, smul_zero, Finset.smul_sum] at ht
    -- Now in `LocalizedModule S₁ M`, `∑ j ∈ s, c_j • b j = 0`, so `b`'s independence applies!
    have hsum1 : ∑ j ∈ s,
        algebraMap A A₁
          (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j * q₁ ^ bk j) •
          b j = 0 := by
      have heq1 : ∑ j ∈ s,
          algebraMap A A₁
            (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j * q₁ ^ bk j) •
            b j =
          LocalizedModule.mk
            (∑ j ∈ s,
              (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j)
            (1 : S₁) := by
        have hms3 := map_sum (LocalizedModule.mkLinearMap S₁ M)
          (fun j => (q₂ ^ t * ga j * (q₁ * q₂) ^ (R - gr j - bk j) * q₂ ^ bk j) • bm j) s
        change LocalizedModule.mk _ (1 : S₁) = _ at hms3
        rw [hms3]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hbm j, algebraMap_smul, LocalizedModule.smul'_mk]
        change LocalizedModule.mk _ (⟨q₁ ^ bk j, ⟨bk j, rfl⟩⟩ : S₁) =
          LocalizedModule.mk _ (1 : S₁)
        rw [LocalizedModule.mk_eq]
        refine ⟨1, by simp only [one_smul, Submonoid.smul_def]; rw [smul_smul]; exact congrArg (· • bm j) (by ring)⟩
      rw [heq1, ← LocalizedModule.zero_mk (1 : S₁), LocalizedModule.mk_eq]
      refine ⟨(⟨q₁ ^ t, ⟨t, rfl⟩⟩ : S₁), ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, Finset.smul_sum] at ht ⊢
      rw [← ht]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul]; exact congrArg (· • bm j) (by simp only [mul_pow]; ring)
    have hi0 := linearIndependent_iff'.mp b.linearIndependent s _ hsum1 i hi
    rcases (IsLocalization.map_eq_zero_iff S₁ A₁ _).mp hi0 with ⟨⟨_, u, rfl⟩, hu⟩
    rw [hga i, IsLocalization.mk'_eq_zero_iff]
    refine ⟨(⟨(q₁ * q₂) ^ (u + t + R), ⟨u + t + R, rfl⟩⟩ : S), ?_⟩
    have hle : gr i + bk i ≤ R := Finset.le_sup (f := fun j => gr j + bk j) hi
    have hu' : q₁ ^ u *
        (q₂ ^ t * ga i * (q₁ * q₂) ^ (R - gr i - bk i) * q₂ ^ bk i * q₁ ^ bk i) = 0 := hu
    have hfact : (q₁ * q₂) ^ (u + t + R) * ga i =
        (q₁ ^ u * (q₂ ^ t * ga i * (q₁ * q₂) ^ (R - gr i - bk i) * q₂ ^ bk i * q₁ ^ bk i)) *
          (q₁ ^ (t + gr i) * q₂ ^ (u + gr i)) := by
      have : R = (R - gr i - bk i) + bk i + gr i := by omega
      conv_lhs => rw [this]
      simp only [mul_pow, pow_add]; ring
    rw [hfact, hu', zero_mul]
  exact Module.Free.of_basis (Module.Basis.mk hli hsp.ge)

lemma module_free_away_mul_right {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (q₁ : A) {q₂ : A}
    (hfree : Module.Free (Localization.Away q₂) (LocalizedModule (Submonoid.powers q₂) M)) :
    Module.Free (Localization.Away (q₁ * q₂)) (LocalizedModule (Submonoid.powers (q₁ * q₂)) M) := by
  have heq : q₂ * q₁ = q₁ * q₂ := mul_comm q₂ q₁
  exact heq ▸ module_free_away_mul_left q₁ hfree

/-- Lift an `A`-linear map `α : X →ₗ[A] Y` to a `Localization.Away q`-linear map between the
localized modules at `Submonoid.powers q`. -/
noncomputable def locModMapAway {A X Y : Type*} [CommRing A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (q : A) (α : X →ₗ[A] Y) :
    LocalizedModule (Submonoid.powers q) X →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q) Y :=
  { LocalizedModule.map (Submonoid.powers q) α with
    map_smul' := fun c u => by
      let S := Submonoid.powers q
      let Aq := Localization.Away q
      obtain ⟨p, hc⟩ := IsLocalization.surj S c
      have hmapA : ∀ (r : A) (v : LocalizedModule S X),
          LocalizedModule.map S α (r • v) = r • LocalizedModule.map S α v := fun r v => by
        induction v using LocalizedModule.induction_on with | h z sz =>
        rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
          LocalizedModule.smul'_mk, map_smul]
      refine (IsLocalization.map_units Aq p.2).smul_left_cancel.mp ?_
      dsimp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, RingHom.id_apply]
      have hlhs : p.2.1 • (c • u) = p.1 • u := by
        rw [← algebraMap_smul Aq p.2.1 (c • u), smul_smul, mul_comm, hc, algebraMap_smul]
      have hrhs : algebraMap A Aq p.2.1 • (c • (LocalizedModule.map S α) u) =
          p.1 • (LocalizedModule.map S α) u := by
        rw [smul_smul, mul_comm, hc, algebraMap_smul]
      change algebraMap A Aq p.2.1 • (LocalizedModule.map S α) (c • u) =
        algebraMap A Aq p.2.1 • (c • (LocalizedModule.map S α) u)
      rw [algebraMap_smul Aq p.2.1 ((LocalizedModule.map S α) (c • u)), ← hmapA,
        hlhs, hmapA, hrhs] }

lemma locModMapAway_mk {A X Y : Type*} [CommRing A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (q : A) (α : X →ₗ[A] Y) (x : X) (s : Submonoid.powers q) :
    locModMapAway q α (LocalizedModule.mk x s) = LocalizedModule.mk (α x) s :=
  LocalizedModule.map_mk (Submonoid.powers q) α x s

lemma smul_mk_mvQuot {A σ : Type*} [CommRing A] (I : Ideal (MvPolynomial σ A))
    (a : A) (g : MvPolynomial σ A) :
    a • Ideal.Quotient.mk I g = Ideal.Quotient.mk I (MvPolynomial.C a * g) := by
  change Ideal.Quotient.mk I (a • g) = _
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Grothendieck's generic freeness for every cyclic module `A[X_0, ..., X_{n-1}] ⧸ I` over an
integral domain `A`, proved in one elementary induction on `n` via Nagata's lemma! -/
theorem cyclic_generic_freeness_away {A : Type*} [CommRing A] [IsDomain A] :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)),
      ∃ q : A, q ≠ 0 ∧
        Module.Free (Localization.Away q)
          (LocalizedModule (Submonoid.powers q) (MvPolynomial (Fin n) A ⧸ I))
  | 0, I => by
    by_cases hbot : ∃ a : A, a ≠ 0 ∧ MvPolynomial.C a ∈ I
    · rcases hbot with ⟨a, ha, haI⟩
      refine ⟨a, ha, ?_⟩
      have : Subsingleton
          (LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I)) :=
        ⟨fun z w => by
          suffices hz : ∀ u : LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I),
              u = 0 from (hz z).trans (hz w).symm
          intro u
          induction u using LocalizedModule.induction_on with
          | h x s =>
            rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
            rw [← LocalizedModule.zero_mk (1 : Submonoid.powers a), LocalizedModule.mk_eq]
            refine ⟨⟨a, ⟨1, pow_one a⟩⟩, ?_⟩
            simp only [one_smul, smul_zero]
            rw [Submonoid.smul_def]; change Ideal.Quotient.mk I (a • g) = 0
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right g haI)⟩
      exact Module.Free.of_subsingleton (Localization.Away a)
        (LocalizedModule (Submonoid.powers a) (MvPolynomial (Fin 0) A ⧸ I))
    · push Not at hbot
      have hI : I = ⊥ := le_antisymm (fun g hg => by
        have hgC : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
          ext s; rw [Subsingleton.elim s 0, MvPolynomial.coeff_C, if_pos rfl]
        by_cases hc : MvPolynomial.coeff 0 g = 0
        · rw [hgC, hc, map_zero]; exact Ideal.zero_mem ⊥
        · exact absurd (hgC ▸ hg) (hbot _ hc)) zero_le
      refine ⟨1, one_ne_zero, ?_⟩
      let S₁ := Submonoid.powers (1 : A)
      let A₁ := Localization.Away (1 : A)
      let e : A₁ ≃ₗ[A₁] LocalizedModule S₁ (MvPolynomial (Fin 0) A ⧸ I) :=
        LinearEquiv.ofBijective
          ((LinearMap.id : A₁ →ₗ[A₁] A₁).smulRight
              (LocalizedModule.mk (Ideal.Quotient.mk I 1) 1))
          ⟨fun u v huv => by
            obtain ⟨⟨a, _, _, rfl⟩, ha⟩ := IsLocalization.surj S₁ (u - v)
            have h0 : (u - v) • LocalizedModule.mk (Ideal.Quotient.mk I 1) (1 : S₁) = 0 := by
              have hmap := map_sub ((LinearMap.id : A₁ →ₗ[A₁] A₁).smulRight
                (LocalizedModule.mk (Ideal.Quotient.mk I 1) (1 : S₁))) u v
              simpa only [LinearMap.smulRight_apply, LinearMap.id_apply, huv, sub_self] using hmap
            have ha' : u - v = algebraMap A A₁ a := by simpa only [one_pow, map_one, mul_one] using ha
            rw [ha', algebraMap_smul, LocalizedModule.smul'_mk,
              ← LocalizedModule.zero_mk (1 : S₁)] at h0
            rcases LocalizedModule.mk_eq.mp h0 with ⟨⟨_, _, rfl⟩, ht⟩
            simp only [one_pow, one_smul, smul_zero] at ht
            have haI : MvPolynomial.C a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simp only [Submonoid.smul_def, one_smul] at ht; change Ideal.Quotient.mk I (a • 1) = 0 at ht; rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one] at ht)
            have ha0 : a = 0 := by
              rw [hI, Ideal.mem_bot] at haI
              simpa using congrArg (MvPolynomial.coeff 0) haI
            exact sub_eq_zero.mp (by rw [ha', ha0, map_zero]),
           fun z => by
            induction z using LocalizedModule.induction_on with
            | h x s =>
              rcases s with ⟨_, _, rfl⟩
              rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
              have hgC : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
                ext t; rw [Subsingleton.elim t 0, MvPolynomial.coeff_C, if_pos rfl]
              refine ⟨algebraMap A A₁ (MvPolynomial.coeff 0 g), ?_⟩
              dsimp only [LinearMap.smulRight_apply, LinearMap.id_apply]
              rw [algebraMap_smul, LocalizedModule.smul'_mk,
                LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
              simp only [Submonoid.smul_def, one_pow, one_smul]
              change Ideal.Quotient.mk I (MvPolynomial.coeff 0 g • 1) = Ideal.Quotient.mk I g
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one, ← hgC]⟩
      exact Module.Free.of_equiv e
  | m + 1, I => by
    classical
    by_cases hIbot : I = ⊥
    · -- `MvPolynomial (Fin (m + 1)) A` is free over `A`, so its localization at `1` is free!
      subst hIbot
      refine ⟨1, one_ne_zero, ?_⟩
      let S₁ := Submonoid.powers (1 : A)
      let A₁ := Localization.Away (1 : A)
      let v : (Fin (m + 1) →₀ ℕ) → LocalizedModule S₁ (MvPolynomial (Fin (m + 1)) A ⧸ (⊥ : Ideal _)) :=
        fun s => LocalizedModule.mk (Ideal.Quotient.mk ⊥ (MvPolynomial.monomial s 1)) 1
      have hli : LinearIndependent A₁ v := by
        rw [linearIndependent_iff']; intro t g hsum s hs
        have hgj : ∀ u, ∃ a : A, g u = algebraMap A A₁ a := fun u => by
          obtain ⟨⟨a, _, _, rfl⟩, ha⟩ := IsLocalization.surj S₁ (g u)
          exact ⟨a, by simpa using ha⟩
        choose ga hga using hgj
        have heq : ∑ u ∈ t, g u • v u =
            LocalizedModule.mk
              (Ideal.Quotient.mk ⊥ (∑ u ∈ t, MvPolynomial.monomial u (ga u))) 1 := by
          have hms : LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) (∑ u ∈ t, MvPolynomial.monomial u (ga u))) (1 : S₁) =
              ∑ u ∈ t, LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) (MvPolynomial.monomial u (ga u))) (1 : S₁) := by
            rw [map_sum]; exact map_sum (LocalizedModule.mkLinearMap S₁ _) _ _
          rw [hms]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hga u]; dsimp only [v]
          rw [algebraMap_smul, LocalizedModule.smul'_mk]
          congr 1
          change Ideal.Quotient.mk ⊥ (ga u • MvPolynomial.monomial u 1) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
        rw [heq] at hsum
        rw [← LocalizedModule.zero_mk (1 : S₁)] at hsum
        rcases LocalizedModule.mk_eq.mp hsum with ⟨⟨_, _, rfl⟩, h0⟩
        simp only [Submonoid.mk_smul, one_pow, one_smul, smul_zero] at h0
        replace h0 : ∑ u ∈ t, MvPolynomial.monomial u (ga u) = 0 := by
          simpa only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] using h0
        have hcs := congrArg (MvPolynomial.coeff s) h0
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcs
        rw [Finset.sum_eq_single s (fun u _ hu => if_neg hu) (fun h => absurd hs h), if_pos rfl] at hcs
        rw [hga s, hcs, map_zero]
      have hsp : Submodule.span A₁ (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ => by
        induction z using LocalizedModule.induction_on with
        | h x s =>
          rcases s with ⟨_, k, rfl⟩
          rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
          have hf : LocalizedModule.mk (Ideal.Quotient.mk (⊥ : Ideal _) f)
                (⟨1 ^ k, k, rfl⟩ : S₁) =
              ∑ u ∈ f.support, algebraMap A A₁ (f.coeff u) • v u := by
            conv_lhs => rw [MvPolynomial.as_sum f]
            rw [map_sum]
            have h1 : (⟨1 ^ k, k, rfl⟩ : S₁) = 1 := Subtype.ext (one_pow k)
            have hms := map_sum
              (LocalizedModule.mkLinearMap S₁
                (MvPolynomial (Fin (m + 1)) A ⧸ (⊥ : Ideal (MvPolynomial (Fin (m + 1)) A))))
              (fun u => Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin (m + 1)) A))
                (MvPolynomial.monomial u (f.coeff u))) f.support
            change LocalizedModule.mk _ (1 : S₁) = _ at hms
            rw [h1, hms]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [v]
            rw [algebraMap_smul, LocalizedModule.smul'_mk, smul_mk_mvQuot,
              MvPolynomial.C_mul_monomial, mul_one]
            rfl
          rw [hf]
          exact Submodule.sum_mem _ fun u _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
      exact Module.Free.of_basis (Module.Basis.mk hli hsp.ge)
    · obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hIbot (le_antisymm (fun g hg => hall g hg) zero_le)
      let σ := IntPolyAuto.nagata m (f.totalDegree + 1)
      obtain ⟨E, a₀, ha₀, hlead, hhi⟩ := nagata_leading_coeff hf0
      let I' : Ideal (MvPolynomial (Fin (m + 1)) A) := Ideal.map (σ.fwdHom A).toRingHom I
      let M' := MvPolynomial (Fin (m + 1)) A ⧸ I'
      -- `A`-linear isomorphism `MvPolynomial (Fin (m + 1)) A ⧸ I ≃ₗ[A] M'`!
      let eRing : (MvPolynomial (Fin (m + 1)) A ⧸ I) ≃+* M' :=
        Ideal.quotEquivOfEq (rfl : I' = Ideal.map (σ.fwdHom A).toRingHom I) |> fun _ =>
          RingEquiv.ofBijective
            (Ideal.Quotient.lift I ((Ideal.Quotient.mk I').comp (σ.fwdHom A).toRingHom)
              fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg))
            ⟨fun x y hxy => by
              rcases Ideal.Quotient.mk_surjective x with ⟨gx, rfl⟩
              rcases Ideal.Quotient.mk_surjective y with ⟨gy, rfl⟩
              have hm : σ.fwdHom A (gx - gy) ∈ I' := by
                rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
              rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv A).surjective).mp hm
                with ⟨w, hw, heq⟩
              exact Ideal.Quotient.eq.mpr ((σ.equiv A).injective heq.symm ▸ hw),
             fun y => by
              rcases Ideal.Quotient.mk_surjective y with ⟨gy, rfl⟩
              exact ⟨Ideal.Quotient.mk I (σ.bwdHom A gy),
                congrArg (Ideal.Quotient.mk I') (IntPolyAuto.fwdHom_bwdHom σ A gy)⟩⟩
      let eM : (MvPolynomial (Fin (m + 1)) A ⧸ I) ≃ₗ[A] M' :=
        { eRing with
          map_smul' := fun a x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨gx, rfl⟩
            change Ideal.Quotient.mk I' (σ.fwdHom A (a • gx)) =
              Ideal.Quotient.mk I' (a • σ.fwdHom A gx)
            rw [map_smul] }
      -- Filter `M'` as an `S_m`-module by `F j = span_{S_m} {1, x_m, ..., x_m^(j-1)}` (`0 ≤ j ≤ E`)!
      let Sm := MvPolynomial (Fin m) A
      let xm : M' := Ideal.Quotient.mk I' (MvPolynomial.X (Fin.last m))
      let F : ℕ → Submodule A M' := fun j =>
        { carrier := {z | ∃ p : Polynomial Sm, (∀ d, j ≤ d → p.coeff d = 0) ∧
            z = Ideal.Quotient.mk I' (fromLastPoly m p)}
          zero_mem' := ⟨0, fun _ _ => Polynomial.coeff_zero _, by simp [fromLastPoly]⟩
          add_mem' := by
            rintro _ _ ⟨p₁, h1, rfl⟩ ⟨p₂, h2, rfl⟩
            exact ⟨p₁ + p₂, fun d hd => by rw [Polynomial.coeff_add, h1 d hd, h2 d hd, add_zero],
              by simp [fromLastPoly, Polynomial.eval₂_add]⟩
          smul_mem' := by
            rintro a _ ⟨p, hp, rfl⟩
            refine ⟨Polynomial.C (MvPolynomial.C a) * p,
              fun d hd => by rw [Polynomial.coeff_C_mul, hp d hd, mul_zero], ?_⟩
            rw [smul_mk_mvQuot]; congr 1
            simp [fromLastPoly, initMvEmb] }
      have hF_mono : ∀ j, F j ≤ F (j + 1) := fun j _ ⟨p, hp, hz⟩ =>
        ⟨p, fun d hd => hp d (by omega), hz⟩
      -- For each `j < E`, define `J j : Ideal Sm := {r | mk (initMvEmb r * X_m^j) ∈ F j}`!
      let J : ℕ → Ideal Sm := fun j =>
        { carrier := {r | Ideal.Quotient.mk I'
            (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ j) ∈ F j}
          zero_mem' := by simp [(F j).zero_mem]
          add_mem' := fun {r₁ r₂} h1 h2 => by
            change Ideal.Quotient.mk I'
              (initMvEmb m (r₁ + r₂) * MvPolynomial.X (Fin.last m) ^ j) ∈ F j
            rw [map_add, add_mul, map_add]; exact (F j).add_mem h1 h2
          smul_mem' := fun s {r} ⟨p, hp, hr⟩ => by
            refine ⟨Polynomial.C s * p,
              fun d hd => by rw [Polynomial.coeff_C_mul, hp d hd, mul_zero], ?_⟩
            have hm : Ideal.Quotient.mk I' (fromLastPoly m (Polynomial.C s * p)) =
                Ideal.Quotient.mk I' (initMvEmb m s) *
                  Ideal.Quotient.mk I' (fromLastPoly m p) := by
              simp [fromLastPoly, Polynomial.eval₂_mul]
            rw [hm, ← hr, ← map_mul]
            congr 1; simp [smul_eq_mul, map_mul, mul_assoc] }
      -- Apply the induction hypothesis `cyclic_generic_freeness_away m (J j)` for all `j : Fin E`!
      choose qj hqj hfree_j using fun j : Fin E => cyclic_generic_freeness_away m (J j.1)
      -- By induction on `t ≤ E`, `F t` is free after localizing at `Q t := ∏_{j < t} qj j`!
      have hF_free : ∀ (t : ℕ) (ht : t ≤ E), ∃ qt : A, qt ≠ 0 ∧
          Module.Free (Localization.Away qt) (LocalizedModule (Submonoid.powers qt) (F t)) := by
        intro t; induction t with
        | zero =>
          intro _
          have : Subsingleton (F 0) := ⟨fun ⟨_, p, hp, hz⟩ ⟨_, q, hq, hw⟩ => Subtype.ext (by
            have hp0 : p = 0 := Polynomial.ext fun d => hp d (Nat.zero_le d)
            have hq0 : q = 0 := Polynomial.ext fun d => hq d (Nat.zero_le d)
            simp [hz, hw, hp0, hq0, fromLastPoly])⟩
          refine ⟨1, one_ne_zero, ?_⟩
          have : Subsingleton (LocalizedModule (Submonoid.powers (1 : A)) (F 0)) :=
            ⟨fun u v => by
              induction u using LocalizedModule.induction_on with | h x sx =>
              induction v using LocalizedModule.induction_on with | h y sy =>
              rcases sx with ⟨_, _, rfl⟩; rcases sy with ⟨_, _, rfl⟩
              rw [Subsingleton.elim x y, LocalizedModule.mk_eq]; exact ⟨1, by simp⟩⟩
          exact Module.Free.of_subsingleton (Localization.Away (1 : A)) _
        | succ t iht =>
          intro ht
          obtain ⟨qt, hqt, hft⟩ := iht (by omega)
          let j : Fin E := ⟨t, ht⟩
          let q : A := qt * qj j
          have hq0 : q ≠ 0 := mul_ne_zero hqt (hqj j)
          have hft_q : Module.Free (Localization.Away q)
              (LocalizedModule (Submonoid.powers q) (F t)) :=
            module_free_away_mul_left (qj j) hft
          have hfj_q : Module.Free (Localization.Away q)
              (LocalizedModule (Submonoid.powers q) (Sm ⧸ J t)) :=
            module_free_away_mul_right qt (hfree_j j)
          -- Exact sequence `0 → F t → F (t + 1) → Sm ⧸ J t → 0` of `A`-modules!
          let inc : F t →ₗ[A] F (t + 1) := Submodule.inclusion (hF_mono t)
          have hpr_ex : ∀ y : F (t + 1), ∃! w : Sm ⧸ J t,
              ∃ r : Sm, w = Ideal.Quotient.mk (J t) r ∧
                y.1 - Ideal.Quotient.mk I' (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ t) ∈
                  F t := by
            rintro ⟨z, p, hp, rfl⟩
            refine ⟨Ideal.Quotient.mk (J t) (p.coeff t), ⟨p.coeff t, rfl, ?_⟩, ?_⟩
            · refine ⟨p - Polynomial.monomial t (p.coeff t), fun d hd => ?_, ?_⟩
              · rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
                rcases eq_or_lt_of_le hd with rfl | hlt
                · simp
                · rw [hp d (by omega), if_neg hlt.ne, sub_zero]
              · simp [fromLastPoly, Polynomial.eval₂_sub, Polynomial.eval₂_monomial]
            · rintro _ ⟨r, rfl, hr⟩
              refine Ideal.Quotient.eq.mpr ?_
              change Ideal.Quotient.mk I'
                (initMvEmb m (r - p.coeff t) * MvPolynomial.X (Fin.last m) ^ t) ∈ F t
              have h1 : Ideal.Quotient.mk I' (fromLastPoly m p) -
                  Ideal.Quotient.mk I'
                    (initMvEmb m (p.coeff t) * MvPolynomial.X (Fin.last m) ^ t) ∈ F t :=
                ⟨p - Polynomial.monomial t (p.coeff t), fun d hd => by
                  rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
                  rcases eq_or_lt_of_le hd with rfl | hlt
                  · simp
                  · rw [hp d (by omega), if_neg hlt.ne, sub_zero],
                  by simp [fromLastPoly, Polynomial.eval₂_sub, Polynomial.eval₂_monomial]⟩
              have hsub := (F t).sub_mem h1 hr
              convert hsub using 1
              simp only [map_sub, sub_mul]; ring
          let pr : F (t + 1) →ₗ[A] (Sm ⧸ J t) :=
            { toFun := fun y => (hpr_ex y).exists.choose
              map_add' := fun y₁ y₂ => by
                rcases (hpr_ex y₁).exists.choose_spec with ⟨r₁, hr₁, h1⟩
                rcases (hpr_ex y₂).exists.choose_spec with ⟨r₂, hr₂, h2⟩
                exact ((hpr_ex (y₁ + y₂)).unique
                  (hpr_ex (y₁ + y₂)).exists.choose_spec
                  ⟨r₁ + r₂, by rw [hr₁, hr₂, map_add], by
                    have := (F t).add_mem h1 h2
                    convert this using 1
                    simp only [Submodule.coe_add, map_add, add_mul]; ring⟩)
              map_smul' := fun a y => by
                rcases (hpr_ex y).exists.choose_spec with ⟨r, hr, h1⟩
                exact ((hpr_ex (a • y)).unique
                  (hpr_ex (a • y)).exists.choose_spec
                  ⟨a • r, by rw [hr]; rfl, by
                    have := (F t).smul_mem a h1
                    convert this using 1
                    rw [smul_sub, Submodule.coe_smul]
                    congr 1
                    symm; rw [smul_mk_mvQuot]; congr 1
                    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, mul_assoc]
                    congr 1
                    exact (AlgHom.commutes (initMvEmb m) a).symm⟩) }
          have hpr_surj : Function.Surjective pr := fun w => by
            rcases Ideal.Quotient.mk_surjective w with ⟨r, rfl⟩
            let y : F (t + 1) :=
              ⟨Ideal.Quotient.mk I' (initMvEmb m r * MvPolynomial.X (Fin.last m) ^ t),
               Polynomial.monomial t r,
               fun d hd => by rw [Polynomial.coeff_monomial, if_neg (by omega)],
               by simp [fromLastPoly, Polynomial.eval₂_monomial]⟩
            refine ⟨y, ((hpr_ex y).unique (hpr_ex y).exists.choose_spec
              ⟨r, rfl, by change y.1 - _ ∈ F t; dsimp only [y]; rw [sub_self]; exact (F t).zero_mem⟩)⟩
          have hpr_ker : LinearMap.ker pr = LinearMap.range inc := by
            ext y; constructor
            · intro hy
              rcases (hpr_ex y).exists.choose_spec with ⟨r, hr, h1⟩
              change (hpr_ex y).exists.choose = 0 at hy
              rw [hy] at hr
              have hrJ : r ∈ J t := Ideal.Quotient.eq_zero_iff_mem.mp hr.symm
              have hyF : y.1 ∈ F t := by
                have := (F t).add_mem h1 hrJ; simpa using this
              exact ⟨⟨y.1, hyF⟩, rfl⟩
            · rintro ⟨x, rfl⟩
              exact (hpr_ex (inc x)).unique (hpr_ex (inc x)).exists.choose_spec
                ⟨0, by simp, by change x.1 - _ ∈ F t; simp [x.2]⟩
          -- Localize `0 → F t → F (t + 1) → Sm ⧸ J t → 0` at `S := Submonoid.powers q`!
          let incL := locModMapAway q inc
          let prL := locModMapAway q pr
          refine ⟨q, hq0, module_free_of_ses incL prL ?_ ?_ ?_ hft_q hfj_q⟩
          · intro u v huv
            induction u using LocalizedModule.induction_on with | h x sx =>
            induction v using LocalizedModule.induction_on with | h y sy =>
            rw [locModMapAway_mk, locModMapAway_mk] at huv
            rcases LocalizedModule.mk_eq.mp huv with ⟨sz, hsz⟩
            exact LocalizedModule.mk_eq.mpr ⟨sz, Subtype.ext (by
              have hval := congrArg Subtype.val hsz
              simpa only [inc, Submodule.coe_inclusion, Submonoid.smul_def,
                Submodule.coe_smul_of_tower] using hval)⟩
          · intro w
            induction w using LocalizedModule.induction_on with | h z sz =>
            rcases hpr_surj z with ⟨y, rfl⟩
            exact ⟨LocalizedModule.mk y sz, locModMapAway_mk q pr y sz⟩
          · ext u; constructor
            · intro hu
              induction u using LocalizedModule.induction_on with | h y sy =>
              have hu0 : LocalizedModule.mk (pr y) sy = 0 :=
                (locModMapAway_mk q pr y sy).symm.trans (LinearMap.mem_ker.mp hu)
              rw [← LocalizedModule.zero_mk (1 : Submonoid.powers q)] at hu0
              rcases LocalizedModule.mk_eq.mp hu0 with ⟨sz, hsz⟩
              simp only [Submonoid.smul_def, one_smul, smul_zero, ← map_smul] at hsz
              rcases hpr_ker ▸ LinearMap.mem_ker.mpr hsz with ⟨x, hx⟩
              refine ⟨LocalizedModule.mk x (sz * sy), ?_⟩
              rw [locModMapAway_mk]
              rw [hx, LocalizedModule.mk_eq]
              refine ⟨1, by simp only [one_smul, Submonoid.smul_def]
                            rw [Submonoid.coe_mul, mul_comm sz.1 sy.1, mul_smul]⟩
            · rintro ⟨v, rfl⟩
              induction v using LocalizedModule.induction_on with | h x sx =>
              change prL (incL (LocalizedModule.mk x sx)) = 0
              rw [locModMapAway_mk, locModMapAway_mk]
              have h0 : pr (inc x) = 0 := LinearMap.mem_ker.mp (hpr_ker ▸ ⟨x, rfl⟩)
              rw [h0, LocalizedModule.zero_mk]
      obtain ⟨qE, hqE, hfreeE⟩ := hF_free E le_rfl
      let q : A := qE * a₀
      have hq0 : q ≠ 0 := mul_ne_zero hqE ha₀
      have hFE_q : Module.Free (Localization.Away q)
          (LocalizedModule (Submonoid.powers q) (F E)) :=
        module_free_away_mul_left a₀ hfreeE
      -- After inverting `a₀` (hence `q`), `F E` equals all of `M'`: for every `z : M'`,
      -- `∃ k : ℕ, a₀ ^ k • z ∈ F E` (by Euclidean reduction modulo `toLastPoly m (σ.fwdHom A f)`)!
      have hred : ∀ (d : ℕ) (p : Polynomial Sm), (∀ j, d ≤ j → p.coeff j = 0) →
          ∃ k : ℕ, (a₀ ^ k) • Ideal.Quotient.mk I' (fromLastPoly m p) ∈ F E := by
        intro d; induction d with
        | zero =>
          intro p hp; refine ⟨0, p, fun j _ => hp j (Nat.zero_le j), by simp⟩
        | succ d ihd =>
          intro p hp
          by_cases hdE : d < E
          · exact ⟨0, p, fun j hj => hp j (by omega), by simp⟩
          · push Not at hdE
            let gP : Polynomial Sm := toLastPoly m (σ.fwdHom A f)
            let p' : Polynomial Sm :=
              Polynomial.C (MvPolynomial.C a₀) * p -
                Polynomial.monomial (d - E) (p.coeff d) * gP
            have hp'_hi : ∀ j, d ≤ j → p'.coeff j = 0 := fun j hj => by
              dsimp only [p']
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              rcases eq_or_lt_of_le hj with rfl | hlt
              · rw [if_pos (by omega), show d - (d - E) = E by omega, hlead, mul_comm, sub_self]
              · rw [hp j hlt, mul_zero, zero_sub, neg_eq_zero]
                split_ifs with hle
                · rw [hhi (j - (d - E)) (by omega), mul_zero]
                · rw [mul_zero]
            obtain ⟨k, hk⟩ := ihd p' hp'_hi
            refine ⟨k + 1, ?_⟩
            have hgP_mem : fromLastPoly m gP ∈ I' := by
              dsimp only [gP]; rw [fromLastPoly_toLastPoly]
              exact Ideal.mem_map_of_mem _ hfI
            have hp'_mk : Ideal.Quotient.mk I' (fromLastPoly m p') =
                a₀ • Ideal.Quotient.mk I' (fromLastPoly m p) := by
              have hfl_sub : ∀ q₁ q₂ : Polynomial (MvPolynomial (Fin m) A),
                  fromLastPoly m (q₁ - q₂) = fromLastPoly m q₁ - fromLastPoly m q₂ :=
                fun _ _ => Polynomial.eval₂_sub (initMvEmb m).toRingHom
              have hfl_mul : ∀ q₁ q₂ : Polynomial (MvPolynomial (Fin m) A),
                  fromLastPoly m (q₁ * q₂) = fromLastPoly m q₁ * fromLastPoly m q₂ :=
                fun _ _ => Polynomial.eval₂_mul (initMvEmb m).toRingHom
                  (MvPolynomial.X (Fin.last m))
              dsimp only [p']
              rw [hfl_sub, hfl_mul, hfl_mul, map_sub, map_mul, map_mul,
                Ideal.Quotient.eq_zero_iff_mem.mpr hgP_mem, mul_zero, sub_zero, smul_mk_mvQuot]
              simp [fromLastPoly, initMvEmb]
            rw [pow_succ, mul_smul, ← hp'_mk]; exact hk
      let incE : F E →ₗ[A] M' := (F E).subtype
      let compE : F E →ₗ[A] (MvPolynomial (Fin (m + 1)) A ⧸ I) :=
        eM.symm.toLinearMap.comp incE
      let phiL := locModMapAway q compE
      have hphi_bij : Function.Bijective phiL := by
        refine ⟨fun u v huv => ?_, fun w => ?_⟩
        · induction u using LocalizedModule.induction_on with | h x sx =>
          induction v using LocalizedModule.induction_on with | h y sy =>
          rw [locModMapAway_mk, locModMapAway_mk] at huv
          rcases LocalizedModule.mk_eq.mp huv with ⟨sz, hsz⟩
          simp only [Submonoid.smul_def, ← map_smul] at hsz
          have hinj : Function.Injective compE := eM.symm.injective.comp Subtype.val_injective
          exact LocalizedModule.mk_eq.mpr ⟨sz, hinj hsz⟩
        · induction w using LocalizedModule.induction_on with | h z sz =>
          rcases Ideal.Quotient.mk_surjective (eM z) with ⟨gz, hgz⟩
          let pz := toLastPoly m gz
          obtain ⟨k, hk⟩ := hred (pz.natDegree + 1) pz
            (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
          have hgz_eq : Ideal.Quotient.mk I' (fromLastPoly m pz) = eM z := by
            dsimp only [pz]; rw [fromLastPoly_toLastPoly, hgz]
          rw [hgz_eq] at hk
          have hqk : q ^ k • eM z ∈ F E := by
            dsimp only [q]; rw [mul_pow, mul_smul]; exact (F E).smul_mem (qE ^ k) hk
          refine ⟨LocalizedModule.mk ⟨q ^ k • eM z, hqk⟩ (⟨q ^ k, k, rfl⟩ * sz), ?_⟩
          rw [locModMapAway_mk]
          change LocalizedModule.mk (eM.symm (q ^ k • eM z)) (⟨q ^ k, k, rfl⟩ * sz) =
            LocalizedModule.mk z sz
          rw [map_smul, eM.symm_apply_apply, LocalizedModule.mk_eq]
          exact ⟨1, by simp only [one_smul, Submonoid.smul_def]
                       rw [Submonoid.coe_mul, mul_comm (q ^ k) sz.1, mul_smul]⟩
      let ePhi : LocalizedModule (Submonoid.powers q) (F E) ≃ₗ[Localization.Away q]
          LocalizedModule (Submonoid.powers q) (MvPolynomial (Fin (m + 1)) A ⧸ I) :=
        LinearEquiv.ofBijective phiL hphi_bij
      exact ⟨q, hq0, Module.Free.of_equiv ePhi⟩

/-- Generic preservation of non-zerodivisors in fibres: if `A` is an integral domain, `I = span h`
is an ideal of `A[X_0, ..., X_{n-1}]`, and `δ ∈ A[X]` is a non-zerodivisor on `K[X] ⧸ I_K`
(`K = FractionRing A`), then there exists `0 ≠ q ∈ A` such that for every field `L` and every
ring homomorphism `φ : A →+* L` with `φ q ≠ 0`, `δ.map φ` is a non-zerodivisor on
`L[X] ⧸ span (map φ ∘ h)`. -/
lemma nzd_fiber_psi_leftInv {A : Type*} [CommRing A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (q : A)
    {ι : Type*}
    (b : Module.Basis ι (Localization.Away q)
      (LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h))))
    {L : Type*} [Field L] (φ : A →+* L)
    (hS_unit : ∀ s : Submonoid.powers q, IsUnit (φ s.1))
    (Θ₀ : MvPolynomial (Fin n) L →ₗ[L] (ι →₀ L))
    (hΘ₀_map : ∀ g : MvPolynomial (Fin n) A,
      Θ₀ (MvPolynomial.map φ g) =
        Finsupp.mapRange (IsLocalization.lift (M := Submonoid.powers q) hS_unit)
          (map_zero _)
          (b.repr (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) g) 1))) :
    ∃ Ψ : (ι →₀ L) →ₗ[L]
        (MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))),
      ∀ w : MvPolynomial (Fin n) L,
        Ψ (Θ₀ w) =
          Ideal.Quotient.mk (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) w := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let SL := MvPolynomial (Fin n) L
  let IL : Ideal SL := Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))
  let φq : Aq →+* L := IsLocalization.lift (M := S) hS_unit
  have hφq_eq : ∀ a : A, φq (algebraMap A Aq a) = φ a :=
    IsLocalization.lift_eq (M := S) hS_unit
  let mkq : SA → Mq := fun g => LocalizedModule.mk (Ideal.Quotient.mk I g) 1
  let mapF : (ι →₀ Aq) → (ι →₀ L) := Finsupp.mapRange φq (map_zero φq)
  -- Construct `π_φ : Mq → SL ⧸ IL` and `Ψ : (ι →₀ L) →ₗ[L] SL ⧸ IL` with `Ψ (Θ₀ w) = mk IL w`!
  let _ : Module A (SL ⧸ IL) := Module.compHom (SL ⧸ IL) φ
  have hSu : ∀ s : S, IsUnit (Algebra.lsmul A A (SL ⧸ IL) s.1) := fun s => by
    have hs0 : φ s.1 ≠ 0 := (hS_unit s).ne_zero
    let invS : (SL ⧸ IL) →ₗ[A] (SL ⧸ IL) :=
      { toFun := fun y => (φ s.1)⁻¹ • y
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r y => by
          change (φ s.1)⁻¹ • (φ r • y) = φ r • ((φ s.1)⁻¹ • y)
          rw [smul_smul, smul_smul, mul_comm] }
    exact ⟨⟨Algebra.lsmul A A (SL ⧸ IL) s.1, invS,
      LinearMap.ext fun y => by
        change φ s.1 • ((φ s.1)⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ hs0, one_smul],
      LinearMap.ext fun y => by
        change (φ s.1)⁻¹ • (φ s.1 • y) = y
        rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩, rfl⟩
  let πφ : Mq →ₗ[A] (SL ⧸ IL) :=
    LocalizedModule.lift S
      { toFun := fun x => Ideal.Quotient.lift I
          ((Ideal.Quotient.mk IL).comp (MvPolynomial.map φ))
          (fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (by
            have : Ideal.map (MvPolynomial.map φ) I ≤ IL := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span (Set.mem_range_self s)
            exact this (Ideal.mem_map_of_mem _ hg))) x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun a x => by
          rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
          rw [smul_mk_mvQuot]
          dsimp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply]
          rw [map_mul, MvPolynomial.map_C]
          change Ideal.Quotient.mk IL (MvPolynomial.C (φ a) * MvPolynomial.map φ g) =
            φ a • Ideal.Quotient.mk IL (MvPolynomial.map φ g)
          rw [smul_mk_mvQuot] }
      hSu
  let Ψ : (ι →₀ L) →ₗ[L] (SL ⧸ IL) := Finsupp.linearCombination L (fun i => πφ (b i))
  have hπφ_smul : ∀ (c : Aq) (z : Mq), πφ (c • z) = φq c • πφ z := fun c z => by
    obtain ⟨⟨a, s⟩, hc⟩ := IsLocalization.surj S c
    have hs0 : φ s.1 ≠ 0 := (hS_unit s).ne_zero
    have hsmA : ∀ (r : A) (w : Mq), πφ (r • w) = φ r • πφ w := fun r w => by
      dsimp only [πφ]; rw [map_smul]; rfl
    have h1 : φ s.1 • πφ (c • z) = φ a • πφ z := by
      rw [← hsmA, ← algebraMap_smul Aq s.1, smul_smul, mul_comm, hc, algebraMap_smul, hsmA]
    have h2 : φ s.1 * φq c = φ a := by
      have := congrArg φq hc; rwa [map_mul, hφq_eq, hφq_eq, mul_comm] at this
    calc πφ (c • z) = (φ s.1)⁻¹ • (φ s.1 • πφ (c • z)) := by
          rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = (φ s.1)⁻¹ • (φ a • πφ z) := by rw [h1]
      _ = φq c • πφ z := by rw [← h2, smul_smul, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hΨ_Θ₀ : ∀ w : SL, Ψ (Θ₀ w) = Ideal.Quotient.mk IL w := fun w => by
    conv_lhs => rw [MvPolynomial.as_sum w, map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum w, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hm : MvPolynomial.monomial α (w.coeff α) = w.coeff α • MvPolynomial.monomial α 1 := by
      ext β; simp [MvPolynomial.coeff_monomial]
    rw [hm, map_smul, map_smul, show Ideal.Quotient.mk IL (w.coeff α • MvPolynomial.monomial α 1) =
      w.coeff α • Ideal.Quotient.mk IL (MvPolynomial.monomial α 1) from rfl]; congr 1
    have hmon1 : MvPolynomial.monomial α (1 : L) = MvPolynomial.map φ (MvPolynomial.monomial α 1) := by
      simp [MvPolynomial.map_monomial]
    rw [hmon1, hΘ₀_map]
    let z := mkq (MvPolynomial.monomial α 1)
    have h1 : mapF (b.repr z) = ∑ i ∈ (b.repr z).support,
        φq (b.repr z i) • Finsupp.single i 1 := by
      ext j
      simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      split_ifs with hj
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hj, map_zero]
    change Ψ (mapF (b.repr z)) = _
    rw [h1, map_sum]
    have h2 : ∑ i ∈ (b.repr z).support, Ψ (φq (b.repr z i) • Finsupp.single i 1) =
        πφ (∑ i ∈ (b.repr z).support, b.repr z i • b i) := by
      rw [map_sum πφ]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_smul, hπφ_smul]; dsimp only [Ψ]; rw [Finsupp.linearCombination_single, one_smul]
    have hbz : (∑ i ∈ (b.repr z).support, b.repr z i • b i) = z := by
      have hlc := b.linearCombination_repr z
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc; exact hlc
    rw [h2, hbz]
    have hπ1 : ∀ g : SA, πφ (mkq g) = Ideal.Quotient.mk IL (MvPolynomial.map φ g) := fun g =>
      (LocalizedModule.lift_mk (S := S) _ hSu (Ideal.Quotient.mk I g) (1 : S)).trans (by
        have hact := LinearMap.congr_fun (hSu 1).mul_val_inv
          (Ideal.Quotient.mk IL (MvPolynomial.map φ g))
        have hact' : φ (1 : S).1 •
            ((↑(hSu 1).unit⁻¹ : Module.End A (SL ⧸ IL))
              (Ideal.Quotient.mk IL (MvPolynomial.map φ g))) =
            Ideal.Quotient.mk IL (MvPolynomial.map φ g) := hact
        have h1s : φ (1 : S).1 = 1 := map_one φ
        rw [h1s, one_smul] at hact'
        exact hact')
    rw [hπ1]
  exact ⟨Ψ, hΨ_Θ₀⟩

lemma nzd_fiber_of_retract_away {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (δ : MvPolynomial (Fin n) A) (q : A)
    [Module.Free (Localization.Away q)
      (LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))]
    (μ : LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)) →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))
    (hμ_mk : ∀ (g : MvPolynomial (Fin n) A) (s : Submonoid.powers q),
      μ (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) g) s) =
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span (Set.range h)) (δ * g)) s)
    (ρ : LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)) →ₗ[Localization.Away q]
      LocalizedModule (Submonoid.powers q)
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)))
    (hρ_μ : ∀ v, ρ (μ v) = v)
    {L : Type*} [Field L] (φ : A →+* L) (hφq : φ q ≠ 0)
    (f : MvPolynomial (Fin n) L)
    (hf : MvPolynomial.map φ δ * f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) :
    f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let b := Module.Free.chooseBasis Aq Mq
  have hS_unit : ∀ s : S, IsUnit (φ s.1) := by
    rintro ⟨_, k, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr hφq).pow k
  let φq : Aq →+* L := IsLocalization.lift (M := S) hS_unit
  have hφq_eq : ∀ a : A, φq (algebraMap A Aq a) = φ a :=
    IsLocalization.lift_eq (M := S) hS_unit
  let SL := MvPolynomial (Fin n) L
  let IL : Ideal SL := Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))
  let ι := Module.Free.ChooseBasisIndex Aq Mq
  let mkq : SA → Mq := fun g => LocalizedModule.mk (Ideal.Quotient.mk I g) 1
  -- Forward map `Θ : SL ⧸ IL →ₗ[L] (ι →₀ L)` and backward map `Ψ : (ι →₀ L) →ₗ[L] SL ⧸ IL`!
  let mapF : (ι →₀ Aq) → (ι →₀ L) := Finsupp.mapRange φq (map_zero φq)
  have hmapF_add : ∀ x y, mapF (x + y) = mapF x + mapF y := fun x y =>
    Finsupp.mapRange_add (map_add φq) x y
  have hmapF_smul : ∀ (c : Aq) (x : ι →₀ Aq), mapF (c • x) = φq c • mapF x := fun c x => by
    ext i; simp [mapF]
  let Θlin : ((Fin n →₀ ℕ) →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L
      (fun α : Fin n →₀ ℕ => mapF (b.repr (mkq (MvPolynomial.monomial α 1))))
  let Θ₀ : SL →ₗ[L] (ι →₀ L) :=
    { toFun := fun p => Θlin (p.support.sum fun α => MvPolynomial.coeff α p • Finsupp.single α (1 : L))
      map_add' := fun p q => by
        rw [← map_add]; congr 1; ext α
        simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
        rw [MvPolynomial.coeff_add]
        by_cases hp : MvPolynomial.coeff α p = 0 <;>
          by_cases hq : MvPolynomial.coeff α q = 0 <;>
          by_cases hpq : MvPolynomial.coeff α p + MvPolynomial.coeff α q = 0 <;>
          simp [hp, hq, hpq]
      map_smul' := fun c p => by
        dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1; ext α
        simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          MvPolynomial.mem_support_iff]
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hp : MvPolynomial.coeff α p = 0 <;>
          by_cases hcp : c * MvPolynomial.coeff α p = 0 <;>
          simp [hp, hcp] }
  have hΘ₀_map : ∀ g : SA, Θ₀ (MvPolynomial.map φ g) = mapF (b.repr (mkq g)) := fun g => by
    conv_lhs => rw [MvPolynomial.as_sum g, map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum g]
    have hmk_sum : mkq (∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α)) =
        ∑ α ∈ g.support, algebraMap A Aq (g.coeff α) • mkq (MvPolynomial.monomial α 1) := by
      dsimp only [mkq]
      have hms2 : LocalizedModule.mk (Ideal.Quotient.mk I (∑ α ∈ g.support, MvPolynomial.monomial α (g.coeff α))) (1 : S) =
          ∑ α ∈ g.support, LocalizedModule.mk (Ideal.Quotient.mk I (MvPolynomial.monomial α (g.coeff α))) (1 : S) := by
        rw [map_sum]; exact map_sum (LocalizedModule.mkLinearMap S _) _ _
      rw [hms2]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      congr 1
      change _ = Ideal.Quotient.mk I (g.coeff α • MvPolynomial.monomial α 1)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmk_sum, map_sum]
    have hmapF_sum : ∀ (t : Finset (Fin n →₀ ℕ)) (F : (Fin n →₀ ℕ) → (ι →₀ Aq)),
        mapF (∑ α ∈ t, F α) = ∑ α ∈ t, mapF (F α) := fun t F => by
      induction t using Finset.induction_on with
      | empty => ext i; simp [mapF]
      | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
    rw [hmapF_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.map_monomial, map_smul, hmapF_smul, hφq_eq]
    rw [show MvPolynomial.monomial α (φ (g.coeff α)) =
        φ (g.coeff α) • (MvPolynomial.monomial α (1 : L) : SL) by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one],
      map_smul]; congr 1
    change Θlin ((MvPolynomial.monomial α (1 : L)).support.sum fun β =>
      MvPolynomial.coeff β (MvPolynomial.monomial α (1 : L)) • Finsupp.single β (1 : L)) = _
    have hsng : ((MvPolynomial.monomial α (1 : L)).support.sum fun β =>
        MvPolynomial.coeff β (MvPolynomial.monomial α (1 : L)) • Finsupp.single β (1 : L)) =
        Finsupp.single α (1 : L) := by
      ext β; simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsng, Finsupp.linearCombination_single, one_smul]
  let mulQ : SA → ((SA ⧸ I) →ₗ[A] (SA ⧸ I)) := fun p =>
    { toFun := fun x => Ideal.Quotient.mk I p * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun a x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
        have hsq : ∀ f : SA, a • Ideal.Quotient.mk I f =
            Ideal.Quotient.mk I (MvPolynomial.C a * f) := fun f => by
          change Ideal.Quotient.mk I (a • f) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hsq, RingHom.id_apply, ← map_mul, ← map_mul, hsq, mul_left_comm] }
  have hΘ₀_mul_map : ∀ (p : SA) (w : SL),
      Θ₀ (MvPolynomial.map φ p * w) =
        Finsupp.linearCombination L
          (fun i : ι => mapF (b.repr (locModMapAway q (mulQ p) (b i))))
          (Θ₀ w) := fun p w => by
    let Lp : Mq →ₗ[Aq] Mq := locModMapAway q (mulQ p)
    let LpL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
      Finsupp.linearCombination L (fun i => mapF (b.repr (Lp (b i))))
    have hLpL_mapF : ∀ z : Mq, LpL (mapF (b.repr z)) = mapF (b.repr (Lp z)) := fun z => by
      conv_rhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
      have h1 : mapF (b.repr z) = ∑ i ∈ (b.repr z).support,
          φq (b.repr z i) • Finsupp.single i 1 := by
        ext j
        simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        split_ifs with hj
        · rfl
        · rw [Finsupp.notMem_support_iff.mp hj, map_zero]
      rw [h1, map_sum]
      have hmapF_s : ∀ (t : Finset ι) (F : ι → (ι →₀ Aq)),
          mapF (∑ i ∈ t, F i) = ∑ i ∈ t, mapF (F i) := fun t F => by
        induction t using Finset.induction_on with
        | empty => ext i; simp [mapF]
        | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
      rw [hmapF_s]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [LpL, map_smul, hmapF_smul]
    conv_lhs => rw [MvPolynomial.as_sum w, Finset.mul_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hm : MvPolynomial.monomial α (w.coeff α) = w.coeff α • MvPolynomial.monomial α 1 := by
      ext β; simp [MvPolynomial.coeff_monomial]
    rw [hm, mul_smul_comm, map_smul, map_smul, map_smul]; congr 1
    have hmon1 : MvPolynomial.monomial α (1 : L) = MvPolynomial.map φ (MvPolynomial.monomial α 1) := by
      simp [MvPolynomial.map_monomial]
    rw [hmon1, ← map_mul, hΘ₀_map, hΘ₀_map]
    have hLpm : Lp (mkq (MvPolynomial.monomial α 1)) = mkq (p * MvPolynomial.monomial α 1) := by
      dsimp only [Lp, mkq]; rw [locModMapAway_mk]
      change LocalizedModule.mk (Ideal.Quotient.mk I p * _) 1 = _; rw [← map_mul]
    rw [← hLpm]
    exact (hLpL_mapF (mkq (MvPolynomial.monomial α 1))).symm
  have hΘ₀_IL : ∀ w ∈ IL, Θ₀ w = 0 := fun w hw =>
    Submodule.span_induction
      (by rintro _ ⟨s, rfl⟩
          rw [hΘ₀_map]
          have : mkq (h s) = 0 := by
            dsimp only [mkq]
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self s)),
              LocalizedModule.zero_mk]
          simp [this, mapF])
      (map_zero Θ₀)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun u v _ hv => by
        rw [smul_eq_mul]
        -- Decompose `u` into monomials, and reduce by `hΘ₀_mul_map`!
        rw [MvPolynomial.as_sum u, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        have hm : MvPolynomial.monomial α (u.coeff α) * v =
            u.coeff α • (MvPolynomial.map φ (MvPolynomial.monomial α 1) * v) := by
          rw [MvPolynomial.map_monomial, map_one, ← smul_mul_assoc]
          refine congrArg (· * v) ?_
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
        rw [hm, map_smul, hΘ₀_mul_map, hv, map_zero, smul_zero]) hw
  obtain ⟨Ψ, hΨ_Θ₀⟩ := nzd_fiber_psi_leftInv h q b φ hS_unit Θ₀ hΘ₀_map
  -- Apply `ρ_L` to `0 = Θ₀ (δ.map φ * f) = μ_L (Θ₀ f)` to deduce `Θ₀ f = 0`, hence `mk IL f = 0`!
  let μL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L (fun i => mapF (b.repr (μ (b i))))
  let ρL : (ι →₀ L) →ₗ[L] (ι →₀ L) :=
    Finsupp.linearCombination L (fun i => mapF (b.repr (ρ (b i))))
  have hρL_μL : ρL.comp μL = LinearMap.id := Finsupp.lhom_ext' fun i =>
    LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, μL,
        Finsupp.linearCombination_single, one_smul]
      let z := μ (b i)
      change ρL (mapF (b.repr z)) = Finsupp.single i 1
      have h1 : mapF (b.repr z) = ∑ j ∈ (b.repr z).support,
          φq (b.repr z j) • Finsupp.single j 1 := by
        ext t
        simp only [mapF, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        split_ifs with ht
        · rfl
        · rw [Finsupp.notMem_support_iff.mp ht, map_zero]
      have hmapF_s : ∀ (t : Finset ι) (F : ι → (ι →₀ Aq)),
          mapF (∑ j ∈ t, F j) = ∑ j ∈ t, mapF (F j) := fun t F => by
        induction t using Finset.induction_on with
        | empty => ext j; simp [mapF]
        | insert a t hat ih => rw [Finset.sum_insert hat, hmapF_add, ih, Finset.sum_insert hat]
      rw [h1, map_sum]
      have h2 : ∑ j ∈ (b.repr z).support, ρL (φq (b.repr z j) • Finsupp.single j 1) =
          mapF (b.repr (ρ (∑ j ∈ (b.repr z).support, b.repr z j • b j))) := by
        rw [map_sum, map_sum, hmapF_s]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_smul, map_smul, LinearEquiv.map_smul, hmapF_smul]
          dsimp only [ρL]; rw [Finsupp.linearCombination_single, one_smul]
      have hbz : (∑ j ∈ (b.repr z).support, b.repr z j • b j) = z := by
        have hlc := b.linearCombination_repr z
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc; exact hlc
      rw [h2, hbz, show ρ z = b i from hρ_μ (b i), Module.Basis.repr_self]
      ext t; by_cases hit : i = t <;> simp [mapF, hit])
  have hμ_eq : ∀ z : Mq, μ z = locModMapAway q (mulQ δ) z := fun z => by
    induction z using LocalizedModule.induction_on with
    | h x s =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      rw [hμ_mk, locModMapAway_mk]
      change _ = LocalizedModule.mk (Ideal.Quotient.mk I δ * Ideal.Quotient.mk I g) s
      rw [← map_mul]
  have hμf : μL (Θ₀ f) = 0 := by
    have h0 := (hΘ₀_mul_map δ f).symm.trans (hΘ₀_IL _ hf)
    simpa only [μL, hμ_eq] using h0
  have hΘf : Θ₀ f = 0 := by
    calc Θ₀ f = (ρL.comp μL) (Θ₀ f) := (LinearMap.congr_fun hρL_μL (Θ₀ f)).symm
      _ = ρL (μL (Θ₀ f)) := rfl
      _ = 0 := by rw [hμf, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((hΨ_Θ₀ f).symm.trans (by rw [hΘf, map_zero]))

theorem nzd_preserved_away {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (δ : MvPolynomial (Fin n) A)
    (hnzd : ∀ g : MvPolynomial (Fin n) A,
      (∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * (δ * g) ∈ Ideal.span (Set.range h)) →
      ∃ b : A, b ≠ 0 ∧ MvPolynomial.C b * g ∈ Ideal.span (Set.range h)) :
    ∃ q : A, q ≠ 0 ∧
      ∀ {L : Type*} [Field L] (φ : A →+* L), φ q ≠ 0 →
        ∀ f : MvPolynomial (Fin n) L,
          MvPolynomial.map φ δ * f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) →
          f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h s)) := by
  classical
  let SA := MvPolynomial (Fin n) A
  let I : Ideal SA := Ideal.span (Set.range h)
  let Iδ : Ideal SA := I ⊔ Ideal.span ({δ} : Set SA)
  obtain ⟨q₁, hq₁, hfree₁⟩ := cyclic_generic_freeness_away n I
  obtain ⟨q₂, hq₂, hfree₂⟩ := cyclic_generic_freeness_away n Iδ
  let q : A := q₁ * q₂
  have hq0 : q ≠ 0 := mul_ne_zero hq₁ hq₂
  have _ : Module.Free (Localization.Away q) (LocalizedModule (Submonoid.powers q) (SA ⧸ I)) :=
    module_free_away_mul_left q₂ hfree₁
  have _ : Module.Free (Localization.Away q) (LocalizedModule (Submonoid.powers q) (SA ⧸ Iδ)) :=
    module_free_away_mul_right q₁ hfree₂
  let S := Submonoid.powers q
  let Aq := Localization.Away q
  let Mq := LocalizedModule S (SA ⧸ I)
  let Cq := LocalizedModule S (SA ⧸ Iδ)
  -- `Aq`-linear multiplication `μ : Mq →ₗ[Aq] Mq` by `δ` and projection `π : Mq →ₗ[Aq] Cq`!
  let μ₀ : (SA ⧸ I) →ₗ[A] (SA ⧸ I) :=
    { toFun := fun x => Ideal.Quotient.mk I δ * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun a x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
        have hsm_q : ∀ h : SA, a • Ideal.Quotient.mk I h =
            Ideal.Quotient.mk I (MvPolynomial.C a * h) := fun h => by
          change Ideal.Quotient.mk I (a • h) = _
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hsm_q, RingHom.id_apply, ← map_mul, ← map_mul, hsm_q, mul_left_comm] }
  let π₀ : (SA ⧸ I) →ₗ[A] (SA ⧸ Iδ) :=
    Submodule.mapQ I Iδ LinearMap.id le_sup_left
  let μ : Mq →ₗ[Aq] Mq := locModMapAway q μ₀
  let π : Mq →ₗ[Aq] Cq := locModMapAway q π₀
  let b := Module.Free.chooseBasis Aq Mq
  -- `Mq` is free over the domain `Aq` (with `A ↪ Aq`), hence `A`-torsion-free, so `μ` is injective!
  have _ : IsDomain Aq := IsLocalization.isDomain_localization (M := S)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq0))
  have hAq_inj : Function.Injective (algebraMap A Aq) :=
    IsLocalization.injective Aq (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq0))
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    induction u using LocalizedModule.induction_on with | h x sx =>
    rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
    have hu0 : LocalizedModule.mk (μ₀ (Ideal.Quotient.mk I g)) sx = 0 :=
      (locModMapAway_mk q μ₀ _ sx).symm.trans (LinearMap.mem_ker.mp hu)
    rw [← LocalizedModule.zero_mk (1 : S)] at hu0
    rcases LocalizedModule.mk_eq.mp hu0 with ⟨⟨_, k, rfl⟩, hk⟩
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hk
    have hmem : MvPolynomial.C (q ^ k) * (δ * g) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk I ((q ^ k) • (δ * g)) = 0 at hk
      rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hk)
    obtain ⟨a, ha0, haI⟩ := hnzd g ⟨q ^ k, pow_ne_zero k hq0, hmem⟩
    have ha_smul : algebraMap A Aq a •
        (LocalizedModule.mk (Ideal.Quotient.mk I g) sx : Mq) = 0 := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      have : a • Ideal.Quotient.mk I g = 0 := by change Ideal.Quotient.mk I (a • g) = 0; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr haI
      rw [this, LocalizedModule.zero_mk]
    have haq0 : algebraMap A Aq a ≠ 0 := fun h => ha0 (hAq_inj (h.trans (map_zero _).symm))
    exact b.repr.injective (Finsupp.ext fun i => by
      have := congrArg (fun w => b.repr w i) ha_smul
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      simpa using (mul_eq_zero.mp this).resolve_left haq0)
  have hπ_surj : Function.Surjective π := fun w => by
    induction w using LocalizedModule.induction_on with | h y sy =>
    rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
    exact ⟨LocalizedModule.mk (Ideal.Quotient.mk I g) sy, locModMapAway_mk q π₀ _ sy⟩
  have hexact : LinearMap.ker π = LinearMap.range μ := by
    ext u; constructor
    · intro hu
      induction u using LocalizedModule.induction_on with | h x sx =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      have hu0 : LocalizedModule.mk (π₀ (Ideal.Quotient.mk I g)) sx = 0 :=
        (locModMapAway_mk q π₀ _ sx).symm.trans (LinearMap.mem_ker.mp hu)
      rw [← LocalizedModule.zero_mk (1 : S)] at hu0
      rcases LocalizedModule.mk_eq.mp hu0 with ⟨sz, hsz⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def] at hsz
      have hmem : MvPolynomial.C sz.1 * g ∈ Iδ := Ideal.Quotient.eq_zero_iff_mem.mp (by
        change Ideal.Quotient.mk Iδ (sz.1 • g) = 0 at hsz
        rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hsz)
      rcases Submodule.mem_sup.mp hmem with ⟨f₁, hf₁, f₂, hf₂, hf12⟩
      rcases Ideal.mem_span_singleton.mp hf₂ with ⟨w, rfl⟩
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk I w) (sz * sx), ?_⟩
      rw [locModMapAway_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
      rw [mul_comm sz.1 sx.1, mul_smul]
      refine congrArg (sx.1 • ·) ?_
      change Ideal.Quotient.mk I (δ * w) = Ideal.Quotient.mk I (sz.1 • g)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      refine Ideal.Quotient.eq.mpr ?_
      have : δ * w - MvPolynomial.C sz.1 * g = -f₁ := by
        calc δ * w - MvPolynomial.C sz.1 * g = δ * w - (f₁ + δ * w) := by rw [hf12]
          _ = -f₁ := by ring
      change δ * w - MvPolynomial.C sz.1 * g ∈ I
      rw [this]; exact I.neg_mem hf₁
    · rintro ⟨v, rfl⟩
      induction v using LocalizedModule.induction_on with | h x sx =>
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      change π (μ (LocalizedModule.mk (Ideal.Quotient.mk I g) sx)) = 0
      have hev : π (μ (LocalizedModule.mk (Ideal.Quotient.mk I g) sx)) =
          LocalizedModule.mk (Ideal.Quotient.mk Iδ (δ * g)) sx := by
        rw [locModMapAway_mk, locModMapAway_mk]; rfl
      have h0 : Ideal.Quotient.mk Iδ (δ * g) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
      rw [hev, h0, LocalizedModule.zero_mk]
  -- Since `Cq` is free (hence projective), `Mq = range μ ⊕ s(Cq)`, so `μ` has an `Aq`-linear left inverse `ρ`!
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπ_sec : ∀ w, π (sec w) = w := fun w => LinearMap.congr_fun hsec w
  have hret_ex : ∀ z : Mq, ∃! v : Mq, μ v = z - sec (π z) := fun z => by
    have hk : z - sec (π z) ∈ LinearMap.range μ := by
      rw [← hexact, LinearMap.mem_ker, map_sub, hπ_sec, sub_self]
    rcases hk with ⟨v, hv⟩
    exact ⟨v, hv, fun v' hv' => hμ_inj (hv'.trans hv.symm)⟩
  let ρ : Mq →ₗ[Aq] Mq :=
    { toFun := fun z => (hret_ex z).exists.choose
      map_add' := fun z₁ z₂ => (hret_ex (z₁ + z₂)).unique (hret_ex (z₁ + z₂)).exists.choose_spec (by
        rw [map_add, (hret_ex z₁).exists.choose_spec, (hret_ex z₂).exists.choose_spec,
          map_add, map_add]; abel)
      map_smul' := fun c z => (hret_ex (c • z)).unique (hret_ex (c • z)).exists.choose_spec (by
        rw [map_smul, (hret_ex z).exists.choose_spec, map_smul, map_smul, smul_sub]; rfl) }
  have hρ_μ : ∀ v : Mq, ρ (μ v) = v := fun v =>
    (hret_ex (μ v)).unique (hret_ex (μ v)).exists.choose_spec (by
      have h0 : π (μ v) = 0 := LinearMap.mem_ker.mp (hexact ▸ ⟨v, rfl⟩)
      rw [h0, map_zero, sub_zero])
  -- Specialize the split injection `(μ, ρ)` along any `φ : A →+* L` with `φ q ≠ 0`!
  exact ⟨q, hq0, fun {L} _ φ hφq f hf =>
    nzd_fiber_of_retract_away h δ q μ (fun g s => locModMapAway_mk q μ₀ g s) ρ hρ_μ φ hφq f hf⟩
/-! #### Spreading out prime ideals, radical equidimensional decompositions, and singular loci -/

lemma clear_denom_mvPoly {A σ : Type*} [CommRing A] [IsDomain A]
    (f : MvPolynomial σ (FractionRing A)) :
    ∃ (a : A) (g : MvPolynomial σ A), a ≠ 0 ∧
      MvPolynomial.C (algebraMap A (FractionRing A) a) * f =
        MvPolynomial.map (algebraMap A (FractionRing A)) g := by
  classical
  let K := FractionRing A
  have hden : ∀ s : σ →₀ ℕ, ∃ (r d : A), d ≠ 0 ∧
      algebraMap A K d * f.coeff s = algebraMap A K r := fun s => by
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) (f.coeff s)
    exact ⟨r, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rwa [mul_comm]⟩
  choose nr dn hdn hdeq using hden
  let a : A := ∏ s ∈ f.support, dn s
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hdn s
  have hmul : ∀ s ∈ f.support, ∃ c : A,
      algebraMap A K a * f.coeff s = algebraMap A K c := fun s hs => by
    rcases Finset.dvd_prod_of_mem dn hs with ⟨q, hq⟩
    refine ⟨q * nr s, ?_⟩
    change algebraMap A K (∏ i ∈ f.support, dn i) * _ = _
    rw [hq, map_mul, mul_comm (algebraMap A K (dn s)), mul_assoc, hdeq s, ← map_mul]
  choose ca hca using hmul
  refine ⟨a, ∑ s ∈ f.support, MvPolynomial.monomial s
    (if hs : s ∈ f.support then ca s hs else 0), ha0, ?_⟩
  ext s
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ f.support
  · rw [Finset.sum_eq_single s (fun t _ ht => if_neg ht) (fun h => absurd hs h),
      if_pos rfl, dif_pos hs, hca s hs]
  · rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = s => hs (h ▸ ht))),
      MvPolynomial.notMem_support_iff.mp hs, mul_zero, map_zero]

lemma clear_denom_poly_mvPoly {A : Type*} [CommRing A] [IsDomain A] {k : ℕ}
    (P : Polynomial (MvPolynomial (Fin k) (FractionRing A))) :
    ∃ (a : A) (Q : Polynomial (MvPolynomial (Fin k) A)), a ≠ 0 ∧
      Polynomial.C (MvPolynomial.C (algebraMap A (FractionRing A) a)) * P =
        Q.map (MvPolynomial.map (algebraMap A (FractionRing A))) := by
  classical
  choose da ga hda hga using fun d : ℕ => clear_denom_mvPoly (P.coeff d)
  let a : A := ∏ d ∈ Finset.range (P.natDegree + 1), da d
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hda d
  have hmul : ∀ d ∈ Finset.range (P.natDegree + 1), ∃ g : MvPolynomial (Fin k) A,
      MvPolynomial.C (algebraMap A (FractionRing A) a) * P.coeff d =
        MvPolynomial.map (algebraMap A (FractionRing A)) g := fun d hd => by
    rcases Finset.dvd_prod_of_mem da hd with ⟨q, hq⟩
    refine ⟨MvPolynomial.C q * ga d, ?_⟩
    change MvPolynomial.C (algebraMap A _ (∏ i ∈ Finset.range (P.natDegree + 1), da i)) * _ = _
    rw [hq, map_mul, MvPolynomial.C_mul, mul_comm (MvPolynomial.C (algebraMap A _ (da d))),
      mul_assoc, hga d, map_mul, MvPolynomial.map_C]
  choose G hG using hmul
  refine ⟨a, ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.monomial d
    (if hd : d ∈ Finset.range (P.natDegree + 1) then G d hd else 0), ha0, Polynomial.ext fun d => ?_⟩
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hd : d ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single d (fun t _ ht => if_neg ht) (fun h => absurd hd h),
      if_pos rfl, dif_pos hd, hG d hd]
  · have hgt : P.natDegree < d := by rw [Finset.mem_range] at hd; omega
    rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = d => hd (h ▸ ht))),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, map_zero]

lemma clear_denom_poly_ring {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial (FractionRing R)) :
    ∃ (d : R) (Q : Polynomial R), d ≠ 0 ∧
      Polynomial.C (algebraMap R (FractionRing R) d) * P = Q.map (algebraMap R (FractionRing R)) := by
  classical
  let E := FractionRing R
  have hci : ∀ i : ℕ, ∃ (r d : R), d ≠ 0 ∧
      algebraMap R E d * P.coeff i = algebraMap R E r := fun i => by
    obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) (P.coeff i)
    exact ⟨r, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, by rwa [mul_comm]⟩
  choose nr dn hdn hdeq using hci
  let d : R := ∏ i ∈ Finset.range (P.natDegree + 1), dn i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdn i
  have hmul : ∀ i ∈ Finset.range (P.natDegree + 1), ∃ c : R,
      algebraMap R E d * P.coeff i = algebraMap R E c := fun i hi => by
    rcases Finset.dvd_prod_of_mem dn hi with ⟨q, hq⟩
    refine ⟨q * nr i, ?_⟩
    change algebraMap R E (∏ j ∈ Finset.range (P.natDegree + 1), dn j) * _ = _
    rw [hq, map_mul, mul_comm (algebraMap R E (dn i)), mul_assoc, hdeq i, ← map_mul]
  choose cr hcr using hmul
  refine ⟨d, ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i
    (if hi : i ∈ Finset.range (P.natDegree + 1) then cr i hi else 0), hd0, Polynomial.ext fun i => ?_⟩
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single i (fun t _ ht => if_neg ht) (fun h => absurd hi h),
      if_pos rfl, dif_pos hi, hcr i hi]
  · have hgt : P.natDegree < i := by rw [Finset.mem_range] at hi; omega
    rw [Finset.sum_eq_zero (fun t ht => if_neg (fun h : t = i => hi (h ▸ ht))),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, map_zero]

lemma clear_denom_mem_span {A : Type*} [CommRing A] [IsDomain A] {n u : ℕ}
    (h : Fin u → MvPolynomial (Fin n) A) (g : MvPolynomial (Fin n) A)
    (hmem : MvPolynomial.map (algebraMap A (FractionRing A)) g ∈
      Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A (FractionRing A)) (h s))) :
    ∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * g ∈ Ideal.span (Set.range h) := by
  classical
  let K := FractionRing A
  have hinj : Function.Injective (MvPolynomial.map (algebraMap A K) :
      MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) K) := fun p₁ p₂ hp => by
    ext s; exact IsFractionRing.injective A K (by
      simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff s) hp)
  suffices hgen : ∀ p ∈ Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A K) (h s)),
      ∃ (a : A) (w : MvPolynomial (Fin n) A), a ≠ 0 ∧ w ∈ Ideal.span (Set.range h) ∧
        MvPolynomial.C (algebraMap A K a) * p = MvPolynomial.map (algebraMap A K) w by
    obtain ⟨a, w, ha0, hw, heq⟩ := hgen _ hmem
    have hwg : MvPolynomial.C a * g = w := hinj (by rw [map_mul, MvPolynomial.map_C]; exact heq)
    exact ⟨a, ha0, hwg.symm ▸ hw⟩
  intro p hp
  refine Submodule.span_induction
    (by rintro _ ⟨s, rfl⟩; exact ⟨1, h s, one_ne_zero, Ideal.subset_span ⟨s, rfl⟩, by simp⟩)
    ⟨1, 0, one_ne_zero, Ideal.zero_mem _, by simp⟩
    (fun _ _ _ _ ⟨a₁, w₁, ha₁, hw₁, h1⟩ ⟨a₂, w₂, ha₂, hw₂, h2⟩ =>
      ⟨a₁ * a₂, MvPolynomial.C a₂ * w₁ + MvPolynomial.C a₁ * w₂, mul_ne_zero ha₁ ha₂,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw₁) (Ideal.mul_mem_left _ _ hw₂), by
          simp only [map_add, map_mul, MvPolynomial.map_C]
          rw [← h1, ← h2]; ring⟩)
    (fun r _ _ ⟨a, w, ha, hw, h1⟩ => by
      obtain ⟨b, rb, hb, hrb⟩ := clear_denom_mvPoly r
      refine ⟨b * a, rb * w, mul_ne_zero hb ha, Ideal.mul_mem_left _ _ hw, ?_⟩
      rw [smul_eq_mul, map_mul, MvPolynomial.C_mul, map_mul]
      linear_combination MvPolynomial.C (algebraMap A K b) * r * h1 + MvPolynomial.map (algebraMap A K) w * hrb) hp

noncomputable def substPolyHomog {R : Type*} [CommRing R] {n : ℕ}
    (Δ : R) (P : Fin n → Polynomial R) (D : ℕ) (f : MvPolynomial (Fin n) R) : Polynomial R :=
  ∑ s ∈ f.support,
    Polynomial.C (f.coeff s * Δ ^ (D - s.sum (fun _ e => e))) * ∏ i : Fin n, (P i) ^ (s i)

lemma substPolyHomog_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (Δ : R) (P : Fin n → Polynomial R) (D : ℕ) (f : MvPolynomial (Fin n) R) :
    (substPolyHomog Δ P D f).map φ =
      substPolyHomog (φ Δ) (fun i => (P i).map φ) D (MvPolynomial.map φ f) := by
  classical
  dsimp only [substPolyHomog]; rw [Polynomial.map_sum]
  have hsub : (MvPolynomial.map φ f).support ⊆ f.support := fun s hs => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
    exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by rw [h0, map_zero])
  rw [Finset.sum_subset hsub (fun s _ hns => by
    rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul, map_zero, zero_mul])]
  exact Finset.sum_congr rfl fun s _ => by simp [MvPolynomial.coeff_map, Polynomial.map_prod]

lemma substPolyHomog_eval {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (ι : R →+* S) (Δ : R) (P : Fin n → Polynomial R) (D : ℕ)
    (f : MvPolynomial (Fin n) R) (hD : f.totalDegree ≤ D)
    (y : S) (x : Fin n → S) (hx : ∀ i, ι Δ * x i = Polynomial.eval₂ ι y (P i)) :
    Polynomial.eval₂ ι y (substPolyHomog Δ P D f) =
      ι Δ ^ D * MvPolynomial.eval₂ ι x f := by
  classical
  dsimp only [substPolyHomog]; rw [Polynomial.eval₂_finsetSum]
  conv_rhs => rw [MvPolynomial.as_sum f, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsD : s.sum (fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hs).trans hD
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finsetProd,
    MvPolynomial.eval₂_monomial]
  have h1 : s.sum (fun _ e => e) = ∑ i : Fin n, s i := by
    rw [Finsupp.sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  have h2 : s.prod (fun i e => x i ^ e) = ∏ i : Fin n, x i ^ s i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _)
      fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]
  have hprod : ∏ i : Fin n, Polynomial.eval₂ ι y ((P i) ^ s i) =
      ι Δ ^ (s.sum (fun _ e => e)) * s.prod (fun i e => x i ^ e) := by
    rw [h1, h2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.eval₂_pow, ← mul_pow, hx i]
  rw [hprod, map_mul, map_pow]
  have hexp : D = (D - s.sum (fun _ e => e)) + s.sum (fun _ e => e) := by omega
  conv_rhs => rw [hexp, pow_add]
  ring

lemma poly_pseudo_div {R : Type*} [CommRing R] {μ : Polynomial R} {d : ℕ} {l : R}
    (hd : 0 < d) (hl : μ.coeff d = l) (hhi : ∀ j, d < j → μ.coeff j = 0) (f : Polynomial R) :
    ∃ (m : ℕ) (q r : Polynomial R),
      Polynomial.C (l ^ m) * f = q * μ + r ∧ ∀ j, d ≤ j → r.coeff j = 0 := by
  have _ := hd
  suffices hstep : ∀ (N : ℕ) (g : Polynomial R), (∀ j, N ≤ j → g.coeff j = 0) →
      ∃ (m : ℕ) (q r : Polynomial R),
        Polynomial.C (l ^ m) * g = q * μ + r ∧ ∀ j, d ≤ j → r.coeff j = 0 from
    hstep (f.natDegree + 1) f (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  intro N; induction N with
  | zero => intro g hg; exact ⟨0, 0, g, by simp, fun j _ => hg j (Nat.zero_le j)⟩
  | succ N ih =>
    intro g hg
    by_cases hNd : N < d
    · exact ⟨0, 0, g, by simp, fun j hj => hg j (by omega)⟩
    · push Not at hNd
      let g' : Polynomial R :=
        Polynomial.C l * g - Polynomial.monomial (N - d) (g.coeff N) * μ
      have hg' : ∀ j, N ≤ j → g'.coeff j = 0 := fun j hj => by
        dsimp only [g']
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [if_pos (by omega), show N - (N - d) = d by omega, hl, mul_comm, sub_self]
        · rw [hg j (by omega), mul_zero, zero_sub, neg_eq_zero]
          split_ifs with hle
          · rw [hhi (j - (N - d)) (by omega), mul_zero]
          · exact mul_zero _
      obtain ⟨m, q, r, hqr, hr⟩ := ih g' hg'
      refine ⟨m + 1, q + Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N), r, ?_, hr⟩
      have hmul : Polynomial.C (l ^ m) * g' = Polynomial.C (l ^ (m + 1)) * g -
          Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N) * μ := by
        dsimp only [g']; simp only [pow_succ, Polynomial.C_mul]; ring
      calc Polynomial.C (l ^ (m + 1)) * g
          = Polynomial.C (l ^ m) * g' +
            Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N) * μ := by
              rw [hmul]; ring
        _ = (q + Polynomial.C (l ^ m) * Polynomial.monomial (N - d) (g.coeff N)) * μ + r := by
              rw [hqr]; ring

lemma dvd_of_dvd_sq_of_coprime_deriv {F : Type*} [Field F] {μ : Polynomial F}
    (hcop : IsCoprime μ μ.derivative) {p : Polynomial F} (hp2 : μ ∣ p ^ 2) : μ ∣ p := by
  by_cases hμ0 : μ = 0
  · subst hμ0; rw [eq_zero_of_pow_eq_zero (zero_dvd_iff.mp hp2)]
  · have hsqf : Squarefree μ := fun r hr => by
      by_contra hnu
      obtain ⟨π, hπ_irr, hπr⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun hr0 => hμ0 (by subst hr0; simpa using hr))
      rcases (mul_dvd_mul hπr hπr).trans hr with ⟨w, hw⟩
      have hπ_der : π ∣ μ.derivative := by
        rw [hw, Polynomial.derivative_mul, Polynomial.derivative_mul]
        exact dvd_add
          (dvd_mul_of_dvd_left
            (dvd_add (dvd_mul_of_dvd_right dvd_rfl _) (dvd_mul_of_dvd_left dvd_rfl _)) _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _)
      have hπ_μ : π ∣ μ := hw ▸ dvd_mul_of_dvd_left (dvd_mul_right π π) w
      rcases hcop with ⟨u, v, huv⟩
      exact hπ_irr.not_isUnit (isUnit_of_dvd_one
        (huv ▸ dvd_add (dvd_mul_of_dvd_right hπ_μ u) (dvd_mul_of_dvd_right hπ_der v)))
    classical
    let g := EuclideanDomain.gcd μ p
    rcases EuclideanDomain.gcd_dvd_left μ p with ⟨μ₁, hμ₁⟩
    rcases EuclideanDomain.gcd_dvd_right μ p with ⟨p₁, hp₁⟩
    have hg0 : g ≠ 0 := fun h0 => hμ0 (by change μ = g * μ₁ at hμ₁; rw [h0, zero_mul] at hμ₁; exact hμ₁)
    have hcop1 : IsCoprime μ₁ p₁ := by
      have hbez : g = μ * EuclideanDomain.gcdA μ p + p * EuclideanDomain.gcdB μ p :=
        EuclideanDomain.gcd_eq_gcd_ab μ p
      refine ⟨EuclideanDomain.gcdA μ p, EuclideanDomain.gcdB μ p, mul_left_cancel₀ hg0 ?_⟩
      change μ = g * μ₁ at hμ₁; change p = g * p₁ at hp₁
      calc g * (EuclideanDomain.gcdA μ p * μ₁ + EuclideanDomain.gcdB μ p * p₁)
          = (g * μ₁) * EuclideanDomain.gcdA μ p + (g * p₁) * EuclideanDomain.gcdB μ p := by ring
        _ = g * 1 := by rw [← hμ₁, ← hp₁, ← hbez, mul_one]
    have hdvd : μ₁ ∣ p₁ ^ 2 * g := by
      rcases hp2 with ⟨c, hc⟩
      change μ = g * μ₁ at hμ₁; change p = g * p₁ at hp₁
      refine ⟨c, mul_left_cancel₀ hg0 ?_⟩
      symm
      calc g * (μ₁ * c) = μ * c := by rw [← mul_assoc, ← hμ₁]
        _ = p ^ 2 := hc.symm
        _ = g * (p₁ ^ 2 * g) := by rw [hp₁]; ring
    have hμ₁_u : IsUnit μ₁ := hsqf μ₁ (by
      change μ = g * μ₁ at hμ₁; rw [hμ₁]
      exact mul_dvd_mul_right ((hcop1.pow_right (n := 2)).dvd_of_dvd_mul_left hdvd) μ₁)
    exact (show Associated g μ from ⟨hμ₁_u.unit, hμ₁.symm⟩).symm.dvd.trans ⟨p₁, hp₁⟩

lemma not_mem_minimalPrimes_of_nzd {S : Type*} [CommRing S] {I : Ideal S}
    {r : S} (hnzd : ∀ g : S, r * g ∈ I → g ∈ I)
    {Q : Ideal S} (hQ : Q ∈ I.minimalPrimes) : r ∉ Q := by
  intro hrQ
  have hQp : Q.IsPrime := hQ.1.1
  let M : Submonoid S :=
    { carrier := {m | ∃ (k : ℕ) (s : S), s ∉ Q ∧ m = r ^ k * s}
      one_mem' := ⟨0, 1, hQp.one_notMem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, s₁, hs₁, rfl⟩ ⟨k₂, s₂, hs₂, rfl⟩
        exact ⟨k₁ + k₂, s₁ * s₂, fun hm => (hQp.mem_or_mem hm).elim hs₁ hs₂, by rw [pow_add]; ring⟩ }
  have hdisj : Disjoint (M : Set S) (I : Set S) := Set.disjoint_left.mpr fun m ⟨k, s, hs, hm_eq⟩ hm => by
    rw [hm_eq] at hm
    have hpow : ∀ t : ℕ, r ^ t * s ∈ I → s ∈ I := fun t => by
      induction t with
      | zero => simp
      | succ t ih => exact fun h => ih (hnzd _ (by rwa [pow_succ', mul_assoc] at h))
    exact hs (hQ.1.2 (hpow k hm))
  obtain ⟨P, hIP, hPp, hPM⟩ := Ideal.exists_le_prime_disjoint I M hdisj.symm
  have hPQ : P ≤ Q := fun x hx => Classical.byContradiction fun hxQ =>
    Set.disjoint_left.mp hPM hx (show x ∈ M from ⟨0, x, hxQ, by simp⟩)
  exact Set.disjoint_left.mp hPM (hQ.2 ⟨hIP, hPp⟩ hPQ hrQ)
    (show r ∈ M from ⟨1, 1, hQp.one_notMem, by simp⟩)

/-- Spreading out a proper prime ideal `𝔭 ⊆ K[X_0, ..., X_{n-1}]` (`K = FractionRing A`, `A` a
`CharZero` integral domain) into equidimensional radical fibres over `D(q) ⊆ Spec A`. -/
lemma mvPoly_totalDegree_map {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_le fun s hs => Finset.le_sup (f := fun t => t.sum fun _ e => e)
    (MvPolynomial.mem_support_iff.mpr fun h0 =>
      MvPolynomial.mem_support_iff.mp hs (by rw [MvPolynomial.coeff_map, h0, map_zero]))

noncomputable def substPolyHomogC {A : Type*} [CommRing A] {n k : ℕ}
    (Δ : MvPolynomial (Fin k) A) (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) : Polynomial (MvPolynomial (Fin k) A) :=
  substPolyHomog Δ P D (MvPolynomial.map MvPolynomial.C f)

lemma substPolyHomogC_map {A B : Type*} [CommRing A] [CommRing B] {n k : ℕ}
    (φ : A →+* B) (Δ : MvPolynomial (Fin k) A)
    (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) :
    (substPolyHomogC Δ P D f).map (MvPolynomial.map φ) =
      substPolyHomogC (MvPolynomial.map φ Δ) (fun i => (P i).map (MvPolynomial.map φ))
        D (MvPolynomial.map φ f) := by
  dsimp only [substPolyHomogC]
  rw [substPolyHomog_map, MvPolynomial.map_map, MvPolynomial.map_map]
  have hcomp : (MvPolynomial.map φ : MvPolynomial (Fin k) A →+* MvPolynomial (Fin k) B).comp
      MvPolynomial.C = MvPolynomial.C.comp φ := RingHom.ext (MvPolynomial.map_C φ)
  rw [hcomp]

lemma substPolyHomogC_eval {A S : Type*} [CommRing A] [CommRing S] {n k : ℕ}
    (ι : MvPolynomial (Fin k) A →+* S) (Δ : MvPolynomial (Fin k) A)
    (P : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (D : ℕ) (f : MvPolynomial (Fin n) A) (hD : f.totalDegree ≤ D)
    (y : S) (x : Fin n → S) (hx : ∀ i, ι Δ * x i = Polynomial.eval₂ ι y (P i)) :
    Polynomial.eval₂ ι y (substPolyHomogC Δ P D f) =
      ι Δ ^ D * MvPolynomial.eval₂ (ι.comp MvPolynomial.C) x f := by
  dsimp only [substPolyHomogC]
  rw [substPolyHomog_eval ι Δ P D (MvPolynomial.map MvPolynomial.C f)
    ((mvPoly_totalDegree_map _ _).trans hD) y x hx, MvPolynomial.eval₂_map]

lemma isNoetherEquidim_of_evS_ker {n k : ℕ} (hkn : k ≤ n)
    (I'φ : Ideal (MvPolynomial (Fin n) Qbar))
    (cM : Fin n → Qbar) (Mφ : Fin n → Polynomial (MvPolynomial (Fin k) Qbar)) (dM : Fin n → ℕ)
    (hcM : ∀ i : Fin n, cM i ≠ 0)
    (hMφ_lead : ∀ i : Fin n,
      (Mφ i).coeff (dM i) = MvPolynomial.C (cM i) ∧ ∀ j, dM i < j → (Mφ i).coeff j = 0)
    (hMφ_mem : ∀ i : Fin n,
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (Mφ i) ∈ I'φ)
    {Fφ : Type*} [Field Fφ] [Algebra (MvPolynomial (Fin k) Qbar) Fφ]
    [IsFractionRing (MvPolynomial (Fin k) Qbar) Fφ]
    (μF : Polynomial Fφ) (hcop_μF : IsCoprime μF μF.derivative)
    (evS : MvPolynomial (Fin n) Qbar →+*
      (Polynomial Fφ ⧸ Ideal.span ({μF} : Set (Polynomial Fφ))))
    (hevS_first : ∀ r : MvPolynomial (Fin k) Qbar,
      evS (firstMvEmb hkn r) =
        Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))
          (Polynomial.C (algebraMap (MvPolynomial (Fin k) Qbar) Fφ r)))
    (hker_evS : ∀ f : MvPolynomial (Fin n) Qbar, evS f = 0 ↔ f ∈ I'φ) :
    IsNoetherEquidim I'φ k := by
  let Rφ := MvPolynomial (Fin k) Qbar
  let Sφ := MvPolynomial (Fin n) Qbar
  let Jμ : Ideal (Polynomial Fφ) := Ideal.span ({μF} : Set (Polynomial Fφ))
  have hFφ_nz : ∀ {r : Rφ}, r ≠ 0 → algebraMap Rφ Fφ r ≠ 0 := fun hr =>
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Rφ Fφ)
      (mem_nonZeroDivisors_of_ne_zero hr)
  have hpow2 : ∀ r : ℕ, ∀ p : Polynomial Fφ, μF ∣ p ^ (2 ^ r) → μF ∣ p := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      intro p hp
      exact ih p (dvd_of_dvd_sq_of_coprime_deriv hcop_μF
        (by rwa [← pow_mul, show 2 ^ r * 2 = 2 ^ (r + 1) by ring]))
  have hI'φ_rad : I'φ.IsRadical := fun f ⟨m, hfm⟩ => by
    rcases Ideal.Quotient.mk_surjective (evS f) with ⟨pf, hpf⟩
    have hpfm : Ideal.Quotient.mk Jμ (pf ^ m) = 0 := by
      rw [map_pow, hpf, ← map_pow]; exact (hker_evS _).mpr hfm
    have hdvd_m : μF ∣ pf ^ m :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpfm)
    have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    have hsp : 2 ^ m = m + (2 ^ m - m) := by omega
    have hdvd_2m : μF ∣ pf ^ (2 ^ m) := by
      rw [hsp, pow_add]; exact dvd_mul_of_dvd_left hdvd_m _
    exact (hker_evS f).mp (by
      rw [← hpf]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hpow2 m pf hdvd_2m)))
  have hRφ_nzd : ∀ r : Rφ, r ≠ 0 → ∀ f : Sφ, firstMvEmb hkn r * f ∈ I'φ → f ∈ I'φ :=
    fun r hr f hf => by
      have h0 : evS (firstMvEmb hkn r * f) = 0 := (hker_evS _).mpr hf
      rw [map_mul, hevS_first] at h0
      rcases Ideal.Quotient.mk_surjective (evS f) with ⟨pf, hpf⟩
      have hprod : Ideal.Quotient.mk Jμ (Polynomial.C (algebraMap Rφ Fφ r) * pf) = 0 := by
        rwa [map_mul, hpf]
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hprod) with ⟨w, hw⟩
      have hdvd_pf : μF ∣ pf := ⟨Polynomial.C (algebraMap Rφ Fφ r)⁻¹ * w, by
        have hc : ∀ a b c : Polynomial Fφ, a * (b * c) = b * (a * c) := fun _ _ _ => by ring
        rw [hc, ← hw, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (hFφ_nz hr),
          map_one, one_mul]⟩
      exact (hker_evS f).mp (by
        rw [← hpf]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_pf))
  have hI'φ_int : ∀ Q : Ideal Sφ, I'φ ≤ Q →
      (((Ideal.Quotient.mkₐ Qbar Q).comp (firstMvEmb hkn)).toRingHom).IsIntegral :=
    fun Q hIQ z => by
      let ψ : Rφ →ₐ[Qbar] (Sφ ⧸ Q) := (Ideal.Quotient.mkₐ Qbar Q).comp (firstMvEmb hkn)
      let _ : Algebra Rφ (Sφ ⧸ Q) := ψ.toRingHom.toAlgebra
      rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : Ideal.Quotient.mk Q (MvPolynomial.C c) = ψ (MvPolynomial.C c) := by
          change _ = Ideal.Quotient.mk Q (MvPolynomial.rename (Fin.castLE hkn) (MvPolynomial.C c))
          rw [MvPolynomial.rename_C]
        rw [this]; exact RingHom.isIntegralElem_map ψ.toRingHom
      | add f₁ f₂ h1 h2 => rw [map_add]; exact RingHom.IsIntegralElem.add ψ.toRingHom h1 h2
      | mul_X f i hf =>
        rw [map_mul]; refine RingHom.IsIntegralElem.mul ψ.toRingHom hf ?_
        let Pi : Polynomial Rφ := Polynomial.C (MvPolynomial.C (cM i)⁻¹) * Mφ i
        have hce : Pi.coeff (dM i) = 1 := by
          dsimp only [Pi]
          rw [Polynomial.coeff_C_mul, (hMφ_lead i).1, ← MvPolynomial.C_mul,
            inv_mul_cancel₀ (hcM i), map_one]
        have hPi_mon : Pi.Monic := by
          have hdeg : Pi.natDegree = dM i := le_antisymm
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
              simp [Pi, (hMφ_lead i).2 d hd])
            (Polynomial.le_natDegree_of_ne_zero (by rw [hce]; exact one_ne_zero))
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hce]
        refine ⟨Pi, hPi_mon, ?_⟩
        change Polynomial.eval₂ ((Ideal.Quotient.mk Q).comp (firstMvEmb hkn).toRingHom)
          (Ideal.Quotient.mk Q (MvPolynomial.X i))
          (Polynomial.C (MvPolynomial.C (cM i)⁻¹) * Mφ i) = 0
        rw [← Polynomial.hom_eval₂, Polynomial.eval₂_mul, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ (hMφ_mem i)), mul_zero]
  exact ⟨hI'φ_rad, fun Q hQ => ⟨(Ideal.Quotient.mkₐ Qbar Q).comp (firstMvEmb hkn),
    (injective_iff_map_eq_zero _).mpr fun r hr => Classical.byContradiction fun hr0 =>
      not_mem_minimalPrimes_of_nzd (hRφ_nzd r hr0) hQ (Ideal.Quotient.eq_zero_iff_mem.mp hr),
    hI'φ_int Q hQ.1.2⟩⟩

lemma evS_ker_eq_span {n k : ℕ} (hkn : k ≤ n)
    (I'φ : Ideal (MvPolynomial (Fin n) Qbar))
    (yφ : MvPolynomial (Fin n) Qbar)
    (Δμφ ΔPφ : MvPolynomial (Fin k) Qbar) (hΔμφ : Δμφ ≠ 0)
    (hΔμ_nzd : ∀ (m : ℕ) (f : MvPolynomial (Fin n) Qbar),
      firstMvEmb hkn Δμφ ^ m * f ∈ I'φ → f ∈ I'φ)
    (hΔP_nzd : ∀ (m : ℕ) (f : MvPolynomial (Fin n) Qbar),
      firstMvEmb hkn ΔPφ ^ m * f ∈ I'φ → f ∈ I'φ)
    (μRφ : Polynomial (MvPolynomial (Fin k) Qbar)) (dμ : ℕ) (hdμ : 0 < dμ)
    (hμRφ_lead : μRφ.coeff dμ = Δμφ ∧ ∀ j, dμ < j → μRφ.coeff j = 0)
    (hμ_in_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ μRφ ∈ I'φ)
    (Pφ : Fin n → Polynomial (MvPolynomial (Fin k) Qbar))
    (hP_in_I' : ∀ i : Fin n,
      firstMvEmb hkn ΔPφ * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (Pφ i) ∈ I'φ)
    {Fφ : Type*} [Field Fφ] [Algebra (MvPolynomial (Fin k) Qbar) Fφ]
    [IsFractionRing (MvPolynomial (Fin k) Qbar) Fφ]
    (evS : MvPolynomial (Fin n) Qbar →+*
      (Polynomial Fφ ⧸
        Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
          Set (Polynomial Fφ))))
    (hevS_first : ∀ r : MvPolynomial (Fin k) Qbar,
      evS (firstMvEmb hkn r) =
        Ideal.Quotient.mk
          (Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
            Set (Polynomial Fφ)))
          (Polynomial.C (algebraMap (MvPolynomial (Fin k) Qbar) Fφ r)))
    (hevS_I' : ∀ f ∈ I'φ, evS f = 0)
    (hevS_y : evS yφ =
      Ideal.Quotient.mk
        (Ideal.span ({μRφ.map (algebraMap (MvPolynomial (Fin k) Qbar) Fφ)} :
          Set (Polynomial Fφ))) Polynomial.X) :
    ∀ f : MvPolynomial (Fin n) Qbar, evS f = 0 ↔ f ∈ I'φ := by
  let Rφ := MvPolynomial (Fin k) Qbar
  let Sφ := MvPolynomial (Fin n) Qbar
  let μF : Polynomial Fφ := μRφ.map (algebraMap Rφ Fφ)
  let Jμ : Ideal (Polynomial Fφ) := Ideal.span ({μF} : Set (Polynomial Fφ))
  have hred_y : ∀ f : Sφ, ∃ (m : ℕ) (R : Polynomial Rφ),
      firstMvEmb hkn ΔPφ ^ m * f -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R ∈ I'φ := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C (MvPolynomial.C c), by simp [firstMvEmb, I'φ.zero_mem]⟩
    | add f₁ f₂ h1 h2 =>
      rcases h1 with ⟨m₁, R₁, hR₁⟩; rcases h2 with ⟨m₂, R₂, hR₂⟩
      refine ⟨m₁ + m₂, Polynomial.C (ΔPφ ^ m₂) * R₁ + Polynomial.C (ΔPφ ^ m₁) * R₂, ?_⟩
      have heq : firstMvEmb hkn ΔPφ ^ (m₁ + m₂) * (f₁ + f₂) -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ
            (Polynomial.C (ΔPφ ^ m₂) * R₁ + Polynomial.C (ΔPφ ^ m₁) * R₂) =
          firstMvEmb hkn ΔPφ ^ m₂ *
            (firstMvEmb hkn ΔPφ ^ m₁ * f₁ -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R₁) +
          firstMvEmb hkn ΔPφ ^ m₁ *
            (firstMvEmb hkn ΔPφ ^ m₂ * f₂ -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R₂) := by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, map_pow, map_pow, pow_add]
        dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
      rw [heq]; exact I'φ.add_mem (I'φ.mul_mem_left _ hR₁) (I'φ.mul_mem_left _ hR₂)
    | mul_X f i hf =>
      rcases hf with ⟨m, R, hR⟩
      refine ⟨m + 1, R * Pφ i, ?_⟩
      have heq : firstMvEmb hkn ΔPφ ^ (m + 1) * (f * MvPolynomial.X i) -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (R * Pφ i) =
          firstMvEmb hkn ΔPφ * MvPolynomial.X i *
            (firstMvEmb hkn ΔPφ ^ m * f -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) +
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R *
            (firstMvEmb hkn ΔPφ * MvPolynomial.X i -
              Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ (Pφ i)) := by
        simp only [Polynomial.eval₂_mul, pow_succ]; ring
      rw [heq]; exact I'φ.add_mem (I'φ.mul_mem_left _ hR) (I'φ.mul_mem_left _ (hP_in_I' i))
  have hΔμF : algebraMap Rφ Fφ Δμφ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Rφ Fφ)
      (mem_nonZeroDivisors_of_ne_zero hΔμφ)
  have hμF_deg : μF.natDegree = dμ := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
      simp [μF, hμRφ_lead.2 d hd])
    (Polynomial.le_natDegree_of_ne_zero (by simp [μF, hμRφ_lead.1, hΔμF]))
  intro f; refine ⟨fun hf0 => ?_, hevS_I' f⟩
  obtain ⟨m, R, hR⟩ := hred_y f
  have hevR0 : evS (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) = 0 := by
    have hs := hevS_I' _ hR
    rw [map_sub, map_mul, hf0, mul_zero, zero_sub, neg_eq_zero] at hs
    exact hs
  have hevR : evS (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R) =
      Ideal.Quotient.mk Jμ (R.map (algebraMap Rφ Fφ)) := by
    rw [Polynomial.hom_eval₂, hevS_y]
    refine Polynomial.induction_on' R (fun p₁ p₂ h1 h2 => ?_) (fun d r => ?_)
    · rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, h1, h2]
    · rw [Polynomial.eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
        show evS ((firstMvEmb hkn).toRingHom r) = Ideal.Quotient.mk Jμ
          (Polynomial.C (algebraMap Rφ Fφ r)) from hevS_first r,
        ← map_pow (Ideal.Quotient.mk Jμ), ← map_mul (Ideal.Quotient.mk Jμ),
        Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hdvdR : μF ∣ R.map (algebraMap Rφ Fφ) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hevR ▸ hevR0))
  obtain ⟨t, Q, rem, hqr, hrem_hi⟩ := poly_pseudo_div hdμ hμRφ_lead.1 hμRφ_lead.2 R
  have hrem0 : rem = 0 := Polynomial.map_injective _ (IsFractionRing.injective Rφ Fφ) (by
    rw [Polynomial.map_zero]; by_contra hnz
    have hm := congrArg (Polynomial.map (algebraMap Rφ Fφ)) hqr
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C] at hm
    have hdvd_rem : μF ∣ rem.map (algebraMap Rφ Fφ) := by
      rw [eq_sub_of_add_eq' hm.symm]
      exact dvd_sub (dvd_mul_of_dvd_right hdvdR _) (dvd_mul_left μF _)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hnz
    have hge : dμ ≤ (rem.map (algebraMap Rφ Fφ)).natDegree := by omega
    exact hnz (Polynomial.leadingCoeff_eq_zero.mp (by
      rw [Polynomial.leadingCoeff, Polynomial.coeff_map, hrem_hi _ hge, map_zero])))
  rw [hrem0, add_zero] at hqr
  have hR_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ R ∈ I'φ :=
    hΔμ_nzd t _ (by
      have h1 := congrArg (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ) hqr
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow] at h1
      have hmem : Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ Q *
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yφ μRφ ∈ I'φ :=
        I'φ.mul_mem_left _ hμ_in_I'
      exact h1.symm ▸ hmem)
  exact hΔP_nzd m f (by have hsum := I'φ.add_mem hR hR_I'; rwa [sub_add_cancel] at hsum)

lemma spread_out_prime_fiber {A : Type*} [CommRing A] [IsDomain A] {n k u : ℕ}
    (hkn : k ≤ n) (h' : Fin u → MvPolynomial (Fin n) A)
    (aM : Fin n → A) (MA : Fin n → Polynomial (MvPolynomial (Fin k) A)) (dM : Fin n → ℕ)
    (hMA_lead : ∀ i : Fin n,
      (MA i).coeff (dM i) = MvPolynomial.C (aM i) ∧ ∀ j, dM i < j → (MA i).coeff j = 0)
    (yA : MvPolynomial (Fin n) A)
    (Δμ : MvPolynomial (Fin k) A) (μA1 : Polynomial (MvPolynomial (Fin k) A))
    (dμ : ℕ) (hμE_deg : 0 < dμ)
    (hμA1_lead : μA1.coeff dμ = Δμ ∧ ∀ j, dμ < j → μA1.coeff j = 0)
    (Δsep : MvPolynomial (Fin k) A) (uA1 vA1 : Polynomial (MvPolynomial (Fin k) A))
    (hbez_A : uA1 * μA1 + vA1 * μA1.derivative = Polynomial.C Δsep)
    (ΔP : MvPolynomial (Fin k) A) (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (hPA1_first : ∀ j : Fin k,
      PA1 (Fin.castLE hkn j) = Polynomial.C (ΔP * MvPolynomial.X j))
    (Δy : MvPolynomial (Fin k) A) (Qy : Polynomial (MvPolynomial (Fin k) A))
    (hQy : Polynomial.C Δy *
        (substPolyHomogC ΔP PA1 yA.totalDegree yA -
          Polynomial.C (ΔP ^ yA.totalDegree) * Polynomial.X) = Qy * μA1)
    (Δhs : Fin u → MvPolynomial (Fin k) A) (Qhs : Fin u → Polynomial (MvPolynomial (Fin k) A))
    (hQhs : ∀ s : Fin u,
      Polynomial.C (Δhs s) * substPolyHomogC ΔP PA1 (h' s).totalDegree (h' s) = Qhs s * μA1)
    (Δ : MvPolynomial (Fin k) A)
    (hΔ_def : Δ = Δμ * Δsep * ΔP * Δy * ∏ s : Fin u, Δhs s)
    (sΔ : Fin k →₀ ℕ) (aΔ : A) (haΔ_def : aΔ = MvPolynomial.coeff sΔ Δ)
    (qΔ : A)
    (hnzdΔ : ∀ (ψ : A →+* Qbar), ψ qΔ ≠ 0 →
      ∀ f : MvPolynomial (Fin n) Qbar,
        MvPolynomial.map ψ (firstMvEmb hkn Δ) * f ∈
          Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s)) →
        f ∈ Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s)))
    (φ : A →+* Qbar) (hφ_aΔ : φ aΔ ≠ 0) (hφ_qΔ : φ qΔ ≠ 0)
    (hφ_aM : ∀ i : Fin n, φ (aM i) ≠ 0)
    (hMA_in_I' : ∀ i : Fin n,
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i)
        ((MA i).map (MvPolynomial.map φ)) ∈
        Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s)))
    (hμ_in_I' : Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
        (μA1.map (MvPolynomial.map φ)) ∈
        Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s)))
    (hPA_in_I' : ∀ i : Fin n,
      firstMvEmb hkn (MvPolynomial.map φ ΔP) * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
          ((PA1 i).map (MvPolynomial.map φ)) ∈
        Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))) :
    IsNoetherEquidim (Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))) k := by
  classical
  let RA := MvPolynomial (Fin k) A
  let SA := MvPolynomial (Fin n) A
  let Rφ := MvPolynomial (Fin k) Qbar
  let Sφ := MvPolynomial (Fin n) Qbar
  let Fφ := FractionRing Rφ
  let I'φ : Ideal Sφ := Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))
  have hΔφ : MvPolynomial.map φ Δ ≠ 0 := fun z => hφ_aΔ (by
    simpa [MvPolynomial.coeff_map, haΔ_def] using congrArg (MvPolynomial.coeff sΔ) z)
  have hΔμφ : MvPolynomial.map φ Δμ ≠ 0 := fun z => hΔφ (by simp [hΔ_def, z])
  have hΔsepφ : MvPolynomial.map φ Δsep ≠ 0 := fun z => hΔφ (by simp [hΔ_def, z])
  have hΔPφ : MvPolynomial.map φ ΔP ≠ 0 := fun z => hΔφ (by simp [hΔ_def, z])
  have hΔyφ : MvPolynomial.map φ Δy ≠ 0 := fun z => hΔφ (by simp [hΔ_def, z])
  have hΔhsφ : ∀ s, MvPolynomial.map φ (Δhs s) ≠ 0 := fun s z => hΔφ (by
    simp only [hΔ_def, map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ s) z, mul_zero])
  have hdvd_nzd : ∀ δ₀ : RA, δ₀ ∣ Δ → ∀ (m : ℕ) (f : Sφ),
      firstMvEmb hkn (MvPolynomial.map φ δ₀) ^ m * f ∈ I'φ → f ∈ I'φ := by
    rintro δ₀ ⟨c, hc⟩ m; induction m with
    | zero => simp
    | succ m ih =>
      intro f hf; refine ih f (hnzdΔ φ hφ_qΔ _ ?_)
      rw [firstMvEmb_map, hc, map_mul, map_mul, mul_comm (firstMvEmb hkn (MvPolynomial.map φ δ₀)),
        mul_assoc]
      exact I'φ.mul_mem_left _ (by rwa [pow_succ', mul_assoc] at hf)
  have hΔP_nzd := hdvd_nzd ΔP ⟨Δμ * Δsep * Δy * ∏ s, Δhs s, by rw [hΔ_def]; ring⟩
  have hΔμ_nzd := hdvd_nzd Δμ ⟨Δsep * ΔP * Δy * ∏ s, Δhs s, by rw [hΔ_def]; ring⟩
  let μRφ : Polynomial Rφ := μA1.map (MvPolynomial.map φ)
  let μF : Polynomial Fφ := μRφ.map (algebraMap Rφ Fφ)
  let QF := Polynomial Fφ ⧸ Ideal.span ({μF} : Set (Polynomial Fφ))
  have hFφ_nz : ∀ {r : Rφ}, r ≠ 0 → algebraMap Rφ Fφ r ≠ 0 := fun hr =>
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Rφ Fφ)
      (mem_nonZeroDivisors_of_ne_zero hr)
  have hcop_μF : IsCoprime μF μF.derivative := by
    have hb := congrArg
      (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) hbez_A
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hb
    have hc0 : algebraMap Rφ Fφ (MvPolynomial.map φ Δsep) ≠ 0 := hFφ_nz hΔsepφ
    refine ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
        ((uA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)),
      Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
        ((vA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)), ?_⟩
    calc _ = Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δsep))⁻¹ *
          (((uA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) * μF +
           ((vA1.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) * μF.derivative) := by ring
      _ = 1 := by rw [hb, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one]
  let xQF : Fin n → QF := fun i => Ideal.Quotient.mk _
    (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP))⁻¹ *
      ((PA1 i).map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ))
  let ιQbarQF : Qbar →+* QF :=
    (Ideal.Quotient.mk _).comp (Polynomial.C.comp ((algebraMap Rφ Fφ).comp MvPolynomial.C))
  let evS : Sφ →+* QF := MvPolynomial.eval₂Hom ιQbarQF xQF
  have hevS_first : ∀ r : Rφ,
      evS (firstMvEmb hkn r) = Ideal.Quotient.mk _ (Polynomial.C (algebraMap Rφ Fφ r)) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change evS (MvPolynomial.rename (Fin.castLE hkn) (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C]
      change MvPolynomial.eval₂Hom ιQbarQF xQF (MvPolynomial.C c) = _
      rw [MvPolynomial.eval₂Hom_C]; rfl
    | add r₁ r₂ h1 h2 => simp only [map_add, h1, h2]
    | mul_X r j hr =>
      have hΔPF := hFφ_nz hΔPφ
      have hx : xQF (Fin.castLE hkn j) =
          Ideal.Quotient.mk _ (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.X j))) := by
        dsimp only [xQF]
        rw [hPA1_first j, Polynomial.map_C, Polynomial.map_C, ← Polynomial.C_mul]
        congr 2
        rw [map_mul, MvPolynomial.map_X, map_mul, ← mul_assoc, inv_mul_cancel₀ hΔPF, one_mul]
      rw [map_mul, map_mul, hr,
        show firstMvEmb hkn (MvPolynomial.X j) = MvPolynomial.X (Fin.castLE hkn j) from
          MvPolynomial.rename_X _ j,
        show evS (MvPolynomial.X (Fin.castLE hkn j)) = xQF (Fin.castLE hkn j) from
          MvPolynomial.eval₂Hom_X' _ _ _,
        hx, ← map_mul, ← Polynomial.C_mul, ← map_mul]
  have hevS_subst : ∀ f : SA, evS (MvPolynomial.map φ f) = Ideal.Quotient.mk _
      (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹ *
        ((substPolyHomogC ΔP PA1 f.totalDegree f).map (MvPolynomial.map φ)).map
          (algebraMap Rφ Fφ)) := fun f => by
    have hΔPF := hFφ_nz hΔPφ
    let ιRQF : Rφ →+* QF := (Ideal.Quotient.mk _).comp (Polynomial.C.comp (algebraMap Rφ Fφ))
    have hsub := substPolyHomogC_eval ιRQF (MvPolynomial.map φ ΔP)
      (fun i => (PA1 i).map (MvPolynomial.map φ)) f.totalDegree (MvPolynomial.map φ f)
      (mvPoly_totalDegree_map _ _) (Ideal.Quotient.mk _ Polynomial.X) xQF (fun i => by
        dsimp only [xQF, ιRQF, Function.comp_apply, RingHom.coe_comp]
        rw [← map_mul, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hΔPF, map_one, one_mul,
          ← Polynomial.hom_eval₂, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X])
    rw [← substPolyHomogC_map, ← Polynomial.hom_eval₂, ← Polynomial.eval₂_map,
      Polynomial.eval₂_C_X] at hsub
    have hevf : MvPolynomial.eval₂ (ιRQF.comp MvPolynomial.C) xQF (MvPolynomial.map φ f) =
        evS (MvPolynomial.map φ f) := by
      change MvPolynomial.eval₂Hom (ιRQF.comp MvPolynomial.C) xQF (MvPolynomial.map φ f) =
        MvPolynomial.eval₂Hom ιQbarQF xQF (MvPolynomial.map φ f)
      rfl
    rw [hevf] at hsub
    calc evS (MvPolynomial.map φ f)
        = Ideal.Quotient.mk _
            (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹) *
            (ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree * evS (MvPolynomial.map φ f)) := by
          have hinv : Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))
                (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)⁻¹) *
              ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree = 1 := by
            have hpow : ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree =
                Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))
                  (Polynomial.C ((algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ f.totalDegree)) := by
              change (Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))
                (Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)))) ^ f.totalDegree = _
              rw [← map_pow, ← Polynomial.C_pow]
            rw [hpow, ← map_mul, ← Polynomial.C_mul,
              inv_mul_cancel₀ (pow_ne_zero _ hΔPF), map_one, map_one]
          rw [← mul_assoc, hinv, one_mul (evS _)]
      _ = _ := by
          have hsub' : ιRQF (MvPolynomial.map φ ΔP) ^ f.totalDegree * evS (MvPolynomial.map φ f) =
              Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))
                (((substPolyHomogC ΔP PA1 f.totalDegree f).map (MvPolynomial.map φ)).map
                  (algebraMap Rφ Fφ)) := hsub.symm
          rw [hsub']
          exact (map_mul (Ideal.Quotient.mk (Ideal.span ({μF} : Set (Polynomial Fφ)))) _ _).symm
  have hevS_I' : ∀ f ∈ I'φ, evS f = 0 := fun f hf => Submodule.span_induction
    (by rintro _ ⟨s, rfl⟩; rw [hevS_subst]
        have hq := congrArg
          (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) (hQhs s)
        simp only [Polynomial.map_mul, Polynomial.map_C] at hq
        have hdvd : μF ∣ ((substPolyHomogC ΔP PA1 (h' s).totalDegree (h' s)).map
            (MvPolynomial.map φ)).map (algebraMap Rφ Fφ) :=
          ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ (Δhs s)))⁻¹ *
            ((Qhs s).map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ), by
            dsimp only [μF, μRφ]
            have hcomm : ∀ (x y z : Polynomial Fφ), x * (y * z) = y * (z * x) :=
              fun _ _ _ => by ring
            rw [hcomm, ← hq, ← mul_assoc, ← Polynomial.C_mul,
              inv_mul_cancel₀ (hFφ_nz (hΔhsφ s)), map_one, one_mul]⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right hdvd _)))
    (map_zero evS)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero (evS r)]) hf
  have hevS_yA : evS (MvPolynomial.map φ yA) = Ideal.Quotient.mk _ Polynomial.X := by
    rw [hevS_subst]
    have hq := congrArg
      (fun p : Polynomial RA => (p.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ)) hQy
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
      map_pow, Polynomial.map_X] at hq
    have hdvd : μF ∣ (((substPolyHomogC ΔP PA1 yA.totalDegree yA).map (MvPolynomial.map φ)).map
        (algebraMap Rφ Fφ) -
        Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ ΔP)) ^ yA.totalDegree * Polynomial.X) :=
      ⟨Polynomial.C (algebraMap Rφ Fφ (MvPolynomial.map φ Δy))⁻¹ *
        (Qy.map (MvPolynomial.map φ)).map (algebraMap Rφ Fφ), by
        dsimp only [μF, μRφ]
        have hcomm : ∀ (x y z : Polynomial Fφ), x * (y * z) = y * (z * x) :=
          fun _ _ _ => by ring
        rw [hcomm, ← hq, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ (hFφ_nz hΔyφ), map_one, one_mul]⟩
    rw [map_mul, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd), ← map_mul,
      ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (hFφ_nz hΔPφ)), map_one, one_mul]
  have hker_evS : ∀ f : Sφ, evS f = 0 ↔ f ∈ I'φ :=
    evS_ker_eq_span hkn I'φ (MvPolynomial.map φ yA)
      (MvPolynomial.map φ Δμ) (MvPolynomial.map φ ΔP) hΔμφ hΔμ_nzd hΔP_nzd
      μRφ dμ hμE_deg
      ⟨by rw [Polynomial.coeff_map, hμA1_lead.1],
       fun j hj => by rw [Polynomial.coeff_map, hμA1_lead.2 j hj, map_zero]⟩
      hμ_in_I' (fun i => (PA1 i).map (MvPolynomial.map φ)) hPA_in_I'
      evS hevS_first hevS_I' hevS_yA
  exact isNoetherEquidim_of_evS_ker hkn I'φ (fun i => φ (aM i))
    (fun i => (MA i).map (MvPolynomial.map φ)) dM hφ_aM
    (fun i => ⟨by rw [Polynomial.coeff_map, (hMA_lead i).1, MvPolynomial.map_C],
      fun j hj => by rw [Polynomial.coeff_map, (hMA_lead i).2 j hj, map_zero]⟩)
    hMA_in_I' μF hcop_μF evS hevS_first hker_evS

lemma prim_elem_clear_to_A {A DE : Type*} [CommRing A] [IsDomain A] [Field DE] {n k : ℕ}
    (hkn : k ≤ n) (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (embRK : MvPolynomial (Fin k) (FractionRing A) →+*
      (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭'))
    (hembRK_def : embRK = (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hkn).toRingHom)
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    (hsurj_BD : ∀ z : DE, ∃ b s : MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭',
      ιBD s ≠ 0 ∧ z * ιBD s = ιBD b)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp_RK : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (embRK r))
    (α₀ : DE) :
    ∃ (yA : MvPolynomial (Fin n) A)
      (cE : FractionRing (MvPolynomial (Fin k) (FractionRing A))),
      cE ≠ 0 ∧
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE cE * α₀ =
        ιBD (Ideal.Quotient.mk 𝔭'
          (MvPolynomial.map (algebraMap A (FractionRing A)) yA)) := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RK := MvPolynomial (Fin k) K
  let E := FractionRing RK
  obtain ⟨b, s, hs0, hs⟩ := hsurj_BD α₀
  let zs : DE := ιBD s
  have hms_irr : Irreducible (minpoly E zs) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral zs)
  have hms0 : (minpoly E zs).coeff 0 ≠ 0 := fun h0 => by
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
    rcases hms_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hev := minpoly.aeval E zs
      rw [hq, map_mul, Polynomial.aeval_X] at hev
      exact (hu.map (Polynomial.aeval zs).toRingHom.toMonoidHom).ne_zero
        ((mul_eq_zero.mp hev).resolve_left hs0)
  obtain ⟨ds, Qs, hds0, hQs⟩ := clear_denom_poly_ring (minpoly E zs)
  have hQs_ev : ιBD (embRK (Qs.coeff 0)) =
      zs * (- ∑ i ∈ Finset.range Qs.natDegree,
        ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) := by
    have h0 : Polynomial.aeval zs (Qs.map (algebraMap RK E)) = 0 := by
      rw [← hQs, map_mul, minpoly.aeval E zs, mul_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Finset.sum_range_succ'] at h0
    simp only [pow_zero, mul_one, Function.comp_apply, RingHom.coe_comp] at h0
    have h0' : (∑ i ∈ Finset.range Qs.natDegree,
          ιBD (embRK (Qs.coeff (i + 1))) * zs ^ (i + 1)) + ιBD (embRK (Qs.coeff 0)) = 0 := by
      rw [← hcomp_RK (Qs.coeff 0), ← h0]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hcomp_RK]
    have hsp : ∑ i ∈ Finset.range Qs.natDegree,
        ιBD (embRK (Qs.coeff (i + 1))) * zs ^ (i + 1) =
        zs * ∑ i ∈ Finset.range Qs.natDegree,
          ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hsp, add_comm] at h0'; simpa [mul_neg] using eq_neg_of_add_eq_zero_left h0'
  have hr0 : Qs.coeff 0 ≠ 0 := fun hr => by
    have := congrArg (fun p => p.coeff 0) hQs
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hr, map_zero] at this
    exact mul_ne_zero (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective RK E)
      (mem_nonZeroDivisors_of_ne_zero hds0)) hms0 this
  let wBK := b * (- ∑ i ∈ Finset.range Qs.natDegree, embRK (Qs.coeff (i + 1)) * s ^ i)
  have hw_eq : algebraMap E DE (algebraMap RK E (Qs.coeff 0)) * α₀ = ιBD wBK := by
    have h1 : α₀ * zs = ιBD b := hs
    rw [hcomp_RK, hQs_ev]
    calc (zs * - ∑ i ∈ Finset.range Qs.natDegree,
            ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) * α₀
        = (α₀ * zs) * (- ∑ i ∈ Finset.range Qs.natDegree,
            ιBD (embRK (Qs.coeff (i + 1))) * zs ^ i) := by ring
      _ = ιBD wBK := by rw [h1]; simp [wBK, zs]
  rcases Ideal.Quotient.mk_surjective wBK with ⟨yK, hyK⟩
  obtain ⟨ay, yA, hay, hyA⟩ := clear_denom_mvPoly yK
  have hayK : MvPolynomial.C (ιK ay) ≠ (0 : RK) :=
    MvPolynomial.C_ne_zero.mpr ((map_ne_zero_iff ιK hιK_inj).mpr hay)
  refine ⟨yA, algebraMap RK E (MvPolynomial.C (ιK ay) * Qs.coeff 0),
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective RK E)
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hayK hr0)), ?_⟩
  rw [map_mul, map_mul, mul_assoc, hw_eq, hcomp_RK, ← map_mul, ← hyK, hembRK_def]
  dsimp only [RingHom.comp_apply, firstMvEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← map_mul, MvPolynomial.rename_C, ← hyA]

lemma module_finite_adjoin_of_isIntegral {E DE : Type*} [CommRing E] [CommRing DE]
    [Algebra E DE] {n : ℕ} (x : Fin n → DE) (hx : ∀ i : Fin n, IsIntegral E (x i)) :
    Module.Finite E (Algebra.adjoin E (Set.range x)) := by
  classical
  choose P hPm hP0 using hx
  let D : Fin n → ℕ := fun i => (P i).natDegree
  have hpow : ∀ (i : Fin n) (d : ℕ),
      x i ^ d ∈ Submodule.span E (Set.range fun j : Fin (D i + 1) => x i ^ j.1) := fun i d => by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < D i + 1
      · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      · have hDle : D i ≤ d := by omega
        have huD : x i ^ D i = - ∑ j ∈ Finset.range (D i), (P i).coeff j • x i ^ j := by
          have h0 := hP0 i
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
            show (P i).coeff (D i) = 1 from hPm i, map_one, one_mul] at h0
          rw [eq_neg_of_add_eq_zero_right h0]; congr 1
          exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def ((P i).coeff j) (x i ^ j)).symm
        have hsp : d = D i + (d - D i) := by omega
        rw [hsp, pow_add, huD, neg_mul, Finset.sum_mul]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        have hjD : j < D i := Finset.mem_range.mp hj
        rw [smul_mul_assoc, ← pow_add]
        exact Submodule.smul_mem _ _ (ih (j + (d - D i)) (by omega))
  let b : ((i : Fin n) → Fin (D i + 1)) → DE := fun e => ∏ i : Fin n, x i ^ (e i).1
  let A₀ : Subalgebra E DE := Algebra.adjoin E (Set.range x)
  have hb_mem : ∀ e, b e ∈ A₀ := fun e =>
    A₀.prod_mem fun i _ => A₀.pow_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (e i).1
  let W : Submodule E DE := Submodule.span E (Set.range b)
  have hmul_W : ∀ (i : Fin n) (w : DE), w ∈ W → w * x i ∈ W := fun i w hw =>
    Submodule.span_induction
      (by rintro _ ⟨e, rfl⟩
          have hpr : (∏ k : Fin n, x k ^ (e k).1) * x i =
              (∏ k ∈ Finset.univ.erase i, x k ^ (e k).1) * x i ^ ((e i).1 + 1) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun k => x k ^ (e k).1) (Finset.mem_univ i),
              pow_succ]; ring
          rw [hpr]
          exact Submodule.span_induction
            (by rintro _ ⟨j, rfl⟩
                refine Submodule.subset_span ⟨Function.update e i j, ?_⟩
                dsimp only [b]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  Function.update_self, mul_comm]
                congr 1
                exact Finset.prod_congr rfl fun k hk => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
            (by rw [mul_zero]; exact W.zero_mem)
            (fun u v _ _ hu hv => by rw [mul_add]; exact W.add_mem hu hv)
            (fun c u _ hu => by rw [mul_smul_comm]; exact W.smul_mem c hu)
            (hpow i ((e i).1 + 1)))
      (by rw [zero_mul]; exact W.zero_mem)
      (fun u v _ _ hu hv => by rw [add_mul]; exact W.add_mem hu hv)
      (fun c u _ hu => by rw [smul_mul_assoc]; exact W.smul_mem c hu) hw
  have hAW : ∀ v ∈ A₀, ∀ u ∈ W, u * v ∈ W := fun v hv => Algebra.adjoin_induction
    (by rintro _ ⟨i, rfl⟩ u hu; exact hmul_W i u hu)
    (fun c u hu => by rw [mul_comm, ← Algebra.smul_def]; exact W.smul_mem c hu)
    (fun _ _ _ _ h1 h2 u hu => by rw [mul_add]; exact W.add_mem (h1 u hu) (h2 u hu))
    (fun v₁ v₂ _ _ h1 h2 u hu => by rw [← mul_assoc]; exact h2 (u * v₁) (h1 u hu)) hv
  have h1W : (1 : DE) ∈ W := Submodule.subset_span ⟨fun _ => ⟨0, Nat.succ_pos _⟩, by simp [b]⟩
  let Φ : (((i : Fin n) → Fin (D i + 1)) → E) →ₗ[E] A₀ :=
    { toFun := fun c => ∑ e, c e • (⟨b e, hb_mem e⟩ : A₀)
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine Module.Finite.of_surjective Φ fun z => ?_
  have hzW : z.1 ∈ W := by simpa only [one_mul] using hAW z.1 z.2 1 h1W
  refine Submodule.span_induction
    (p := fun w _ => ∃ c, (Φ c).1 = w)
    (by rintro _ ⟨e₀, rfl⟩
        refine ⟨fun e => if e = e₀ then 1 else 0, ?_⟩
        change (∑ e, (if e = e₀ then (1 : E) else 0) • (⟨b e, hb_mem e⟩ : A₀)).1 = b e₀
        simp)
    ⟨0, by simp [Φ]⟩
    (fun u v _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => ⟨c₁ + c₂, by rw [map_add]; exact congrArg₂ (· + ·) hc₁ hc₂⟩)
    (fun r u _ ⟨c, hc⟩ => ⟨r • c, by rw [map_smul]; exact congrArg (r • ·) hc⟩)
    hzW |>.imp fun c hc => Subtype.ext hc

lemma prim_elem_func_field {A : Type*} [CommRing A] [IsDomain A] {n k : ℕ}
    (hkn : k ≤ n)
    (MK : Fin n → Polynomial (MvPolynomial (Fin k) (FractionRing A)))
    (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (hMK : ∀ i : Fin n, (MK i).Monic ∧
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MK i) ∈ 𝔭')
    (embRK : MvPolynomial (Fin k) (FractionRing A) →+*
      (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭'))
    (hembRK_def : embRK = (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hkn).toRingHom)
    [CharZero (FractionRing (MvPolynomial (Fin k) (FractionRing A)))]
    {DE : Type*} [Field DE]
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    (hsurj_BD : ∀ z : DE, ∃ b s : MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭',
      ιBD s ≠ 0 ∧ z * ιBD s = ιBD b)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp_RK : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (embRK r)) :
    ∃ (yA : MvPolynomial (Fin n) A)
      (μE uE vE : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
      (PE : Fin n → Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A)))),
      let α : DE :=
        ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA))
      μE.Monic ∧ 0 < μE.natDegree ∧
      Polynomial.aeval α μE = 0 ∧
      (∀ H : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))),
        Polynomial.aeval α H = 0 → μE ∣ H) ∧
      uE * μE + vE * μE.derivative = 1 ∧
      (∀ i : Fin n, Polynomial.aeval α (PE i) =
        ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i))) ∧
      (∀ (i : Fin n) (j : Fin k), Fin.castLE hkn j = i →
        PE i = Polynomial.C
          (algebraMap (MvPolynomial (Fin k) (FractionRing A))
            (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
            (MvPolynomial.X j))) := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  let RK := MvPolynomial (Fin k) K
  let SK := MvPolynomial (Fin n) K
  let BK := SK ⧸ 𝔭'
  let E := FractionRing RK
  let xDE : Fin n → DE := fun i => ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i))
  have hxDE_int : ∀ i : Fin n, IsIntegral E (xDE i) := fun i =>
    ⟨(MK i).map (algebraMap RK E), (hMK i).1.map _, by
      rw [Polynomial.eval₂_map]
      have h1 : Polynomial.eval₂ ((algebraMap E DE).comp (algebraMap RK E)) (xDE i) (MK i) =
          ιBD (Ideal.Quotient.mk 𝔭'
            (Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MK i))) := by
        rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]; congr 1
        exact RingHom.ext fun r => by
          dsimp only [RingHom.comp_apply]; rw [hcomp_RK, hembRK_def]; rfl
      rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr (hMK i).2, map_zero]⟩
  let subDE : Subalgebra E DE := Algebra.adjoin E (Set.range xDE)
  have _ : Module.Finite E subDE := module_finite_adjoin_of_isIntegral xDE hxDE_int
  have hadj_top : subDE = ⊤ := eq_top_iff.mpr fun z _ => by
    have hBK_mem : ∀ b : BK, ιBD b ∈ subDE := fun b => by
      rcases Ideal.Quotient.mk_surjective b with ⟨f, rfl⟩
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.C c)) =
            algebraMap E DE (algebraMap RK E (MvPolynomial.C c)) := by
          rw [hcomp_RK]; simp [hembRK_def, firstMvEmb]
        rw [this]; exact subDE.algebraMap_mem _
      | add f₁ f₂ h1 h2 => simp only [map_add]; exact subDE.add_mem h1 h2
      | mul_X f i hf => simp only [map_mul]; exact subDE.mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)
    obtain ⟨b, s, hs0, hs⟩ := hsurj_BD z
    have hmul_surj : Function.Surjective
        (LinearMap.mulLeft E (⟨ιBD s, hBK_mem s⟩ : subDE)) :=
      LinearMap.injective_iff_surjective.mp fun u v huv =>
        Subtype.ext (mul_left_cancel₀ hs0 (congrArg Subtype.val huv))
    rcases hmul_surj 1 with ⟨w, hw⟩
    have hsw : ιBD s * w.1 = 1 := congrArg Subtype.val hw
    have hz : z = ιBD b * w.1 := by
      rw [← hs, mul_assoc, hsw, mul_one]
    rw [hz]; exact subDE.mul_mem (hBK_mem b) w.2
  have _ : FiniteDimensional E DE := Module.Finite.of_surjective subDE.val.toLinearMap
    fun z => ⟨⟨z, hadj_top ▸ Algebra.mem_top⟩, rfl⟩
  have _ : Algebra.IsSeparable E DE := Algebra.IsSeparable.of_integral E DE
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element E DE
  obtain ⟨yA, cE, hcE0, hyA_eq⟩ :=
    prim_elem_clear_to_A hkn 𝔭' embRK hembRK_def ιBD hsurj_BD hcomp_RK α₀
  let α : DE := ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιK yA))
  let Sα : Subalgebra E DE := Algebra.adjoin E ({α} : Set DE)
  have hα_gen : Sα = ⊤ := eq_top_iff.mpr fun z _ => by
    have hα₀_mem : α₀ ∈ Sα := by
      have h1 : α₀ = algebraMap E DE cE⁻¹ * α := by
        dsimp only [α]
        rw [← hyA_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcE0, map_one, one_mul]
      rw [h1]; exact Sα.mul_mem (Sα.algebraMap_mem _) (Algebra.subset_adjoin rfl)
    have _ : FiniteDimensional E Sα :=
      (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral α)).finite
    let Fα : IntermediateField E DE :=
      { Sα with
        inv_mem' := fun u hu => by
          by_cases hu0 : u = 0
          · rw [hu0, inv_zero]; exact Sα.zero_mem
          · have hsurj : Function.Surjective (LinearMap.mulLeft E (⟨u, hu⟩ : Sα)) :=
              LinearMap.injective_iff_surjective.mp fun v₁ v₂ hv =>
                Subtype.ext (mul_left_cancel₀ hu0 (congrArg Subtype.val hv))
            rcases hsurj 1 with ⟨v, hv⟩
            have huv : u * v.1 = 1 := congrArg Subtype.val hv
            have hinv : u⁻¹ = v.1 := by rw [← mul_one u⁻¹, ← huv, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
            rw [hinv]; exact v.2 }
    have hleF : IntermediateField.adjoin E ({α₀} : Set DE) ≤ Fα :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα₀_mem)
    exact hleF (by rw [hα₀]; exact IntermediateField.mem_top)
  let μE : Polynomial E := minpoly E α
  have hμE_mon : μE.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hμE_deg : 0 < μE.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  rcases (show IsCoprime μE μE.derivative from Algebra.IsSeparable.isSeparable E α) with ⟨uE, vE, huvE⟩
  have hx_poly : ∀ i : Fin n, ∃ P : Polynomial E, Polynomial.aeval α P = xDE i ∧
      ∀ j : Fin k, Fin.castLE hkn j = i → P = Polynomial.C (algebraMap RK E (MvPolynomial.X j)) :=
    fun i => by
      by_cases hik : i.1 < k
      · refine ⟨Polynomial.C (algebraMap RK E (MvPolynomial.X ⟨i.1, hik⟩)), ?_, fun j hj => ?_⟩
        · rw [Polynomial.aeval_C, hcomp_RK]; simp [xDE, hembRK_def, firstMvEmb]
        · congr 3; exact Fin.ext (congrArg Fin.val hj).symm
      · have hm : xDE i ∈ (Sα : Set DE) := by rw [hα_gen]; exact Algebra.mem_top
        have hm' : xDE i ∈ (Algebra.adjoin E ({α} : Set DE) : Set DE) := hm
        rcases Algebra.adjoin_singleton_eq_range_aeval E α ▸ hm' with ⟨P, hP⟩
        exact ⟨P, hP, fun j hj => absurd (hj ▸ j.2) hik⟩
  choose PE hPE hPE_first using hx_poly
  exact ⟨yA, μE, uE, vE, PE, hμE_mon, hμE_deg, minpoly.aeval E α,
    fun H hH => minpoly.dvd E α hH, huvE, hPE, hPE_first⟩

lemma clear_poly_over_func_field {A : Type*} [CommRing A] [IsDomain A] {k : ℕ}
    (f : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) :
    ∃ (Δf : MvPolynomial (Fin k) A) (fA : Polynomial (MvPolynomial (Fin k) A)),
      MvPolynomial.map (algebraMap A (FractionRing A)) Δf ≠ 0 ∧
      (fA.map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
        Polynomial.C
          (algebraMap (MvPolynomial (Fin k) (FractionRing A))
            (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
            (MvPolynomial.map (algebraMap A (FractionRing A)) Δf)) * f := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  obtain ⟨dfK, fRK, hdfK, hfRK⟩ := clear_denom_poly_ring f
  obtain ⟨af, fA₀, haf, hfA₀⟩ := clear_denom_poly_mvPoly fRK
  obtain ⟨adf, dfA, hadf, hdfA⟩ := clear_denom_mvPoly dfK
  let Δf : MvPolynomial (Fin k) A := MvPolynomial.C af * dfA
  have hΔf : MvPolynomial.map ιK Δf = MvPolynomial.C (ιK (af * adf)) * dfK := by
    have hdfA' : MvPolynomial.map ιK dfA = MvPolynomial.C (ιK adf) * dfK := hdfA.symm
    rw [show MvPolynomial.map ιK Δf = MvPolynomial.C (ιK af) * MvPolynomial.map ιK dfA by
      dsimp only [Δf]; rw [map_mul, MvPolynomial.map_C], hdfA', map_mul, MvPolynomial.C_mul,
      mul_assoc]
  refine ⟨Δf, Polynomial.C (MvPolynomial.C adf) * fA₀, by
    change MvPolynomial.map ιK Δf ≠ 0
    rw [hΔf]; exact mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr ((map_ne_zero_iff ιK hιK_inj).mpr (mul_ne_zero haf hadf))) hdfK,
    ?_⟩
  change (((Polynomial.C (MvPolynomial.C adf) * fA₀).map (MvPolynomial.map ιK)).map
      (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K)))) =
    Polynomial.C (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))
      (MvPolynomial.map ιK Δf)) * f
  have hfA₀' : fA₀.map (MvPolynomial.map ιK) = Polynomial.C (MvPolynomial.C (ιK af)) * fRK :=
    hfA₀.symm
  have hfRK' :
      fRK.map (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))) =
        Polynomial.C
          (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K)) dfK) * f :=
    hfRK.symm
  simp only [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_C, hfA₀', hfRK', hΔf,
    map_mul]
  ring

lemma equidim_pullback_intPolyAuto {A : Type*} [CommRing A] {n k u l : ℕ}
    (σ : IntPolyAuto n) (h' : Fin u → MvPolynomial (Fin n) A)
    (g : Fin l → MvPolynomial (Fin n) A) (φ : A →+* Qbar)
    (hI' : IsNoetherEquidim (Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))) k)
    (hnzd_g : ∀ j : Fin l, ∀ f : MvPolynomial (Fin n) Qbar,
      MvPolynomial.map φ (σ.fwdHom A (g j)) * f ∈
        Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s)) →
      f ∈ Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))) :
    let h : Fin u → MvPolynomial (Fin n) A := fun s => σ.bwdHom A (h' s)
    IsNoetherEquidim (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) k ∧
    ∀ j : Fin l,
      ∀ Q ∈ (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))).minimalPrimes,
        MvPolynomial.map φ (g j) ∉ Q := by
  intro h
  let Sφ := MvPolynomial (Fin n) Qbar
  let I'φ : Ideal Sφ := Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))
  let Iφ : Ideal Sφ := Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))
  rcases hI' with ⟨hI'φ_rad, hI'φ_eq⟩
  have hIφ_map : Ideal.map (σ.fwdHom Qbar).toRingHom Iφ = I'φ := by
    rw [Ideal.map_span]; refine congrArg Ideal.span (Set.ext fun f => ?_)
    simp only [Set.mem_range, Set.mem_image, h, σ.bwdHom_map]
    exact ⟨by rintro ⟨_, ⟨s, rfl⟩, rfl⟩
              exact ⟨s, (σ.fwdHom_bwdHom Qbar (MvPolynomial.map φ (h' s))).symm⟩,
      by rintro ⟨s, rfl⟩
         exact ⟨_, ⟨s, rfl⟩, σ.fwdHom_bwdHom Qbar (MvPolynomial.map φ (h' s))⟩⟩
  have hmin_map : ∀ Q ∈ Iφ.minimalPrimes,
      Ideal.map (σ.fwdHom Qbar).toRingHom Q ∈ I'φ.minimalPrimes := fun Q hQ => by
    have _ : Q.IsPrime := hQ.1.1
    refine ⟨⟨Ideal.map_isPrime_of_equiv (σ.equiv Qbar).toRingEquiv,
      hIφ_map ▸ Ideal.map_mono hQ.1.2⟩, fun P' ⟨hP'p, hI'P'⟩ hP'Q => ?_⟩
    have _ : P'.IsPrime := hP'p
    let P : Ideal Sφ := Ideal.comap (σ.fwdHom Qbar).toRingHom P'
    have hQP : Q ≤ P := hQ.2 ⟨Ideal.IsPrime.comap _,
      fun f hf => hI'P' (hIφ_map ▸ Ideal.mem_map_of_mem _ hf)⟩ fun f hf => by
        have hf' : σ.fwdHom Qbar f ∈ Ideal.map (σ.fwdHom Qbar).toRingHom Q := hP'Q hf
        rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv Qbar).surjective).mp hf'
          with ⟨w, hw, heq⟩
        exact (σ.equiv Qbar).injective heq ▸ hw
    exact Ideal.map_le_iff_le_comap.mpr hQP
  refine ⟨⟨fun f ⟨m, hfm⟩ => ?_, fun Q hQ => ?_⟩, fun j Q hQ hmem => ?_⟩
  · have hf' : σ.fwdHom Qbar f ∈ I'φ := hI'φ_rad
      ⟨m, by change σ.fwdHom Qbar f ^ m ∈ I'φ
             rw [← map_pow, ← hIφ_map]; exact Ideal.mem_map_of_mem _ hfm⟩
    rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv Qbar).surjective).mp (hIφ_map.symm ▸ hf')
      with ⟨w, hw, heq⟩
    exact (σ.equiv Qbar).injective heq ▸ hw
  · let Q' : Ideal Sφ := Ideal.map (σ.fwdHom Qbar).toRingHom Q
    rcases hI'φ_eq Q' (hmin_map Q hQ) with ⟨ψ, hψ_inj, hψ_int⟩
    let eQ : (Sφ ⧸ Q') ≃ₐ[Qbar] (Sφ ⧸ Q) := AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ Q' ((Ideal.Quotient.mkₐ Qbar Q).comp (σ.bwdHom Qbar)) fun f hf =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv Qbar).surjective).mp hf
            with ⟨w, hw, rfl⟩
          change σ.bwdHom Qbar (σ.fwdHom Qbar w) ∈ Q; rwa [σ.bwdHom_fwdHom]))
      (Ideal.Quotient.liftₐ Q ((Ideal.Quotient.mkₐ Qbar Q').comp (σ.fwdHom Qbar)) fun f hf =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
      (AlgHom.ext fun z => by
        rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
        exact congrArg (Ideal.Quotient.mk Q) (σ.bwdHom_fwdHom Qbar f))
      (AlgHom.ext fun z => by
        rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
        exact congrArg (Ideal.Quotient.mk Q') (σ.fwdHom_bwdHom Qbar f))
    refine ⟨eQ.toAlgHom.comp ψ, eQ.injective.comp hψ_inj, fun z => ?_⟩
    rcases hψ_int (eQ.symm z) with ⟨p, hpm, hp0⟩
    refine ⟨p, hpm, ?_⟩
    have he0 := congrArg eQ.toAlgHom.toRingHom hp0
    rw [map_zero, Polynomial.hom_eval₂] at he0
    have hzeq : eQ.toAlgHom.toRingHom (eQ.symm z) = z := eQ.apply_symm_apply z
    rw [hzeq] at he0; exact he0
  · have hQ'm := hmin_map Q hQ
    exact not_mem_minimalPrimes_of_nzd (hnzd_g j) hQ'm
      (by rw [σ.fwdHom_map]; exact Ideal.mem_map_of_mem _ hmem)

lemma clear_prim_elem_to_A {A : Type*} [CommRing A] [IsDomain A] {n k : ℕ}
    (hkn : k ≤ n)
    (μE uE vE : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (PE : Fin n → Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (hμE_mon : μE.Monic) (huvE : uE * μE + vE * μE.derivative = 1)
    (hPE_first : ∀ (i : Fin n) (j : Fin k), Fin.castLE hkn j = i →
      PE i = Polynomial.C
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
          (MvPolynomial.X j))) :
    let ιK := algebraMap A (FractionRing A)
    let RK := MvPolynomial (Fin k) (FractionRing A)
    let E := FractionRing RK
    ∃ (Δμ Δsep ΔP : MvPolynomial (Fin k) A)
      (μA1 uA1 vA1 : Polynomial (MvPolynomial (Fin k) A))
      (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A)),
      MvPolynomial.map ιK Δμ ≠ 0 ∧ MvPolynomial.map ιK Δsep ≠ 0 ∧ MvPolynomial.map ιK ΔP ≠ 0 ∧
      (μA1.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE ∧
      (μA1.coeff μE.natDegree = Δμ ∧ ∀ d, μE.natDegree < d → μA1.coeff d = 0) ∧
      uA1 * μA1 + vA1 * μA1.derivative = Polynomial.C Δsep ∧
      (∀ i : Fin n, ((PA1 i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK ΔP)) * PE i) ∧
      (∀ j : Fin k, PA1 (Fin.castLE hkn j) = Polynomial.C (ΔP * MvPolynomial.X j)) := by
  classical
  intro ιK RK E
  let K := FractionRing A
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RA := MvPolynomial (Fin k) A
  have hmapRK_inj : Function.Injective (MvPolynomial.map ιK : RA →+* RK) := fun p₁ p₂ hp => by
    ext s; exact hιK_inj (by simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff s) hp)
  have hinjRE : Function.Injective ((algebraMap RK E).comp (MvPolynomial.map ιK)) :=
    (IsFractionRing.injective RK E).comp hmapRK_inj
  obtain ⟨Δμ, μA1, hΔμ_nz, hμA1_E⟩ := clear_poly_over_func_field (A := A) (k := k) μE
  obtain ⟨Δu, uA₀, hΔu_nz, huA₀_E⟩ := clear_poly_over_func_field (A := A) (k := k) uE
  obtain ⟨Δv, vA₀, hΔv_nz, hvA₀_E⟩ := clear_poly_over_func_field (A := A) (k := k) vE
  choose ΔPi PA₀ hΔPi_nz hPA₀_E using fun i : Fin n =>
    clear_poly_over_func_field (A := A) (k := k) (PE i)
  have hμA1_lead : μA1.coeff μE.natDegree = Δμ ∧ ∀ d, μE.natDegree < d → μA1.coeff d = 0 :=
    ⟨hinjRE (by
      dsimp only [RingHom.comp_apply]
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hμA1_E, Polynomial.coeff_C_mul,
        show μE.coeff μE.natDegree = 1 from hμE_mon, mul_one]),
     fun d hd => hinjRE (by
      dsimp only [RingHom.comp_apply]
      rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hμA1_E, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero, map_zero, map_zero])⟩
  let uA1 : Polynomial RA := Polynomial.C Δv * uA₀
  let vA1 : Polynomial RA := Polynomial.C Δu * vA₀
  let Δsep : RA := Δu * Δv * Δμ
  have hΔsep_nz : MvPolynomial.map ιK Δsep ≠ 0 := by
    simp only [Δsep, map_mul]; exact mul_ne_zero (mul_ne_zero hΔu_nz hΔv_nz) hΔμ_nz
  have hbez_A : uA1 * μA1 + vA1 * μA1.derivative = Polynomial.C Δsep := by
    apply Polynomial.map_injective _ hinjRE; rw [← Polynomial.map_map]
    have hder : (μA1.derivative.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE.derivative := by
      rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, hμA1_E,
        Polynomial.derivative_C_mul]
    have hlhs : ((uA1 * μA1 + vA1 * μA1.derivative).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δsep)) *
          (uE * μE + vE * μE.derivative) := by
      have hμ' : (μA1.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δμ)) * μE := hμA1_E
      have hu' : (uA₀.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δu)) * uE := huA₀_E
      have hv' : (vA₀.map (MvPolynomial.map ιK)).map (algebraMap RK E) =
          Polynomial.C (algebraMap RK E (MvPolynomial.map ιK Δv)) * vE := hvA₀_E
      simp only [uA1, vA1, Δsep, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        hu', hv', hμ', hder, map_mul]; ring
    rw [hlhs, huvE, mul_one, Polynomial.map_C]; rfl
  let ΔP : RA := ∏ i : Fin n, ΔPi i
  let PA1 : Fin n → Polynomial RA := fun i =>
    Polynomial.C (∏ j ∈ Finset.univ.erase i, ΔPi j) * PA₀ i
  have hΔP_nz : MvPolynomial.map ιK ΔP ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hΔPi_nz i
  have hPA1_E : ∀ i : Fin n, ((PA1 i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
      Polynomial.C (algebraMap RK E (MvPolynomial.map ιK ΔP)) * PE i := fun i => by
    have hPi' : ((PA₀ i).map (MvPolynomial.map ιK)).map (algebraMap RK E) =
        Polynomial.C (algebraMap RK E (MvPolynomial.map ιK (ΔPi i))) * PE i := hPA₀_E i
    dsimp only [PA1, ΔP]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hPi',
      ← mul_assoc, ← Polynomial.C_mul, ← map_mul, ← map_mul,
      Finset.prod_erase_mul Finset.univ ΔPi (Finset.mem_univ i)]
  have hPA1_first : ∀ j : Fin k,
      PA1 (Fin.castLE hkn j) = Polynomial.C (ΔP * MvPolynomial.X j) := fun j => by
    apply Polynomial.map_injective _ hinjRE
    rw [← Polynomial.map_map, hPA1_E, hPE_first (Fin.castLE hkn j) j rfl,
      ← Polynomial.C_mul, Polynomial.map_C]
    refine congrArg Polynomial.C ?_
    dsimp only [RingHom.comp_apply, RK, E, ιK]
    rw [map_mul, MvPolynomial.map_X, map_mul]
  exact ⟨Δμ, Δsep, ΔP, μA1, uA1, vA1, PA1, hΔμ_nz, hΔsep_nz, hΔP_nz,
    hμA1_E, hμA1_lead, hbez_A, hPA1_E, hPA1_first⟩

noncomputable def packPrimeGens {A : Type*} [CommRing A] {n k u₀ : ℕ} (hkn : k ≤ n)
    (h0' : Fin u₀ → MvPolynomial (Fin n) A)
    (MA : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (yA : MvPolynomial (Fin n) A)
    (μA1 : Polynomial (MvPolynomial (Fin k) A))
    (ΔP : MvPolynomial (Fin k) A)
    (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (s : Fin (u₀ + n + 1 + n)) : MvPolynomial (Fin n) A :=
  if h1 : s.1 < u₀ then h0' ⟨s.1, h1⟩
  else if h2 : s.1 < u₀ + n then
    Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X ⟨s.1 - u₀, by omega⟩)
      (MA ⟨s.1 - u₀, by omega⟩)
  else if _ : s.1 < u₀ + n + 1 then
    Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA μA1
  else
    firstMvEmb hkn ΔP * MvPolynomial.X ⟨s.1 - (u₀ + n + 1), by omega⟩ -
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA (PA1 ⟨s.1 - (u₀ + n + 1), by omega⟩)

lemma packPrimeGens_fiber_mem {A : Type*} [CommRing A] {n k u₀ : ℕ} (hkn : k ≤ n)
    (h0' : Fin u₀ → MvPolynomial (Fin n) A)
    (MA : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (yA : MvPolynomial (Fin n) A)
    (μA1 : Polynomial (MvPolynomial (Fin k) A))
    (ΔP : MvPolynomial (Fin k) A)
    (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (φ : A →+* Qbar) :
    let h' := packPrimeGens hkn h0' MA yA μA1 ΔP PA1
    let I'φ := Ideal.span (Set.range fun s => MvPolynomial.map φ (h' s))
    (∀ i : Fin n, Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i)
      ((MA i).map (MvPolynomial.map φ)) ∈ I'φ) ∧
    (Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
      (μA1.map (MvPolynomial.map φ)) ∈ I'φ) ∧
    (∀ i : Fin n, firstMvEmb hkn (MvPolynomial.map φ ΔP) * MvPolynomial.X i -
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.map φ yA)
        ((PA1 i).map (MvPolynomial.map φ)) ∈ I'φ) := by
  intro h' I'φ
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · let su : Fin (u₀ + n + 1 + n) := ⟨u₀ + i.1, by omega⟩
    have hm : MvPolynomial.map φ (h' su) ∈ I'φ := Ideal.subset_span (Set.mem_range_self su)
    have hsu : h' su = Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MA i) := by
      dsimp only [h', packPrimeGens, su]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hi : (⟨u₀ + i.1 - u₀, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hi]
    rw [hsu, Polynomial.hom_eval₂, MvPolynomial.map_X] at hm
    convert hm using 1; rw [Polynomial.eval₂_map]
    congr 1; exact RingHom.ext fun r => (firstMvEmb_map hkn φ r).symm
  · let su : Fin (u₀ + n + 1 + n) := ⟨u₀ + n, by omega⟩
    have hm : MvPolynomial.map φ (h' su) ∈ I'φ := Ideal.subset_span (Set.mem_range_self su)
    have hsu : h' su = Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA μA1 := by
      dsimp only [h', packPrimeGens, su]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    rw [hsu, Polynomial.hom_eval₂] at hm
    convert hm using 1; rw [Polynomial.eval₂_map]
    congr 1; exact RingHom.ext fun r => (firstMvEmb_map hkn φ r).symm
  · let su : Fin (u₀ + n + 1 + n) := ⟨u₀ + n + 1 + i.1, by omega⟩
    have hm : MvPolynomial.map φ (h' su) ∈ I'φ := Ideal.subset_span (Set.mem_range_self su)
    have hsu : h' su = firstMvEmb hkn ΔP * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA (PA1 i) := by
      dsimp only [h', packPrimeGens, su]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      have hi : (⟨u₀ + n + 1 + i.1 - (u₀ + n + 1), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp; omega)
      rw [hi]
    rw [hsu, map_sub, map_mul, firstMvEmb_map, MvPolynomial.map_X, Polynomial.hom_eval₂] at hm
    convert hm using 1; congr 1; rw [Polynomial.eval₂_map]
    congr 1; exact RingHom.ext fun r => (firstMvEmb_map hkn φ r).symm

lemma eval2_firstMvEmb_to_aeval {A DE : Type*} [CommRing A] [IsDomain A] [Field DE] {n k : ℕ}
    (hkn : k ≤ n) (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)))
    (yA : MvPolynomial (Fin n) A) (P : Polynomial (MvPolynomial (Fin k) A)) :
    ιBD (Ideal.Quotient.mk 𝔭'
      (MvPolynomial.map (algebraMap A (FractionRing A))
        (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA P))) =
    Polynomial.aeval
      (ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA)))
      ((P.map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))))) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map,
    Polynomial.hom_eval₂, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
  congr 1; exact RingHom.ext fun r => by
    dsimp only [RingHom.comp_apply]
    rw [hcomp, ← firstMvEmb_map]; rfl

lemma spread_out_prime_away_nzd {A DE : Type*} [CommRing A] [IsDomain A] [Field DE]
    {n k u l : ℕ} (hkn : k ≤ n)
    (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A))) (h𝔭' : 𝔭'.IsPrime)
    (hdisj : ∀ r : MvPolynomial (Fin k) (FractionRing A), firstMvEmb hkn r ∈ 𝔭' → r = 0)
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)))
    (yA : MvPolynomial (Fin n) A)
    (μE : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (PE : Fin n → Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (hμE_dvd : ∀ H : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))),
      Polynomial.aeval
        (ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA))) H = 0 →
      μE ∣ H)
    (hPE : ∀ i : Fin n,
      Polynomial.aeval
        (ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA)))
        (PE i) = ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i)))
    (Δμ Δsep ΔP : MvPolynomial (Fin k) A)
    (μA1 : Polynomial (MvPolynomial (Fin k) A))
    (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (hΔμ_nz : MvPolynomial.map (algebraMap A (FractionRing A)) Δμ ≠ 0)
    (hΔsep_nz : MvPolynomial.map (algebraMap A (FractionRing A)) Δsep ≠ 0)
    (hΔP_nz : MvPolynomial.map (algebraMap A (FractionRing A)) ΔP ≠ 0)
    (hμA1_E : (μA1.map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
      Polynomial.C (algebraMap (MvPolynomial (Fin k) (FractionRing A))
        (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
        (MvPolynomial.map (algebraMap A (FractionRing A)) Δμ)) * μE)
    (hPA1_E : ∀ i : Fin n,
      ((PA1 i).map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
      Polynomial.C (algebraMap (MvPolynomial (Fin k) (FractionRing A))
        (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
        (MvPolynomial.map (algebraMap A (FractionRing A)) ΔP)) * PE i)
    (h' : Fin u → MvPolynomial (Fin n) A)
    (hspan_h' : Ideal.span (Set.range fun s =>
      MvPolynomial.map (algebraMap A (FractionRing A)) (h' s)) = 𝔭')
    (g' : Fin l → MvPolynomial (Fin n) A)
    (hg'_out : ∀ j : Fin l, MvPolynomial.map (algebraMap A (FractionRing A)) (g' j) ∉ 𝔭') :
    ∃ (Δy : MvPolynomial (Fin k) A) (Qy : Polynomial (MvPolynomial (Fin k) A))
      (Δhs : Fin u → MvPolynomial (Fin k) A) (Qhs : Fin u → Polynomial (MvPolynomial (Fin k) A))
      (Δ : MvPolynomial (Fin k) A) (sΔ : Fin k →₀ ℕ) (qΔ : A) (qg : Fin l → A),
      Polynomial.C Δy *
        (substPolyHomogC ΔP PA1 yA.totalDegree yA -
          Polynomial.C (ΔP ^ yA.totalDegree) * Polynomial.X) = Qy * μA1 ∧
      (∀ s : Fin u,
        Polynomial.C (Δhs s) * substPolyHomogC ΔP PA1 (h' s).totalDegree (h' s) = Qhs s * μA1) ∧
      Δ = Δμ * Δsep * ΔP * Δy * (∏ s : Fin u, Δhs s) ∧
      MvPolynomial.coeff sΔ Δ ≠ 0 ∧ qΔ ≠ 0 ∧ (∀ j : Fin l, qg j ≠ 0) ∧
      (∀ (ψ : A →+* Qbar), ψ qΔ ≠ 0 → ∀ f : MvPolynomial (Fin n) Qbar,
        MvPolynomial.map ψ (firstMvEmb hkn Δ) * f ∈
          Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s)) →
        f ∈ Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s))) ∧
      (∀ (j : Fin l) (ψ : A →+* Qbar), ψ (qg j) ≠ 0 → ∀ f : MvPolynomial (Fin n) Qbar,
        MvPolynomial.map ψ (g' j) * f ∈
          Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s)) →
        f ∈ Ideal.span (Set.range fun s => MvPolynomial.map ψ (h' s))) := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RA := MvPolynomial (Fin k) A
  let SA := MvPolynomial (Fin n) A
  let RK := MvPolynomial (Fin k) K
  let E := FractionRing RK
  let α : DE := ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιK yA))
  let xDE : Fin n → DE := fun i => ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i))
  have hdiv_μA1 : ∀ H : Polynomial RA,
      Polynomial.aeval α ((H.map (MvPolynomial.map ιK)).map (algebraMap RK E)) = 0 →
      ∃ (ΔH : RA) (QH : Polynomial RA), MvPolynomial.map ιK ΔH ≠ 0 ∧
        Polynomial.C ΔH * H = QH * μA1 := fun H hH0 => by
    rcases hμE_dvd _ hH0 with ⟨qE, hqE⟩
    obtain ⟨Δq, qA1, hΔq_nz, hqA1_E⟩ := clear_poly_over_func_field (A := A) (k := k) qE
    refine ⟨Δq * Δμ, qA1, by rw [map_mul]; exact mul_ne_zero hΔq_nz hΔμ_nz, ?_⟩
    apply Polynomial.map_injective _ (MvPolynomial.map_injective ιK hιK_inj)
    apply Polynomial.map_injective _ (IsFractionRing.injective RK E)
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [hqA1_E, hμA1_E, hqE]; ring
  have hsubst_aeval : ∀ f : SA,
      Polynomial.aeval α
        (((substPolyHomogC ΔP PA1 f.totalDegree f).map (MvPolynomial.map ιK)).map
          (algebraMap RK E)) =
      algebraMap E DE (algebraMap RK E (MvPolynomial.map ιK ΔP)) ^ f.totalDegree *
        ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιK f)) := fun f => by
    rw [Polynomial.aeval_def, substPolyHomogC_map, Polynomial.eval₂_map]
    rw [substPolyHomogC_eval ((algebraMap E DE).comp (algebraMap RK E))
      (MvPolynomial.map ιK ΔP) (fun i => (PA1 i).map (MvPolynomial.map ιK))
      f.totalDegree (MvPolynomial.map ιK f) (mvPoly_totalDegree_map _ _) α xDE
      (fun i => by
        have h1 := congrArg (Polynomial.aeval α) (hPA1_E i)
        rw [map_mul, Polynomial.aeval_C, hPE i, Polynomial.aeval_def,
          Polynomial.eval₂_map] at h1
        exact h1.symm)]
    congr 1
    change MvPolynomial.eval₂Hom (((algebraMap E DE).comp (algebraMap RK E)).comp MvPolynomial.C)
        xDE (MvPolynomial.map ιK f) =
      (ιBD.comp (Ideal.Quotient.mk 𝔭')) (MvPolynomial.map ιK f)
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)) _
    · dsimp only [RingHom.comp_apply]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, hcomp]
      dsimp only [firstMvEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.rename_C]
    · rw [MvPolynomial.eval₂Hom_X']; rfl
  choose Δhs Qhs hΔhs_nz hQhs using fun s : Fin u => hdiv_μA1
    (substPolyHomogC ΔP PA1 (h' s).totalDegree (h' s)) (by
      rw [hsubst_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr (hspan_h' ▸ Ideal.subset_span ⟨s, rfl⟩),
        map_zero, mul_zero])
  obtain ⟨Δy, Qy, hΔy_nz, hQy⟩ := hdiv_μA1
    (substPolyHomogC ΔP PA1 yA.totalDegree yA -
      Polynomial.C (ΔP ^ yA.totalDegree) * Polynomial.X) (by
      simp only [Polynomial.map_sub, map_sub, hsubst_aeval, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, α, sub_self])
  let Δ : RA := Δμ * Δsep * ΔP * Δy * ∏ s : Fin u, Δhs s
  have hΔ_nzK : MvPolynomial.map ιK Δ ≠ 0 := by
    simp only [Δ, map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔμ_nz hΔsep_nz) hΔP_nz) hΔy_nz)
      (Finset.prod_ne_zero_iff.mpr fun s _ => hΔhs_nz s)
  obtain ⟨sΔ, hsΔ⟩ := MvPolynomial.support_nonempty.mpr (fun h0 : Δ = 0 => hΔ_nzK (by simp [h0]))
  have hnzd_of_notMem : ∀ δ : SA, MvPolynomial.map ιK δ ∉ 𝔭' →
      ∀ f : SA, (∃ a : A, a ≠ 0 ∧ MvPolynomial.C a * (δ * f) ∈ Ideal.span (Set.range h')) →
        ∃ b : A, b ≠ 0 ∧ MvPolynomial.C b * f ∈ Ideal.span (Set.range h') :=
    fun δ hδ f ⟨a, ha0, haI⟩ => by
      have hle : Ideal.map (MvPolynomial.map ιK) (Ideal.span (Set.range h')) ≤ 𝔭' := by
        rw [← hspan_h', Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨s, rfl⟩
      have hm := hle (Ideal.mem_map_of_mem _ haI)
      simp only [map_mul, MvPolynomial.map_C] at hm
      have ha_n : MvPolynomial.C (ιK a) ∉ 𝔭' := fun h => h𝔭'.ne_top
        (Ideal.eq_top_of_isUnit_mem 𝔭' h (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (ιK a)⁻¹,
          by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ ((map_ne_zero_iff ιK hιK_inj).mpr ha0),
            map_one]⟩))
      exact clear_denom_mem_span h' f (hspan_h'.symm ▸
        (h𝔭'.mem_or_mem ((h𝔭'.mem_or_mem hm).resolve_left ha_n)).resolve_left hδ)
  obtain ⟨qΔ, hqΔ, hnzdΔ⟩ := nzd_preserved_away h' (firstMvEmb hkn Δ)
    (hnzd_of_notMem _ fun hm => hΔ_nzK (hdisj _ (by rwa [firstMvEmb_map] at hm)))
  choose qg hqg hnzd_g using fun j : Fin l =>
    nzd_preserved_away h' (g' j) (hnzd_of_notMem _ (hg'_out j))
  exact ⟨Δy, Qy, Δhs, Qhs, Δ, sΔ, qΔ, qg, hQy, hQhs, rfl,
    MvPolynomial.mem_support_iff.mp hsΔ, hqΔ, hqg,
    fun ψ hψ f hf => hnzdΔ ψ hψ f hf, fun j ψ hψ f hf => hnzd_g j ψ hψ f hf⟩

lemma spread_out_prime_away_ma {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {n k : ℕ}
    (hkn : k ≤ n) (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (MK : Fin n → Polynomial (MvPolynomial (Fin k) (FractionRing A)))
    (hMK : ∀ i : Fin n, (MK i).Monic ∧
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MK i) ∈ 𝔭') :
    CharZero (FractionRing (MvPolynomial (Fin k) (FractionRing A))) ∧
    ∃ (aM : Fin n → A) (MA : Fin n → Polynomial (MvPolynomial (Fin k) A)),
      (∀ i : Fin n, aM i ≠ 0) ∧
      (∀ i : Fin n, MvPolynomial.map (algebraMap A (FractionRing A))
        (Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MA i)) ∈ 𝔭') ∧
      (∀ i : Fin n, (MA i).coeff (MK i).natDegree = MvPolynomial.C (aM i) ∧
        ∀ d, (MK i).natDegree < d → (MA i).coeff d = 0) := by
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let RK := MvPolynomial (Fin k) K
  let E := FractionRing RK
  have hcharE : CharZero E := charZero_of_injective_algebraMap fun (a b : ℕ) hab => by
    have hab' : (a : E) = (b : E) := by rwa [eq_natCast, eq_natCast] at hab
    have h1 : (a : RK) = (b : RK) := IsFractionRing.injective RK E (by
      rw [map_natCast, map_natCast]; exact hab')
    have h2 : (a : K) = (b : K) := by
      have hc := congrArg (MvPolynomial.coeff (0 : Fin k →₀ ℕ)) h1
      have hcn : ∀ m : ℕ, MvPolynomial.coeff (0 : Fin k →₀ ℕ) (m : RK) = (m : K) := fun m => by
        rw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C, if_pos rfl]
      rwa [hcn, hcn] at hc
    exact Nat.cast_injective h2
  have hmapRK_inj : Function.Injective
      (MvPolynomial.map ιK : MvPolynomial (Fin k) A →+* RK) :=
    MvPolynomial.map_injective ιK hιK_inj
  choose aM MA haM hMA_eq using fun i : Fin n => clear_denom_poly_mvPoly (MK i)
  refine ⟨hcharE, aM, MA, haM, fun i => ?_, fun i => ⟨hmapRK_inj (by
    rw [← Polynomial.coeff_map, ← hMA_eq i, Polynomial.coeff_C_mul,
      show (MK i).coeff (MK i).natDegree = 1 from (hMK i).1, mul_one, MvPolynomial.map_C]),
    fun d hd => hmapRK_inj (by
      rw [← Polynomial.coeff_map, ← hMA_eq i, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero, map_zero])⟩⟩
  have hev : MvPolynomial.map ιK
      (Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MA i)) =
      Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i)
        ((MA i).map (MvPolynomial.map ιK)) := by
    have h1 := Polynomial.hom_eval₂ (MA i) (firstMvEmb hkn).toRingHom
      (MvPolynomial.map ιK) (MvPolynomial.X i)
    rw [MvPolynomial.map_X, show (MvPolynomial.map ιK).comp (firstMvEmb hkn).toRingHom =
      (firstMvEmb hkn).toRingHom.comp (MvPolynomial.map ιK) from
        RingHom.ext (firstMvEmb_map hkn ιK),
      ← Polynomial.eval₂_map] at h1
    exact h1
  rw [hev, ← hMA_eq i, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  exact 𝔭'.mul_mem_left _ (hMK i).2

lemma spread_out_prime_away_gens {A DE : Type*} [CommRing A] [IsDomain A] [Field DE]
    {n k : ℕ} (hkn : k ≤ n)
    (𝔭' : Ideal (MvPolynomial (Fin n) (FractionRing A)))
    (ιBD : (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') →+* DE)
    (hinj_BD : Function.Injective ιBD)
    [Algebra (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE]
    (hcomp : ∀ r : MvPolynomial (Fin k) (FractionRing A),
      algebraMap (FractionRing (MvPolynomial (Fin k) (FractionRing A))) DE
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A))) r) =
      ιBD (Ideal.Quotient.mk 𝔭' (firstMvEmb hkn r)))
    (MA : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (hMA_mem : ∀ i : Fin n, MvPolynomial.map (algebraMap A (FractionRing A))
      (Polynomial.eval₂ (firstMvEmb hkn).toRingHom (MvPolynomial.X i) (MA i)) ∈ 𝔭')
    (yA : MvPolynomial (Fin n) A)
    (μE : Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (PE : Fin n → Polynomial (FractionRing (MvPolynomial (Fin k) (FractionRing A))))
    (hμE_aeval : Polynomial.aeval
      (ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA))) μE = 0)
    (hPE : ∀ i : Fin n,
      Polynomial.aeval
        (ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map (algebraMap A (FractionRing A)) yA)))
        (PE i) = ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.X i)))
    (Δμ ΔP : MvPolynomial (Fin k) A)
    (μA1 : Polynomial (MvPolynomial (Fin k) A))
    (PA1 : Fin n → Polynomial (MvPolynomial (Fin k) A))
    (hμA1_E : (μA1.map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
      Polynomial.C (algebraMap (MvPolynomial (Fin k) (FractionRing A))
        (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
        (MvPolynomial.map (algebraMap A (FractionRing A)) Δμ)) * μE)
    (hPA1_E : ∀ i : Fin n,
      ((PA1 i).map (MvPolynomial.map (algebraMap A (FractionRing A)))).map
        (algebraMap (MvPolynomial (Fin k) (FractionRing A))
          (FractionRing (MvPolynomial (Fin k) (FractionRing A)))) =
      Polynomial.C (algebraMap (MvPolynomial (Fin k) (FractionRing A))
        (FractionRing (MvPolynomial (Fin k) (FractionRing A)))
        (MvPolynomial.map (algebraMap A (FractionRing A)) ΔP)) * PE i) :
    ∃ (u₀ : ℕ) (h0' : Fin u₀ → MvPolynomial (Fin n) A),
      Ideal.span (Set.range fun s : Fin (u₀ + n + 1 + n) =>
        MvPolynomial.map (algebraMap A (FractionRing A))
          (packPrimeGens hkn h0' MA yA μA1 ΔP PA1 s)) = 𝔭' := by
  classical
  let ιK := algebraMap A (FractionRing A)
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A (FractionRing A)
  have hμA1_mem : MvPolynomial.map ιK
      (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA μA1) ∈ 𝔭' := by
    have h0 : ιBD (Ideal.Quotient.mk 𝔭'
        (MvPolynomial.map ιK (Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA μA1))) = 0 := by
      rw [eval2_firstMvEmb_to_aeval (DE := DE) hkn 𝔭' ιBD hcomp yA μA1,
        hμA1_E, map_mul, hμE_aeval, mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj_BD (h0.trans (map_zero ιBD).symm))
  have hPA1_mem : ∀ i : Fin n, MvPolynomial.map ιK
      (firstMvEmb hkn ΔP * MvPolynomial.X i -
        Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA (PA1 i)) ∈ 𝔭' := fun i => by
    have h0 : ιBD (Ideal.Quotient.mk 𝔭' (MvPolynomial.map ιK
        (firstMvEmb hkn ΔP * MvPolynomial.X i -
          Polynomial.eval₂ (firstMvEmb hkn).toRingHom yA (PA1 i)))) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.map_X, firstMvEmb_map]
      rw [← hcomp, eval2_firstMvEmb_to_aeval (DE := DE) hkn 𝔭' ιBD hcomp yA (PA1 i),
        hPA1_E i, map_mul, Polynomial.aeval_C, hPE i, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj_BD (h0.trans (map_zero ιBD).symm))
  obtain ⟨Sgen, hSgen⟩ := IsNoetherian.noetherian 𝔭'
  let u₀ : ℕ := Fintype.card Sgen
  let eS : Fin u₀ ≃ Sgen := (Fintype.equivFin Sgen).symm
  choose agen h0' hagen hh0' using fun s : Fin u₀ => clear_denom_mvPoly (eS s).1
  let h' : Fin (u₀ + n + 1 + n) → MvPolynomial (Fin n) A :=
    packPrimeGens hkn h0' MA yA μA1 ΔP PA1
  refine ⟨u₀, h0', le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨s, rfl⟩; dsimp only [h', packPrimeGens]; split_ifs with h1 h2 h3
    · rw [← hh0' ⟨s.1, h1⟩]
      exact 𝔭'.mul_mem_left _ (hSgen ▸ Ideal.subset_span (eS ⟨s.1, h1⟩).2)
    · exact hMA_mem _
    · exact hμA1_mem
    · exact hPA1_mem _
  · rw [← hSgen, Ideal.span_le]; intro f hf
    let s : Fin u₀ := eS.symm ⟨f, hf⟩
    let su : Fin (u₀ + n + 1 + n) := ⟨s.1, by omega⟩
    have hsu : h' su = h0' s := by dsimp only [h', packPrimeGens, su]; rw [dif_pos s.2]
    have ha0 : ιK (agen s) ≠ 0 := (map_ne_zero_iff ιK hιK_inj).mpr (hagen s)
    have hf_eq : f = MvPolynomial.C (ιK (agen s))⁻¹ * MvPolynomial.map ιK (h' su) := by
      rw [hsu, ← hh0' s, show (eS s).1 = f from congrArg Subtype.val (eS.apply_symm_apply _),
        ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
    rw [hf_eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨su, rfl⟩)

lemma exists_frac_field.{u} {B : Type u} [CommRing B] [IsDomain B] :
    ∃ (DE : Type u) (_ : Field DE) (ι : B →+* DE),
      Function.Injective ι ∧
      ∀ z : DE, ∃ b s : B, ι s ≠ 0 ∧ z * ι s = ι b := by
  refine ⟨FractionRing B, inferInstance, algebraMap B (FractionRing B),
    IsFractionRing.injective B (FractionRing B), fun z => ?_⟩
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors B) z
  exact ⟨b, s.1,
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B (FractionRing B)) s.2, hs⟩

lemma exists_func_field_alg {RK BK DE : Type*} [CommRing RK] [IsDomain RK]
    [CommRing BK] [Field DE] (emb : RK →+* BK) (hemb : Function.Injective emb)
    (ιBD : BK →+* DE) (hι : Function.Injective ιBD) :
    ∃ _ : Algebra (FractionRing RK) DE,
      ∀ r : RK, algebraMap (FractionRing RK) DE (algebraMap RK (FractionRing RK) r) =
        ιBD (emb r) := by
  have hu : ∀ s : nonZeroDivisors RK, IsUnit (ιBD.comp emb s.1) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp s.2
      (hemb (hι (h0.trans (map_zero (ιBD.comp emb)).symm)))
  let f : FractionRing RK →+* DE := IsLocalization.lift (M := nonZeroDivisors RK) hu
  let _ : Algebra (FractionRing RK) DE := f.toAlgebra
  exact ⟨inferInstance, fun r => IsLocalization.lift_eq (M := nonZeroDivisors RK) hu r⟩

theorem spread_out_prime_away {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {n l : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) (FractionRing A))) (h𝔭 : 𝔭.IsPrime)
    (g : Fin l → MvPolynomial (Fin n) A)
    (hg : ∀ j : Fin l, MvPolynomial.map (algebraMap A (FractionRing A)) (g j) ∉ 𝔭) :
    ∃ (q : A) (k u : ℕ) (h : Fin u → MvPolynomial (Fin n) A),
      q ≠ 0 ∧ k ≤ n ∧
      Ideal.span (Set.range fun s => MvPolynomial.map (algebraMap A (FractionRing A)) (h s)) = 𝔭 ∧
      ∀ (φ : A →+* Qbar), φ q ≠ 0 →
        IsNoetherEquidim (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))) k ∧
        ∀ (j : Fin l) (Q : Ideal (MvPolynomial (Fin n) Qbar)),
          Q ∈ (Ideal.span (Set.range fun s => MvPolynomial.map φ (h s))).minimalPrimes →
          MvPolynomial.map φ (g j) ∉ Q := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  have _ : CharZero K := charZero_of_injective_algebraMap hιK_inj
  obtain ⟨k, hkn, σ, MK, hdisj, hMK⟩ := noether_norm_intAuto 𝔭 h𝔭
  let 𝔭' : Ideal (MvPolynomial (Fin n) K) := Ideal.map (σ.fwdHom K).toRingHom 𝔭
  have h𝔭' : 𝔭'.IsPrime := Ideal.map_isPrime_of_equiv (σ.equiv K).toRingEquiv
  let RK := MvPolynomial (Fin k) K
  let SA := MvPolynomial (Fin n) A
  let SK := MvPolynomial (Fin n) K
  obtain ⟨hcharE, aM, MA, haM, hMA_mem, hMA_lead⟩ := spread_out_prime_away_ma hkn 𝔭' MK hMK
  have _ : CharZero (FractionRing RK) := hcharE
  let BK := SK ⧸ 𝔭'
  have _ : IsDomain BK := Ideal.Quotient.isDomain 𝔭'
  let embRK : RK →+* BK := (Ideal.Quotient.mk 𝔭').comp (firstMvEmb hkn).toRingHom
  have hembRK_inj : Function.Injective embRK := fun p₁ p₂ hp =>
    sub_eq_zero.mp (hdisj (p₁ - p₂) (by rw [map_sub]; exact Ideal.Quotient.eq.mp hp))
  obtain ⟨DE, hFDE, ιBD, hinj_BD, hsurj_BD⟩ :=
    exists_frac_field (B := MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭')
  obtain ⟨algEDE, hcomp_RK⟩ :=
    @exists_func_field_alg (MvPolynomial (Fin k) (FractionRing A))
      (MvPolynomial (Fin n) (FractionRing A) ⧸ 𝔭') DE _ _ _ hFDE
      embRK hembRK_inj ιBD hinj_BD
  obtain ⟨yA, μE, uE, vE, PE, hμE_mon, hμE_deg, hμE_aeval, hμE_dvd, huvE, hPE, hPE_first⟩ :=
    @prim_elem_func_field A _ _ n k hkn MK 𝔭' hMK embRK rfl hcharE DE hFDE ιBD
      hsurj_BD algEDE hcomp_RK
  obtain ⟨Δμ, Δsep, ΔP, μA1, uA1, vA1, PA1, hΔμ_nz, hΔsep_nz, hΔP_nz,
    hμA1_E, hμA1_lead, hbez_A, hPA1_E, hPA1_first⟩ :=
    clear_prim_elem_to_A hkn μE uE vE PE hμE_mon huvE hPE_first
  obtain ⟨u₀, h0', hspan_h'⟩ :=
    @spread_out_prime_away_gens A DE _ _ hFDE n k hkn 𝔭' ιBD hinj_BD algEDE hcomp_RK
      MA hMA_mem yA μE PE hμE_aeval hPE Δμ ΔP μA1 PA1 hμA1_E hPA1_E
  let u : ℕ := u₀ + n + 1 + n
  let h' : Fin u → SA := packPrimeGens hkn h0' MA yA μA1 ΔP PA1
  let g' : Fin l → SA := fun j => σ.fwdHom A (g j)
  have hg'_out : ∀ j, MvPolynomial.map ιK (g' j) ∉ 𝔭' := fun j hm => by
    dsimp only [g'] at hm; rw [σ.fwdHom_map] at hm
    rcases (Ideal.mem_map_iff_of_surjective _ (σ.equiv K).surjective).mp hm with ⟨w, hw, heq⟩
    exact hg j ((σ.equiv K).injective heq.symm ▸ hw)
  obtain ⟨Δy, Qy, Δhs, Qhs, Δ, sΔ, qΔ, qg, hQy, hQhs, hΔ_def, haΔ, hqΔ, hqg, hnzdΔ, hnzd_g⟩ :=
    @spread_out_prime_away_nzd A DE _ _ hFDE n k u l hkn 𝔭' h𝔭' hdisj ιBD algEDE hcomp_RK
      yA μE PE hμE_dvd hPE Δμ Δsep ΔP μA1 PA1 hΔμ_nz hΔsep_nz hΔP_nz hμA1_E hPA1_E
      h' hspan_h' g' hg'_out
  let aΔ : A := Δ.coeff sΔ
  let q : A := aΔ * qΔ * (∏ i : Fin n, aM i) * (∏ j : Fin l, qg j)
  have hq0 : q ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero haΔ hqΔ) (Finset.prod_ne_zero_iff.mpr fun i _ => haM i))
    (Finset.prod_ne_zero_iff.mpr fun j _ => hqg j)
  let h : Fin u → SA := fun s => σ.bwdHom A (h' s)
  have hspan_h : Ideal.span (Set.range fun s => MvPolynomial.map ιK (h s)) = 𝔭 := by
    have heq : Ideal.span (Set.range fun s => MvPolynomial.map ιK (h s)) =
        Ideal.map (σ.bwdHom K).toRingHom
          (Ideal.span (Set.range fun s => MvPolynomial.map ιK (h' s))) := by
      rw [Ideal.map_span]; congr 1; ext f
      simp only [Set.mem_range, Set.mem_image, h, σ.bwdHom_map]
      exact ⟨fun ⟨s, hs⟩ => ⟨_, ⟨s, rfl⟩, hs⟩, fun ⟨_, ⟨s, rfl⟩, hs⟩ => ⟨s, hs⟩⟩
    rw [heq, hspan_h', Ideal.map_map,
      show (σ.bwdHom K).toRingHom.comp (σ.fwdHom K).toRingHom = RingHom.id _ from
        RingHom.ext (σ.bwdHom_fwdHom K), Ideal.map_id]
  refine ⟨q, k, u, h, hq0, hkn, hspan_h, fun φ hφq => ?_⟩
  have hφ_aΔ : φ aΔ ≠ 0 := fun z => hφq (by simp [q, z])
  have hφ_qΔ : φ qΔ ≠ 0 := fun z => hφq (by simp [q, z])
  have hφ_aM : ∀ i, φ (aM i) ≠ 0 := fun i z => hφq (by
    dsimp only [q]; rw [map_mul, map_mul, map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) z, mul_zero, zero_mul])
  have hφ_qg : ∀ j, φ (qg j) ≠ 0 := fun j z => hφq (by
    dsimp only [q]; rw [map_mul, map_prod,
      Finset.prod_eq_zero (Finset.mem_univ j) z, mul_zero])
  obtain ⟨hMA_in_I', hμ_in_I', hPA_in_I'⟩ :=
    packPrimeGens_fiber_mem hkn h0' MA yA μA1 ΔP PA1 φ
  exact equidim_pullback_intPolyAuto σ h' g φ
    (spread_out_prime_fiber hkn h' aM MA (fun i => (MK i).natDegree)
      hMA_lead yA Δμ μA1 μE.natDegree hμE_deg hμA1_lead Δsep uA1 vA1 hbez_A ΔP PA1 hPA1_first
      Δy Qy hQy Δhs Qhs hQhs Δ hΔ_def sΔ aΔ rfl qΔ (fun ψ hψ f hf => hnzdΔ ψ hψ f hf)
      φ hφ_aΔ hφ_qΔ hφ_aM hMA_in_I' hμ_in_I' hPA_in_I')
    (fun j f hf => hnzd_g j φ (hφ_qg j) f hf)

lemma disj_conj_to_commonZeroSet {A : Type*} [CommRing A] {n : ℕ}
    (q : A) (clauses : List (List (MvPolynomial (Fin n) A))) :
    ∃ (M : ℕ) (G : Fin M → MvPolynomial (Fin n) A), 0 < M ∧
      ∀ (φ : A →+* Qbar), φ q ≠ 0 →
        {x : Fin n → Qbar | ∃ cl ∈ clauses, ∀ p ∈ cl,
          MvPolynomial.eval x (MvPolynomial.map φ p) = 0} =
        commonZeroSet (fun j => MvPolynomial.map φ (G j)) := by
  induction clauses with
  | nil =>
    refine ⟨1, fun _ => MvPolynomial.C q, Nat.one_pos, fun φ hφq => ?_⟩
    ext x
    exact ⟨fun h => False.elim (by rcases h with ⟨_, h, _⟩; cases h),
      fun h => False.elim (hφq (by simpa [MvPolynomial.map_C] using h 0))⟩
  | cons cl rest ih =>
    obtain ⟨M₂, G₂, hM₂, hrest⟩ := ih
    by_cases hcl : cl = []
    · subst hcl
      refine ⟨1, fun _ => 0, Nat.one_pos, fun _ _ => by ext x; simp [commonZeroSet]⟩
    · let M₁ : ℕ := cl.length
      have hM₁ : 0 < M₁ := List.length_pos_iff.mpr hcl
      let e : Fin (M₁ * M₂) ≃ Fin M₁ × Fin M₂ := finProdFinEquiv.symm
      refine ⟨M₁ * M₂, fun j => cl.get (e j).1 * G₂ (e j).2, Nat.mul_pos hM₁ hM₂,
        fun φ hφq => ?_⟩
      ext x
      have hr := Set.ext_iff.mp (hrest φ hφq) x
      change (∃ c ∈ cl :: rest, _) ↔ _
      simp only [List.mem_cons, exists_eq_or_imp]
      change _ ∨ x ∈ {y | ∃ c ∈ rest, ∀ p ∈ c, MvPolynomial.eval y (MvPolynomial.map φ p) = 0} ↔ _
      rw [hr]; simp only [commonZeroSet, map_mul]
      refine ⟨fun hor j => hor.elim (fun h1 => by rw [h1 _ (List.get_mem cl (e j).1), zero_mul])
        (fun h2 => by rw [h2 (e j).2, mul_zero]), fun hprod => ?_⟩
      by_cases h1 : ∀ p ∈ cl, MvPolynomial.eval x (MvPolynomial.map φ p) = 0
      · exact Or.inl h1
      · push Not at h1; rcases h1 with ⟨p, hp, hp0⟩
        rcases List.mem_iff_get.mp hp with ⟨i₁, rfl⟩
        refine Or.inr fun i₂ => ?_
        have := hprod (e.symm (i₁, i₂)); rw [e.apply_symm_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hp0

/-- Spreading out the singular locus over a dense open `D(q) ⊆ Spec A` (`A` a `CharZero` domain). -/
theorem spread_out_singular_away {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {m n : ℕ}
    (F : Fin m → MvPolynomial (Fin n) A) :
    ∃ (q : A) (M : ℕ) (G : Fin M → MvPolynomial (Fin n) A),
      q ≠ 0 ∧ 0 < M ∧
      ∀ (φ : A →+* Qbar), φ q ≠ 0 →
        singularLocus (commonZeroSet (fun i => MvPolynomial.map φ (F i))) =
          commonZeroSet (fun j => MvPolynomial.map φ (G j)) := by
  classical
  let K := FractionRing A
  let ιK : A →+* K := algebraMap A K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective A K
  let IK : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun i => MvPolynomial.map ιK (F i))
  by_cases htop : IK = ⊤
  · obtain ⟨q, hq0, hqI⟩ := clear_denom_mem_span F 1 (by rw [map_one]; change (1 : MvPolynomial (Fin n) K) ∈ IK; rw [htop]; exact Submodule.mem_top)
    rw [mul_one] at hqI
    refine ⟨q, 1, fun _ => MvPolynomial.C q, hq0, Nat.one_pos, fun φ hφq => ?_⟩
    have hemp : commonZeroSet (fun i => MvPolynomial.map φ (F i)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hφq (by
        have hz : ∀ p ∈ Ideal.span (Set.range F),
            MvPolynomial.eval x (MvPolynomial.map φ p) = 0 := fun p hp =>
          Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact hx i) (by simp)
            (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
            (fun r _ _ h1 => by simp [smul_eq_mul, map_mul, h1]) hp
        simpa using hz _ hqI)
    rw [hemp]; ext x
    exact ⟨fun h => False.elim h.1,
      fun h => False.elim (hφq (by simpa [MvPolynomial.map_C] using h 0))⟩
  · have hfin_min : IK.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ IK
    let minFin := hfin_min.toFinset
    let t : ℕ := minFin.card
    let eMin : Fin t ≃ minFin := minFin.equivFin.symm
    let 𝔭 : Fin t → Ideal (MvPolynomial (Fin n) K) := fun β => (eMin β).1
    have h𝔭_min : ∀ β, 𝔭 β ∈ IK.minimalPrimes := fun β => hfin_min.mem_toFinset.mp (eMin β).2
    have h𝔭_inj : Function.Injective 𝔭 := fun _ _ h => eMin.injective (Subtype.ext h)
    have hg_ex : ∀ (β : Fin t) (γ : {γ : Fin t // β ≠ γ}), ∃ gA : MvPolynomial (Fin n) A,
        MvPolynomial.map ιK gA ∈ 𝔭 γ.1 ∧ MvPolynomial.map ιK gA ∉ 𝔭 β := fun β γ => by
      have hnl : ¬ (𝔭 γ.1 ≤ 𝔭 β) := fun hle =>
        γ.2 (h𝔭_inj (le_antisymm ((h𝔭_min β).2 (h𝔭_min γ.1).1 hle) hle))
      rcases Set.not_subset.mp hnl with ⟨fK, hfγ, hfβ⟩
      obtain ⟨a, gA, ha0, hgA⟩ := clear_denom_mvPoly fK
      refine ⟨gA, by rw [← hgA]; exact (𝔭 γ.1).mul_mem_left _ hfγ, fun hm => hfβ ?_⟩
      rw [← hgA] at hm
      have ha_n : MvPolynomial.C (ιK a) ∉ 𝔭 β := fun h => (h𝔭_min β).1.1.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (ιK a)⁻¹,
          by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ ((map_ne_zero_iff ιK hιK_inj).mpr ha0),
            map_one]⟩))
      exact ((h𝔭_min β).1.1.mem_or_mem hm).resolve_left ha_n
    choose gSep hgSep_in hgSep_out using hg_ex
    let otherE : ∀ β : Fin t, Fin (Fintype.card {γ : Fin t // β ≠ γ}) ≃ {γ : Fin t // β ≠ γ} :=
      fun _ => (Fintype.equivFin _).symm
    choose qβ kβ uβ hβ hqβ hkβ hspanβ hfibβ using fun β : Fin t =>
      spread_out_prime_away (𝔭 β) (h𝔭_min β).1.1
        (fun j => gSep β (otherE β j)) (fun j => hgSep_out β (otherE β j))
    choose a1 ha1 hmem1 using fun p : Fin t × Fin m => clear_denom_mem_span (hβ p.1) (F p.2)
      (by rw [hspanβ p.1]; exact (h𝔭_min p.1).1.2 (Ideal.subset_span ⟨p.2, rfl⟩))
    have hrad_mem : ∀ idx : (∀ β : Fin t, Fin (uβ β)), ∃ (r : ℕ) (a : A), a ≠ 0 ∧
        MvPolynomial.C a * (∏ β : Fin t, hβ β (idx β)) ^ r ∈ Ideal.span (Set.range F) :=
      fun idx => by
        have hin : MvPolynomial.map ιK (∏ β : Fin t, hβ β (idx β)) ∈ IK.radical := by
          rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro P ⟨hIP, hPp⟩
          have _ := hPp
          obtain ⟨Q, hQm, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
          let β : Fin t := eMin.symm ⟨Q, hfin_min.mem_toFinset.mpr hQm⟩
          have hQβ : 𝔭 β = Q := congrArg Subtype.val (eMin.apply_symm_apply _)
          refine hQP (hQβ ▸ ?_)
          rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β), ← hspanβ β]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨idx β, rfl⟩)
        rcases hin with ⟨r, hr⟩; rw [← map_pow] at hr
        obtain ⟨a, ha0, haI⟩ := clear_denom_mem_span F _ hr
        exact ⟨r, a, ha0, haI⟩
    choose _ a2 ha2 hmem2 using hrad_mem
    choose a3 ha3 hmem3 using fun p : (Σ β : Fin t, {γ : Fin t // β ≠ γ}) =>
      clear_denom_mem_span (hβ p.2.1) (gSep p.1 p.2) (by rw [hspanβ p.2.1]; exact hgSep_in p.1 p.2)
    let q : A := (∏ β, qβ β) * (∏ p, a1 p) * (∏ idx, a2 idx) * (∏ p, a3 p)
    have hq0 : q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun β _ => hqβ β)
      (Finset.prod_ne_zero_iff.mpr fun p _ => ha1 p))
      (Finset.prod_ne_zero_iff.mpr fun idx _ => ha2 idx))
      (Finset.prod_ne_zero_iff.mpr fun p _ => ha3 p)
    let pairClauses : List (List (MvPolynomial (Fin n) A)) :=
      (Finset.univ.filter fun p : Fin t × Fin t => p.1 ≠ p.2).toList.map fun p =>
        (List.finRange (uβ p.1)).map (hβ p.1) ++ (List.finRange (uβ p.2)).map (hβ p.2)
    let jacClauses : List (List (MvPolynomial (Fin n) A)) :=
      (List.finRange t).map fun β =>
        (List.finRange (uβ β)).map (hβ β) ++
        (Finset.univ : Finset ((Fin (n - kβ β) → Fin (uβ β)) ×
          (Fin (n - kβ β) → Fin n))).toList.map fun rs =>
            (Matrix.of (fun a b => MvPolynomial.pderiv (rs.2 b) (hβ β (rs.1 a)))).det
    obtain ⟨M, G, hM, hG⟩ := disj_conj_to_commonZeroSet q (pairClauses ++ jacClauses)
    refine ⟨q, M, G, hq0, hM, fun φ hφq => ?_⟩
    have hφp : ∀ {ι : Type _} [Fintype ι] (v : ι → A),
        φ (∏ i, v i) ≠ 0 → ∀ i, φ (v i) ≠ 0 := fun v hv i z =>
      hv (by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) z])
    have hφ_qβ := hφp qβ fun z => hφq (by simp [q, z])
    have hφ_a1 := hφp a1 fun z => hφq (by simp [q, z])
    have hφ_a2 := hφp a2 fun z => hφq (by simp [q, z])
    have hφ_a3 := hφp a3 fun z => hφq (by simp [q, z])
    have hzsp : ∀ {w : ℕ} (H : Fin w → MvPolynomial (Fin n) A) (x : Fin n → Qbar),
        (∀ i, MvPolynomial.eval x (MvPolynomial.map φ (H i)) = 0) →
        ∀ p ∈ Ideal.span (Set.range H), MvPolynomial.eval x (MvPolynomial.map φ p) = 0 :=
      fun H x hx p hp => Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact hx i) (by simp)
        (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
        (fun r _ _ h1 => by simp [smul_eq_mul, map_mul, h1]) hp
    have hV_eq : commonZeroSet (fun i => MvPolynomial.map φ (F i)) =
        {x | ∃ β : Fin t, ∀ s, MvPolynomial.eval x (MvPolynomial.map φ (hβ β s)) = 0} := by
      ext x; refine ⟨fun hx => ?_, fun ⟨β, hxβ⟩ i => ?_⟩
      · by_contra hnone
        have hnone' : ∀ β : Fin t, ∃ s, MvPolynomial.eval x (MvPolynomial.map φ (hβ β s)) ≠ 0 :=
          fun β => not_forall.mp fun hall => hnone ⟨β, hall⟩
        choose idx hidx using hnone'
        have h0 := hzsp F x hx _ (hmem2 idx)
        simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, map_pow, map_prod] at h0
        rcases Finset.prod_eq_zero_iff.mp
          (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (hφ_a2 idx))) with ⟨β, _, hb0⟩
        exact hidx β hb0
      · have h0 := hzsp (hβ β) x hxβ _ (hmem1 (β, i))
        simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C] at h0
        exact (mul_eq_zero.mp h0).resolve_left (hφ_a1 (β, i))
    have hsing := singularLocus_eq_of_equidim_decomp _ uβ
      (fun β s => MvPolynomial.map φ (hβ β s)) kβ hkβ hV_eq
      (fun β => (hfibβ β φ (hφ_qβ β)).1)
      (fun β γ hne Q hQ hle => by
        let j := (otherE β).symm ⟨γ, hne⟩
        have hout : MvPolynomial.map φ (gSep β ⟨γ, hne⟩) ∉ Q := by
          have := (hfibβ β φ (hφ_qβ β)).2 j Q hQ
          rwa [show otherE β j = ⟨γ, hne⟩ from (otherE β).apply_symm_apply _] at this
        have hmap : Ideal.map (MvPolynomial.map φ) (Ideal.span (Set.range (hβ γ))) ≤
            Ideal.span (Set.range fun s => MvPolynomial.map φ (hβ γ s)) := by
          rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨s, rfl⟩
        have h1 := hle (hmap (Ideal.mem_map_of_mem _ (hmem3 ⟨β, ⟨γ, hne⟩⟩)))
        rw [map_mul, MvPolynomial.map_C] at h1
        have heq : MvPolynomial.map φ (gSep β ⟨γ, hne⟩) =
            MvPolynomial.C (φ (a3 ⟨β, ⟨γ, hne⟩⟩))⁻¹ *
              (MvPolynomial.C (φ (a3 ⟨β, ⟨γ, hne⟩⟩)) * MvPolynomial.map φ (gSep β ⟨γ, hne⟩)) := by
          rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (hφ_a3 _), map_one, one_mul]
        exact hout (heq ▸ Q.mul_mem_left _ h1))
    rw [hsing, ← hG φ hφq]
    have hdet : ∀ (β : Fin t) (r : Fin (n - kβ β) → Fin (uβ β))
        (s : Fin (n - kβ β) → Fin n) (x : Fin n → Qbar),
        (Matrix.of (fun a b =>
          MvPolynomial.eval x (MvPolynomial.pderiv (s b) (MvPolynomial.map φ (hβ β (r a)))))).det =
        MvPolynomial.eval x (MvPolynomial.map φ
          (Matrix.of (fun a b => MvPolynomial.pderiv (s b) (hβ β (r a)))).det) := by
      intro β r s x
      let ψ : MvPolynomial (Fin n) A →+* Qbar :=
        (MvPolynomial.eval x).comp (MvPolynomial.map φ)
      let Mdet : Matrix (Fin (n - kβ β)) (Fin (n - kβ β)) (MvPolynomial (Fin n) A) :=
        Matrix.of fun a b => MvPolynomial.pderiv (s b) (hβ β (r a))
      change _ = ψ Mdet.det
      symm; rw [RingHom.map_det ψ]; congr 1; ext a b
      simp only [Mdet, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ψ,
        RingHom.coe_comp, Function.comp_apply]
      congr 1; ext α; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    ext x
    change (_ ∨ _) ↔ ∃ cl ∈ pairClauses ++ jacClauses, _
    simp only [List.mem_append, or_and_right, exists_or]
    refine or_congr ?_ ?_
    · simp only [pairClauses, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨β, γ, hne, h1, h2⟩ => ⟨_, ⟨(β, γ), hne, rfl⟩,
          List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun i _ => h1 i,
            List.forall_mem_map.mpr fun j _ => h2 j⟩⟩,
        fun ⟨_, ⟨⟨β, γ⟩, hne, rfl⟩, hall⟩ => ?_⟩
      rcases List.forall_mem_append.mp hall with ⟨h1, h2⟩
      exact ⟨β, γ, hne,
        fun i => (List.forall_mem_map.mp h1) i (List.mem_finRange i),
        fun j => (List.forall_mem_map.mp h2) j (List.mem_finRange j)⟩
    · simp only [jacClauses, List.mem_map, List.mem_finRange, true_and]
      refine ⟨fun ⟨β, h1, h2⟩ => ⟨_, ⟨β, rfl⟩,
          List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun i _ => h1 i,
            List.forall_mem_map.mpr fun ⟨r, s⟩ _ => by rw [← hdet]; exact h2 r s⟩⟩,
        fun ⟨_, ⟨β, rfl⟩, hall⟩ => ?_⟩
      rcases List.forall_mem_append.mp hall with ⟨h1, h2⟩
      exact ⟨β, fun i => (List.forall_mem_map.mp h1) i (List.mem_finRange i),
        fun r s => by
          rw [hdet]
          exact (List.forall_mem_map.mp h2) (r, s)
            (Finset.mem_toList.mpr (Finset.mem_univ (r, s)))⟩

/-! ### Part 4. Clearing `ℚ`-denominators, Noetherian parameter stratification, and main theorem -/

lemma clear_rat_denom_poly_family {n N : ℕ}
    (g : MvPolynomial (Fin n) (MvPolynomial (Fin N) ℚ)) :
    ∃ (D : ℕ) (gZ : MvPolynomial (Fin n) (MvPolynomial (Fin N) ℤ)), 0 < D ∧
      MvPolynomial.C (MvPolynomial.C (D : ℚ)) * g =
        MvPolynomial.map (MvPolynomial.map (Int.castRingHom ℚ)) gZ := by
  classical
  have h1 : ∀ s : Fin n →₀ ℕ, ∃ (d : ℕ) (pZ : MvPolynomial (Fin N) ℤ), 0 < d ∧
      MvPolynomial.C (d : ℚ) * g.coeff s = MvPolynomial.map (Int.castRingHom ℚ) pZ := fun s => by
    let p := g.coeff s
    let d : ℕ := ∏ t ∈ p.support, (p.coeff t).den
    have hd : 0 < d := Finset.prod_pos fun t _ => (p.coeff t).pos
    have hmul : ∀ t ∈ p.support, ∃ z : ℤ, (d : ℚ) * p.coeff t = (z : ℚ) := fun t ht => by
      rcases Finset.dvd_prod_of_mem (fun u => (p.coeff u).den) ht with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (p.coeff t).num, ?_⟩
      change ((∏ u ∈ p.support, (p.coeff u).den : ℕ) : ℚ) * _ = _
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
        mul_comm ((p.coeff t).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    choose zt hzt using hmul
    refine ⟨d, ∑ t ∈ p.support, MvPolynomial.monomial t
      (if ht : t ∈ p.support then zt t ht else 0), hd, ?_⟩
    ext t
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases ht : t ∈ p.support
    · rw [Finset.sum_eq_single t (fun u _ hu => if_neg hu) (fun h => absurd ht h),
        if_pos rfl, dif_pos ht]; exact hzt t ht
    · rw [Finset.sum_eq_zero (fun u hu => if_neg (fun h : u = t => ht (h ▸ hu))),
        MvPolynomial.notMem_support_iff.mp ht, mul_zero, map_zero]
  choose ds ps hds hps using h1
  let D : ℕ := ∏ s ∈ g.support, ds s
  have hD : 0 < D := Finset.prod_pos fun s _ => hds s
  have hmul : ∀ s ∈ g.support, ∃ pZ : MvPolynomial (Fin N) ℤ,
      MvPolynomial.C (D : ℚ) * g.coeff s = MvPolynomial.map (Int.castRingHom ℚ) pZ := fun s hs => by
    rcases Finset.dvd_prod_of_mem ds hs with ⟨k, hk⟩
    refine ⟨MvPolynomial.C (k : ℤ) * ps s, ?_⟩
    change MvPolynomial.C ((∏ u ∈ g.support, ds u : ℕ) : ℚ) * _ = _
    rw [hk, Nat.cast_mul, MvPolynomial.C_mul, mul_comm (MvPolynomial.C (ds s : ℚ)),
      mul_assoc, hps s, map_mul, MvPolynomial.map_C]; simp
  choose PZ hPZ using hmul
  refine ⟨D, ∑ s ∈ g.support, MvPolynomial.monomial s
    (if hs : s ∈ g.support then PZ s hs else 0), hD, ?_⟩
  refine MvPolynomial.ext _ _ fun s => ?_
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ g.support
  · rw [Finset.sum_eq_single s (fun u _ hu => if_neg hu) (fun h => absurd hs h),
      if_pos rfl, dif_pos hs, hPZ s hs]
  · rw [Finset.sum_eq_zero (fun u hu => if_neg (fun h : u = s => hs (h ▸ hu))),
      MvPolynomial.notMem_support_iff.mp hs, mul_zero, map_zero]

abbrev UnivFamily (n N : ℕ) :=
  Σ M : ℕ, PLift (0 < M) × (Fin M → MvPolynomial (Fin n) (MvPolynomial (Fin N) ℤ))

noncomputable def evalParam {n N : ℕ} (c : Fin N → Qbar)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin N) ℤ)) : MvPolynomial (Fin n) Qbar :=
  MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ Qbar) c) P

theorem universal_singular_stratification {m n N : ℕ}
    (F₀ : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin N) ℚ)) :
    ∃ L : List (UnivFamily n N), ∀ c : Fin N → Qbar, ∃ fam ∈ L,
      singularLocus
        (commonZeroSet (fun i => MvPolynomial.map (MvPolynomial.aeval c).toRingHom (F₀ i))) =
      commonZeroSet (fun j : Fin fam.1 => evalParam c (fam.2.2 j)) := by
  classical
  let PQ := MvPolynomial (Fin N) ℚ
  suffices hind : ∀ I : Ideal PQ, ∃ L : List (UnivFamily n N),
      ∀ c : Fin N → Qbar, (∀ p ∈ I, MvPolynomial.aeval c p = 0) → ∃ fam ∈ L,
        singularLocus
          (commonZeroSet (fun i => MvPolynomial.map (MvPolynomial.aeval c).toRingHom (F₀ i))) =
        commonZeroSet (fun j : Fin fam.1 => evalParam c (fam.2.2 j)) from
    let ⟨L, hL⟩ := hind ⊥; ⟨L, fun c => hL c (by simp)⟩
  intro I₀
  apply (isNoetherian_iff.mp (inferInstance : IsNoetherian PQ PQ)).induction
    (C := fun I : Ideal PQ =>
      ∃ L : List (UnivFamily n N),
        ∀ c : Fin N → Qbar, (∀ p ∈ I, MvPolynomial.aeval c p = 0) →
          ∃ fam ∈ L,
            singularLocus
              (commonZeroSet (fun i => MvPolynomial.map (MvPolynomial.aeval c).toRingHom (F₀ i))) =
            commonZeroSet (fun j : Fin fam.1 => evalParam c (fam.2.2 j)))
    I₀
  intro I ih
  by_cases htop : I = ⊤
  · exact ⟨[], fun c hc => by have := hc 1 (htop ▸ Submodule.mem_top); simp at this⟩
  · by_cases hprime : Ideal.IsPrime I
    · let A := PQ ⧸ I
      have _ : IsDomain A := Ideal.Quotient.isDomain I
      have _ : CharZero A := charZero_of_injective_algebraMap fun (n₁ n₂ : ℕ) hq =>
        Classical.byContradiction fun hne => by
          have hmem : MvPolynomial.C ((n₁ : ℚ) - (n₂ : ℚ)) ∈ I := by
            rw [map_sub, MvPolynomial.C_eq_coe_nat, MvPolynomial.C_eq_coe_nat]
            have hq' : Ideal.Quotient.mk I (n₁ : PQ) = Ideal.Quotient.mk I (n₂ : PQ) := by
              rw [map_natCast, map_natCast]; simpa only [eq_natCast] using hq
            exact Ideal.Quotient.eq.mp hq'
          have hqne : (n₁ : ℚ) - (n₂ : ℚ) ≠ 0 :=
            sub_ne_zero.mpr fun he => hne (Nat.cast_injective he)
          exact htop (Ideal.eq_top_of_isUnit_mem I hmem (isUnit_iff_exists_inv.mpr
            ⟨MvPolynomial.C ((n₁ : ℚ) - (n₂ : ℚ))⁻¹,
              by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hqne, map_one]⟩))
      let FA : Fin m → MvPolynomial (Fin n) A := fun i => MvPolynomial.map (Ideal.Quotient.mk I) (F₀ i)
      obtain ⟨qA, M, GA, hqA0, hM, hGA⟩ := spread_out_singular_away FA
      rcases Ideal.Quotient.mk_surjective qA with ⟨qQ, hqQ⟩
      have hqQ_out : qQ ∉ I := fun hm => hqA0 (hqQ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      choose GQ hGQ using fun j : Fin M =>
        MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (GA j)
      choose Dj GZ hDj hGZ using fun j : Fin M => clear_rat_denom_poly_family (GQ j)
      let fam₀ : UnivFamily n N := ⟨M, (⟨hM⟩, GZ)⟩
      have hlt : I < I ⊔ Ideal.span ({qQ} : Set PQ) := lt_of_le_of_ne le_sup_left fun heq =>
        hqQ_out (heq.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self qQ))
      obtain ⟨Lrest, hLrest⟩ := ih _ hlt
      refine ⟨fam₀ :: Lrest, fun c hc => ?_⟩
      by_cases hqc : MvPolynomial.aeval c qQ = 0
      · obtain ⟨fam, hfm, hfeq⟩ := hLrest c fun p hp => by
          rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
          rcases Ideal.mem_span_singleton.mp hv with ⟨w, rfl⟩
          rw [map_add, hc u hu, zero_add, map_mul, hqc, zero_mul]
        exact ⟨fam, List.mem_cons_of_mem fam₀ hfm, hfeq⟩
      · refine ⟨fam₀, List.mem_cons_self, ?_⟩
        let φ : A →+* Qbar := Ideal.Quotient.lift I (MvPolynomial.aeval c).toRingHom hc
        have hF_eq : (fun i => MvPolynomial.map (MvPolynomial.aeval c).toRingHom (F₀ i)) =
            (fun i => MvPolynomial.map φ (FA i)) := funext fun i => by
          dsimp only [FA]; rw [MvPolynomial.map_map]; rfl
        rw [hF_eq, hGA φ (by rw [← hqQ]; exact hqc)]
        ext x; simp only [commonZeroSet, fam₀, evalParam]
        refine forall_congr' fun j => ?_
        have hmap_eq : MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ Qbar) c) (GZ j) =
            MvPolynomial.C (Dj j : Qbar) * MvPolynomial.map φ (GA j) := by
          have h1 : MvPolynomial.eval₂Hom (algebraMap ℤ Qbar) c =
              (MvPolynomial.aeval c).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) :=
            MvPolynomial.ringHom_ext (fun z => by simp) (fun k => by simp)
          rw [h1, ← MvPolynomial.map_map, ← hGZ j, map_mul, MvPolynomial.map_C,
            show (MvPolynomial.aeval c).toRingHom (MvPolynomial.C (Dj j : ℚ)) = (Dj j : Qbar) by simp,
            ← hGQ j, MvPolynomial.map_map]; rfl
        rw [hmap_eq, map_mul, MvPolynomial.eval_C]
        exact (mul_eq_zero_iff_left ((Nat.cast_ne_zero (R := Qbar)).mpr (hDj j).ne')).symm
    · have hfin : (Ideal.minimalPrimes I).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing PQ I
      choose LP hLP using fun P : hfin.toFinset => ih P.1
        (lt_of_le_of_ne (hfin.mem_toFinset.mp P.2).1.2 fun heq =>
          hprime (heq ▸ (hfin.mem_toFinset.mp P.2).1.1))
      refine ⟨(Finset.univ : Finset hfin.toFinset).toList.flatMap LP, fun c hc => ?_⟩
      let Mc : Ideal PQ := RingHom.ker (MvPolynomial.aeval c).toRingHom
      have _ : Mc.IsPrime := RingHom.ker_isPrime _
      obtain ⟨P, hPm, hPMc⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Mc from hc)
      let Ps : hfin.toFinset := ⟨P, hfin.mem_toFinset.mpr hPm⟩
      obtain ⟨fam, hfm, hfeq⟩ := hLP Ps c hPMc
      exact ⟨fam, List.mem_flatMap.mpr ⟨Ps, Finset.mem_toList.mpr (Finset.mem_univ Ps), hfm⟩, hfeq⟩

theorem mo_178860_main :
    ∀ (m n d : ℕ), 0 < m → 0 < n → 0 < d →
      ∃ (m' d' : ℕ) (a b : ℝ), 0 < m' ∧ 0 < a ∧ 0 ≤ b ∧
        ∀ (H : ℝ) (f : Fin m → MvPolynomial (Fin n) Qbar),
          (∀ i : Fin m, (f i).totalDegree ≤ d ∧
            ∀ s : Fin n →₀ ℕ, absMultHeight (MvPolynomial.coeff s (f i)) ≤ H) →
          ∃ g : Fin m' → MvPolynomial (Fin n) Qbar,
            (∀ j : Fin m', (g j).totalDegree ≤ d' ∧
              ∀ s : Fin n →₀ ℕ, absMultHeight (MvPolynomial.coeff s (g j)) ≤ a * H ^ b) ∧
            singularLocus (commonZeroSet f) = commonZeroSet g := by
  classical
  intro m n d hm _ _
  let mons : Finset (Fin n →₀ ℕ) :=
    ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).image
      (fun v => Finsupp.equivFunOnFinite.symm v)).filter (fun s => s.sum (fun _ e => e) ≤ d)
  have hmem_mons : ∀ s : Fin n →₀ ℕ, s ∈ mons ↔ s.sum (fun _ e => e) ≤ d := fun s => by
    simp only [mons, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h => h.2, fun hsd => ⟨⟨fun i => s i, fun i => Nat.lt_succ_of_le ?_, by simp⟩, hsd⟩⟩
    by_cases hi : i ∈ s.support
    · exact (Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi).trans hsd
    · simp [Finsupp.notMem_support_iff.mp hi]
  let N : ℕ := Fintype.card (Fin m × mons)
  let eIdx : (Fin m × mons) ≃ Fin N := Fintype.equivFin _
  let F₀ : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin N) ℚ) := fun i =>
    ∑ s : mons, MvPolynomial.monomial s.1 (MvPolynomial.X (eIdx (i, s)))
  obtain ⟨L, hL⟩ := universal_singular_stratification F₀
  let pA (P : MvPolynomial (Fin N) ℤ) : ℝ :=
    max 1 (∑ t ∈ P.support, |((MvPolynomial.coeff t P : ℤ) : ℝ)|)
  let pB (P : MvPolynomial (Fin N) ℤ) : ℕ := ∑ k : Fin N, P.degreeOf k
  let famD (fam : UnivFamily n N) : ℕ :=
    Finset.univ.sup fun j : Fin fam.1 => (fam.2.2 j).support.sup fun s => s.sum (fun _ e => e)
  let famA (fam : UnivFamily n N) : ℝ :=
    (Finset.univ : Finset (Fin fam.1)).fold max 1 fun j =>
      (fam.2.2 j).support.fold max 1 fun s => pA (MvPolynomial.coeff s (fam.2.2 j))
  let famB (fam : UnivFamily n N) : ℕ :=
    Finset.univ.sup fun j : Fin fam.1 =>
      (fam.2.2 j).support.sup fun s => pB (MvPolynomial.coeff s (fam.2.2 j))
  let m' : ℕ := (L.map Sigma.fst).foldr max 1
  let d' : ℕ := (L.map famD).foldr max 0
  let a : ℝ := (L.map famA).foldr max 1
  let bNat : ℕ := (L.map famB).foldr max 0
  have hfold_le : ∀ {α : Type _} [LinearOrder α] (xs : List α) (init x : α),
      x ∈ xs → x ≤ xs.foldr max init := by
    intro α _ xs init x; induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.mem_cons, List.foldr_cons]
      rintro (rfl | hx)
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)
  have hfold_init : ∀ {α : Type _} [LinearOrder α] (xs : List α) (init : α),
      init ≤ xs.foldr max init := by
    intro α _ xs init; induction xs with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)
  have hfset_fold : ∀ {α : Type _} (S : Finset α) (fn : α → ℝ) (x : α),
      x ∈ S → fn x ≤ S.fold max 1 fn := by
    intro α S fn x; induction S using Finset.induction_on with
    | empty => simp
    | insert y S _ ih =>
      simp only [Finset.mem_insert, Finset.fold_insert_idem]
      rintro (rfl | hx)
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)
  have ha1 : (1 : ℝ) ≤ a := hfold_init _ 1
  refine ⟨m', d', a, (bNat : ℝ), Nat.lt_of_lt_of_le Nat.one_pos (hfold_init _ 1),
    lt_of_lt_of_le zero_lt_one ha1, Nat.cast_nonneg bNat, fun H f hf => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := (one_le_absMultHeight _).trans ((hf ⟨0, hm⟩).2 0)
  have h0_ht : absMultHeight 0 = 1 := by
    have hP0 : IsPrimitiveMinPoly 0 Polynomial.X := ⟨by simp, by simp, Polynomial.irreducible_X⟩
    have h1 := absMultHeight_pow_natDegree hP0
    rw [Polynomial.natDegree_X, pow_one] at h1
    rw [h1, mahler, Polynomial.leadingCoeff_X, Int.cast_one, abs_one, one_mul,
      Polynomial.map_X, Polynomial.roots_X]; simp
  have h1_le : (1 : ℝ) ≤ a * H ^ (bNat : ℝ) := by
    rw [Real.rpow_natCast]; exact one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hH1)
  let c : Fin N → Qbar := fun k => MvPolynomial.coeff (eIdx.symm k).2.1 (f (eIdx.symm k).1)
  have hf_spec : (fun i => MvPolynomial.map (MvPolynomial.aeval c).toRingHom (F₀ i)) = f := by
    funext i; ext s
    simp only [F₀, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ mons
    · rw [Finset.sum_eq_single (⟨s, hs⟩ : mons)]
      · simp [c]
      · rintro ⟨t, _⟩ _ hne; exact if_neg fun h => hne (Subtype.ext h)
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · rw [Finset.sum_eq_zero fun ⟨t, ht⟩ _ => if_neg fun h : t = s => hs (h ▸ ht)]
      symm; rw [← MvPolynomial.notMem_support_iff]; intro hsp
      exact hs ((hmem_mons s).mpr ((MvPolynomial.le_totalDegree hsp).trans (hf i).1))
  obtain ⟨fam, hfm, hfsing⟩ := hL c
  rw [hf_spec] at hfsing
  have hM_le : fam.1 ≤ m' := hfold_le _ 1 fam.1 (List.mem_map_of_mem hfm)
  have hD_le : famD fam ≤ d' := hfold_le _ 0 (famD fam) (List.mem_map_of_mem hfm)
  have hA_le : famA fam ≤ a := hfold_le _ 1 (famA fam) (List.mem_map_of_mem hfm)
  have hB_le : famB fam ≤ bNat := hfold_le _ 0 (famB fam) (List.mem_map_of_mem hfm)
  let g : Fin m' → MvPolynomial (Fin n) Qbar := fun j =>
    if hj : j.1 < fam.1 then evalParam c (fam.2.2 ⟨j.1, hj⟩) else 0
  refine ⟨g, fun j => ?_, ?_⟩
  · dsimp only [g]; split_ifs with hj
    · let idx : Fin fam.1 := ⟨j.1, hj⟩
      refine ⟨Finset.sup_le fun s hs => ?_, fun s => ?_⟩
      · have hs' : s ∈ (fam.2.2 idx).support := MvPolynomial.mem_support_iff.mpr fun h0 =>
          MvPolynomial.mem_support_iff.mp hs
            (by dsimp only [evalParam]; rw [MvPolynomial.coeff_map, h0, map_zero])
        exact ((Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs').trans
          (Finset.le_sup (f := fun i : Fin fam.1 =>
            (fam.2.2 i).support.sup fun s => s.sum (fun _ e => e)) (Finset.mem_univ idx))).trans hD_le
      · dsimp only [evalParam]; rw [MvPolynomial.coeff_map]
        by_cases hs : s ∈ (fam.2.2 idx).support
        · let P := MvPolynomial.coeff s (fam.2.2 idx)
          have hP_ht := absMultHeight_eval_mvPoly_int_le P hH1 c fun k => (hf _).2 _
          have hPA : pA P ≤ a := ((hfset_fold (fam.2.2 idx).support
            (fun t => pA (MvPolynomial.coeff t (fam.2.2 idx))) s hs).trans
            (hfset_fold Finset.univ (fun i : Fin fam.1 => (fam.2.2 i).support.fold max 1
              fun t => pA (MvPolynomial.coeff t (fam.2.2 i))) idx (Finset.mem_univ idx))).trans hA_le
          have hPB : pB P ≤ bNat := ((Finset.le_sup
            (f := fun t => pB (MvPolynomial.coeff t (fam.2.2 idx))) hs).trans
            (Finset.le_sup (f := fun i : Fin fam.1 =>
              (fam.2.2 i).support.sup fun t => pB (MvPolynomial.coeff t (fam.2.2 i)))
              (Finset.mem_univ idx))).trans hB_le
          change absMultHeight (MvPolynomial.eval₂ (algebraMap ℤ Qbar) c P) ≤ _
          refine hP_ht.trans ?_; rw [Real.rpow_natCast, Real.rpow_natCast]
          exact mul_le_mul hPA (pow_le_pow_right₀ hH1 hPB)
            (pow_nonneg (zero_le_one.trans hH1) _) (zero_le_one.trans ha1)
        · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, h0_ht]; exact h1_le
    · exact ⟨by simp, fun s => by rw [MvPolynomial.coeff_zero, h0_ht]; exact h1_le⟩
  · rw [hfsing]; ext x; simp only [commonZeroSet, g]
    exact ⟨fun hx j => by split_ifs with hj; exact hx ⟨j.1, hj⟩; simp,
      fun hx i => by have := hx ⟨i.1, lt_of_lt_of_le i.2 hM_le⟩; rwa [dif_pos i.2] at this⟩

end MO178860

theorem OMA.solution : type_of% @OMA.S_mo_178860.main :=
  MO178860.mo_178860_main
