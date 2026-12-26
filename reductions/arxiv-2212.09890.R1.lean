-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2212_09890

/-!
Reduction R1 for arxiv-2212.09890 (The Weak Lefschetz Property for height four
equigenerated complete intersections).

We unconditionally prove the conjecture in degree `d = 1`:
- For any four linear forms `F 0, F 1, F 2, F 3` generating an artinian ideal
  `I = Ideal.span (Set.range F)`, the `4 x 4` coefficient matrix `M` of `F` must
  have nonzero determinant. Otherwise, a nonzero vector `v` in `ker M` defines
  a `k`-algebra evaluation `MvPolynomial (Fin 4) k -> Polynomial k` vanishing on
  `I` and mapping a rescaled variable onto `Polynomial.X`, giving a surjection
  from the finite-dimensional quotient onto `Polynomial k`, contradiction.
- Invertibility of `M` expresses every variable `X j` as a `k`-linear combination
  of the `F i`, so `X j ∈ I` for all `j : Fin 4`.
- Consequently every homogeneous polynomial of degree `t ≥ 1` lies in `I`, hence
  `piece I (t + 1) = ⊥` has `finrank = 0` for all `t : ℕ`, and `ℓ = 0` witnesses
  `HasWLP I`.

The remaining `2 ≤ d` cases split into:
- `H1`: linear-power complete intersections, where `I = Ideal.span (Set.range (fun i => L i ^ d))`
  for four linear forms `L i` (Stanley 1980);
- `H2`: non-linear-power complete intersections in degree `2 ≤ d`.
-/

namespace OMA.R_arxiv_2212_09890_R1

open MvPolynomial

lemma linear_form_eq_sum {k : Type} [Field k] {p : MvPolynomial (Fin 4) k}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1) :
    p = ∑ j : Fin 4, MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin 4,
      (MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff m =
        if Finsupp.single j 1 = m then p.coeff (Finsupp.single j 1) else 0 := by
    intro j
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm : ∃ j₀ : Fin 4, m = Finsupp.single j₀ 1
  · rcases hm with ⟨j₀, rfl⟩
    have hinj : ∀ j : Fin 4, Finsupp.single j 1 = Finsupp.single j₀ 1 ↔ j = j₀ := fun j =>
      Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)
    simp_rw [hinj]
    simp
  · have hzero : ∀ j : Fin 4, Finsupp.single j 1 ≠ m := fun j h => hm ⟨j, h.symm⟩
    simp_rw [if_neg (hzero _)]
    simp only [Finset.sum_const_zero]
    by_contra hne
    have hdeg := (MvPolynomial.mem_homogeneousSubmodule 1 p).mp hp hne
    have hsum : ∑ j : Fin 4, m j = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    have hex : ∃ j₀ : Fin 4, m j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ j : Fin 4, m j = 0 := Finset.sum_eq_zero (fun j _ => hall j)
      omega
    rcases hex with ⟨j₀, hj₀⟩
    have hle : m j₀ ≤ ∑ j : Fin 4, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ j₀)
    have hmj₀ : m j₀ = 1 := by omega
    have hother : ∀ j : Fin 4, j ≠ j₀ → m j = 0 := by
      intro j hj
      have hpair : m j₀ + m j ≤ ∑ l : Fin 4, m l := by
        have hsub : ({j₀, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun l _ _ => Nat.zero_le (m l))
        rw [Finset.sum_pair hj.symm] at hsum_le
        exact hsum_le
      omega
    apply hm
    refine ⟨j₀, ?_⟩
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [hmj₀]
    · simp [Finsupp.single_eq_of_ne hj, hother j hj]

lemma det_coeff_matrix_ne_zero {k : Type} [Field k] {d : ℕ} (hd : 1 ≤ d)
    (L : Fin 4 → MvPolynomial (Fin 4) k)
    (hL : ∀ i, L i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1)
    (hfin : FiniteDimensional k
      (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range fun i => L i ^ d))) :
    (Matrix.of fun i j : Fin 4 => (L i).coeff (Finsupp.single j 1)).det ≠ 0 := by
  intro hdet
  let M : Matrix (Fin 4) (Fin 4) k :=
    Matrix.of fun i j => (L i).coeff (Finsupp.single j 1)
  have hMdet : M.det = 0 := hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  have hj₀_ex : ∃ j₀ : Fin 4, v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  rcases hj₀_ex with ⟨j₀, hj₀⟩
  let ev : MvPolynomial (Fin 4) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X)
  have hev_L : ∀ i : Fin 4, ev (L i) = 0 := by
    intro i
    rw [linear_form_eq_sum (hL i), map_sum]
    have hstep : ∑ j : Fin 4, ev (MvPolynomial.C ((L i).coeff (Finsupp.single j 1)) *
        MvPolynomial.X j) =
        Polynomial.C ((M.mulVec v) i) * Polynomial.X := by
      simp only [ev, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
        Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_assoc]
    rw [hstep, hMv, Pi.zero_apply, map_zero, zero_mul]
  let I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span (Set.range fun i => L i ^ d)
  have hIker : ∀ p ∈ I, ev p = 0 := by
    intro p hp
    have hle : I ≤ RingHom.ker ev.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hev_L i, zero_pow (by omega : d ≠ 0)]
    exact hle hp
  let f : (MvPolynomial (Fin 4) k ⧸ I) →ₐ[k] Polynomial k :=
    Ideal.Quotient.liftₐ I ev hIker
  have hsurj : Function.Surjective f.toLinearMap := by
    intro q
    let x0 : MvPolynomial (Fin 4) k := MvPolynomial.C (v j₀)⁻¹ * MvPolynomial.X j₀
    refine ⟨Ideal.Quotient.mk I (Polynomial.aeval x0 q), ?_⟩
    change f (Ideal.Quotient.mk I (Polynomial.aeval x0 q)) = q
    rw [show f (Ideal.Quotient.mk I (Polynomial.aeval x0 q)) = ev (Polynomial.aeval x0 q) from rfl]
    rw [← Polynomial.aeval_algHom_apply]
    have hx0 : ev x0 = Polynomial.X := by
      simp only [x0, ev, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hj₀, map_one, one_mul]
    rw [hx0, Polynomial.aeval_X_left_apply]
  have hfinPoly : Module.Finite k (Polynomial k) :=
    Module.Finite.of_surjective f.toLinearMap hsurj
  have hlt : Module.rank k (Polynomial k) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 k (Polynomial k)
  have heq : Cardinal.mk ℕ = Module.rank k (Polynomial k) :=
    (Polynomial.basisMonomials k).mk_eq_rank''
  rw [← heq, Cardinal.mk_nat] at hlt
  exact lt_irrefl _ hlt

private lemma hasWLP_deg_one {k : Type} [Field k]
    (F : Fin 4 → MvPolynomial (Fin 4) k)
    (hF : ∀ i, F i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1)
    (hfin : FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F))) :
    OMA.S_arxiv_2212_09890.HasWLP (Ideal.span (Set.range F)) := by
  let I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span (Set.range F)
  have hpow1 : (fun i : Fin 4 => F i ^ 1) = F := by
    funext i
    exact pow_one (F i)
  have hfin1 : FiniteDimensional k
      (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range fun i => F i ^ 1)) := by
    rw [hpow1]
    exact hfin
  let M : Matrix (Fin 4) (Fin 4) k :=
    Matrix.of fun i j => (F i).coeff (Finsupp.single j 1)
  have hdet : M.det ≠ 0 := det_coeff_matrix_ne_zero (le_refl 1) F hF hfin1
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hX_mem : ∀ j : Fin 4, MvPolynomial.X j ∈ I := by
    intro j
    have hcomb : ∑ i : Fin 4, MvPolynomial.C (M⁻¹ j i) * F i = MvPolynomial.X j := by
      have h1 : ∀ i : Fin 4,
          MvPolynomial.C (M⁻¹ j i) * F i =
            ∑ l : Fin 4, MvPolynomial.C (M⁻¹ j i * M i l) * MvPolynomial.X l := by
        intro i
        conv_lhs => rw [linear_form_eq_sum (hF i)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [M, Matrix.of_apply, map_mul, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hmul : ∀ l : Fin 4,
          ∑ i : Fin 4, MvPolynomial.C (M⁻¹ j i * M i l) * MvPolynomial.X l =
            MvPolynomial.C ((M⁻¹ * M) j l) * MvPolynomial.X l := by
        intro l
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      simp_rw [hmul, Matrix.nonsing_inv_mul M hunit]
      simp [Matrix.one_apply]
    rw [← hcomb]
    refine Submodule.sum_mem I fun i _ => ?_
    exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i, rfl⟩)
  have hhomog_mem : ∀ (t : ℕ), 1 ≤ t →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t, p ∈ I := by
    intro t ht p hp
    rw [p.as_sum]
    refine Submodule.sum_mem I fun m hm => ?_
    have hne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hdeg := (MvPolynomial.mem_homogeneousSubmodule t p).mp hp hne
    have hsum : ∑ j : Fin 4, m j = t := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    have hex : ∃ j₀ : Fin 4, 1 ≤ m j₀ := by
      by_contra hall
      push Not at hall
      have : ∑ j : Fin 4, m j = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.lt_one_iff.mp (hall j))
      omega
    rcases hex with ⟨j₀, hj₀⟩
    have hsplit : m = (m - Finsupp.single j₀ 1) + Finsupp.single j₀ 1 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]
    have hmon : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single j₀ 1) (p.coeff m) * MvPolynomial.X j₀ := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← hsplit]
    rw [hmon]
    exact Ideal.mul_mem_left I _ (hX_mem j₀)
  have hpiece_bot : ∀ t : ℕ, 1 ≤ t → OMA.S_arxiv_2212_09890.piece I t = ⊥ := by
    intro t ht
    rw [eq_bot_iff]
    rintro x ⟨p, hp, rfl⟩
    rw [Submodule.mem_bot]
    change Ideal.Quotient.mk I p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hhomog_mem t ht p hp)
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  intro t
  have h1 : OMA.S_arxiv_2212_09890.piece I (t + 1) = ⊥ := hpiece_bot (t + 1) (by omega)
  have hfr : Module.finrank k (OMA.S_arxiv_2212_09890.piece I (t + 1)) = 0 := by
    rw [h1]
    exact finrank_bot k (MvPolynomial (Fin 4) k ⧸ I)
  have hmap : (OMA.S_arxiv_2212_09890.piece I t).map
      (LinearMap.mulLeft k (Ideal.Quotient.mk I (0 : MvPolynomial (Fin 4) k))) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, _, rfl⟩
    simp
  rw [hmap, hfr, finrank_bot, Nat.min_zero]

def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d →
    ∀ F : Fin 4 → MvPolynomial (Fin 4) k,
      (∀ i, F i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k d) →
      FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F)) →
      (∃ L : Fin 4 → MvPolynomial (Fin 4) k,
        (∀ i, L i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1) ∧
        Ideal.span (Set.range F) = Ideal.span (Set.range fun i => L i ^ d)) →
      OMA.S_arxiv_2212_09890.HasWLP (Ideal.span (Set.range F))

def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d →
    ∀ F : Fin 4 → MvPolynomial (Fin 4) k,
      (∀ i, F i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k d) →
      FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F)) →
      (¬ ∃ L : Fin 4 → MvPolynomial (Fin 4) k,
        (∀ i, L i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1) ∧
        Ideal.span (Set.range F) = Ideal.span (Set.range fun i => L i ^ d)) →
      OMA.S_arxiv_2212_09890.HasWLP (Ideal.span (Set.range F))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_09890.main := by
  intro h1 h2 k _ _ _ d hd F hF hfin
  by_cases hd1 : d = 1
  · subst hd1
    exact hasWLP_deg_one F hF hfin
  · have hd2 : 2 ≤ d := by omega
    by_cases hpow : ∃ L : Fin 4 → MvPolynomial (Fin 4) k,
        (∀ i, L i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1) ∧
        Ideal.span (Set.range F) = Ideal.span (Set.range fun i => L i ^ d)
    · exact h1 k d hd2 F hF hfin hpow
    · exact h2 k d hd2 F hF hfin hpow

end OMA.R_arxiv_2212_09890_R1
