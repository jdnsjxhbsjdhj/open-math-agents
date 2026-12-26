import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1
-- Credit: @bigdegenenergy
-- Reduces the bounded-degree algebraic independence measure for (pi, omega) on all nonzero
-- bivariate integer polynomials to four modular components via UFD factorization in Z[X, Y]:
-- (H1) Bivariate Gel'fond multi-factor height inequality,
-- (H2) Chudnovsky's qualitative algebraic independence of pi and omega (for bounded-height factors),
-- (H3) Univariate transcendence measures for pi and omega at bounded degree, and
-- (H4) Irreducible genuinely-bivariate algebraic independence measure for (pi, omega).

/-!
# Reduction of the bounded-degree algebraic independence measure for `(pi, omega)`

Factors arbitrary nonzero bivariate integer polynomials in `Z[X, Y]` into irreducibles via UFD
factorization and bounds factor heights using Gel'fond's multi-factor height inequality.
-/

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1

open Real

private noncomputable def maxCoeff (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  P.support.sup (fun m => (P.coeff m).natAbs)

private lemma finsupp_fin2_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma maxCoeff_pos {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    1 ≤ maxCoeff P := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm⟩ := hne
  have hc : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr hc
  exact le_trans h1 (Finset.le_sup (f := fun m => (P.coeff m).natAbs) hm)

private lemma abs_coeff_le_maxCoeff (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    |((P.coeff m : ℤ) : ℝ)| ≤ (maxCoeff P : ℝ) := by
  by_cases hm : m ∈ P.support
  · have hle : (P.coeff m).natAbs ≤ maxCoeff P :=
      Finset.le_sup (f := fun m => (P.coeff m).natAbs) hm
    have hcast : ((P.coeff m).natAbs : ℝ) = |((P.coeff m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← hcast]
    exact_mod_cast hle
  · have hc : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hc]
    simp

private lemma maxCoeff_le_of_forall {P : MvPolynomial (Fin 2) ℤ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ m : Fin 2 →₀ ℕ, |((P.coeff m : ℤ) : ℝ)| ≤ C) :
    (maxCoeff P : ℝ) ≤ C := by
  by_cases hne : P.support.Nonempty
  · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup P.support hne (fun m => (P.coeff m).natAbs)
    have hmc : maxCoeff P = (P.coeff m).natAbs := by
      simpa [maxCoeff, Finset.sup'_eq_sup] using hm
    rw [hmc]
    have hcast : ((P.coeff m).natAbs : ℝ) = |((P.coeff m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact h m
  · have h0 : P.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmc : maxCoeff P = 0 := by
      simp [maxCoeff, h0]
    rw [hmc]
    simpa using hC

private lemma maxCoeff_neg (P : MvPolynomial (Fin 2) ℤ) :
    maxCoeff (-P) = maxCoeff P := by
  have hsupp : (-P).support = P.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  unfold maxCoeff
  rw [hsupp]
  refine Finset.sup_congr rfl fun m _ => ?_
  simp

private lemma eq_C_of_totalDegree_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : P.totalDegree = 0) : P = MvPolynomial.C (P.coeff 0) := by
  ext m
  by_cases hm0 : m = 0
  · subst hm0
    rw [MvPolynomial.coeff_C]
    simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm0)]
    by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    rw [finsupp_fin2_sum, h] at hle
    apply hm0
    ext i
    fin_cases i <;> simp <;> omega

private lemma isUnit_mvPoly_int {u : MvPolynomial (Fin 2) ℤ} (hu : IsUnit u) :
    u = 1 ∨ u = -1 := by
  rcases hu with ⟨⟨u, v, huv, _⟩, rfl⟩
  change u = 1 ∨ u = -1
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at huv
    exact zero_ne_one huv
  have hdeg : u.totalDegree + v.totalDegree = 0 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0, huv, MvPolynomial.totalDegree_one]
  have hu_deg : u.totalDegree = 0 := by omega
  have hv_deg : v.totalDegree = 0 := by omega
  have huC := eq_C_of_totalDegree_eq_zero u hu_deg
  have hvC := eq_C_of_totalDegree_eq_zero v hv_deg
  have hmul : u.coeff 0 * v.coeff 0 = 1 := by
    have h1 : MvPolynomial.C (u.coeff 0 * v.coeff 0) = (1 : MvPolynomial (Fin 2) ℤ) := by
      rw [map_mul, ← huC, ← hvC, huv]
    have h2 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff 0) h1
    rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_one, if_pos rfl] at h2
    exact h2
  have hunit : IsUnit (u.coeff 0) := isUnit_iff_exists_inv.mpr ⟨v.coeff 0, hmul⟩
  rcases Int.isUnit_iff.mp hunit with h1 | hneg1
  · left
    rw [huC, h1, map_one]
  · right
    rw [huC, hneg1, map_neg, map_one]

private lemma list_prod_ne_zero {L : List (MvPolynomial (Fin 2) ℤ)}
    (hL : ∀ Q ∈ L, Q ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL Q (by simp)) (ih fun R hR => hL R (by simp [hR]))

private lemma totalDegree_list_prod {L : List (MvPolynomial (Fin 2) ℤ)}
    (hL : ∀ Q ∈ L, Q ≠ 0) :
    L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    have hQ : Q ≠ 0 := hL Q (by simp)
    have htl : ∀ R ∈ tl, R ≠ 0 := fun R hR => hL R (by simp [hR])
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain hQ (list_prod_ne_zero htl), ih htl]

private lemma aeval_list_prod_abs (x y : ℝ) (L : List (MvPolynomial (Fin 2) ℤ)) :
    |MvPolynomial.aeval ![x, y] L.prod| =
      (L.map (fun Q => |MvPolynomial.aeval ![x, y] Q|)).prod := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.prod_cons, map_mul, abs_mul, List.map_cons, List.prod_cons, ih]

private lemma aeval_fin2_eq (P : MvPolynomial (Fin 2) ℤ) (x y : ℝ) :
    MvPolynomial.aeval ![x, y] P =
      ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

private lemma degreeOf_le_of_mem_support {P : MvPolynomial (Fin 2) ℤ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) (i : Fin 2) : m i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hm

private lemma extract_univar_zero (Q : MvPolynomial (Fin 2) ℤ) (x y : ℝ)
    (hQ : Q ≠ 0) (hdeg1 : Q.degreeOf 1 = 0) :
    ∃ p : Polynomial ℤ,
      p ≠ 0 ∧
      p.natDegree ≤ Q.totalDegree ∧
      (∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ (maxCoeff Q : ℝ)) ∧
      Polynomial.aeval x p = MvPolynomial.aeval ![x, y] Q := by
  let p : Polynomial ℤ :=
    ∑ k ∈ Finset.range (Q.totalDegree + 1),
      Polynomial.monomial k (Q.coeff (Finsupp.single (0 : Fin 2) k))
  have hcoeff : ∀ k : ℕ, p.coeff k = Q.coeff (Finsupp.single (0 : Fin 2) k) := by
    intro k
    dsimp [p]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < Q.totalDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    · have hsum0 :
          (∑ j ∈ Finset.range (Q.totalDegree + 1),
            (Polynomial.monomial j (Q.coeff (Finsupp.single (0 : Fin 2) j))).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := by
          have hjlt := Finset.mem_range.mp hj
          omega
        simp [Polynomial.coeff_monomial, hjk]
      rw [hsum0]
      symm
      by_contra hne
      have hmem : Finsupp.single (0 : Fin 2) k ∈ Q.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hmem
      rw [finsupp_fin2_sum] at hle
      simp at hle
      omega
  have hp_ne : p ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero (hdeg1 ▸ degreeOf_le_of_mem_support hm 1)
    have hmeq : m = Finsupp.single (0 : Fin 2) (m 0) := by
      ext i
      fin_cases i <;> simp [hm1]
    intro hp0
    have hc : p.coeff (m 0) = 0 := by rw [hp0]; simp
    rw [hcoeff, ← hmeq] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hp_deg : p.natDegree ≤ Q.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    by_contra hne
    have hmem : Finsupp.single (0 : Fin 2) k ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    rw [finsupp_fin2_sum] at hle
    simp at hle
    omega
  have hp_coeff : ∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ (maxCoeff Q : ℝ) := by
    intro k
    rw [hcoeff]
    exact abs_coeff_le_maxCoeff Q _
  have hp_eval : Polynomial.aeval x p = MvPolynomial.aeval ![x, y] Q := by
    rw [aeval_fin2_eq]
    dsimp [p]
    rw [map_sum]
    have hterm :
        ∀ k : ℕ,
          Polynomial.aeval x (Polynomial.monomial k (Q.coeff (Finsupp.single (0 : Fin 2) k))) =
            ((Q.coeff (Finsupp.single (0 : Fin 2) k) : ℤ) : ℝ) * x ^ k := by
      intro k
      simp [Polynomial.aeval_monomial]
    simp_rw [hterm]
    let S : Finset (Fin 2 →₀ ℕ) :=
      (Finset.range (Q.totalDegree + 1)).image (Finsupp.single (0 : Fin 2))
    have hsub : Q.support ⊆ S := by
      intro m hm
      have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero (hdeg1 ▸ degreeOf_le_of_mem_support hm 1)
      have hle := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at hle
      rw [Finset.mem_image]
      refine ⟨m 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext i
      fin_cases i <;> simp [hm1]
    have hsum_eq :
        ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) =
          ∑ m ∈ S, ((Q.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) := by
      refine Finset.sum_subset hsub fun m _ hnot => ?_
      have hc : Q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
      simp [hc]
    rw [hsum_eq]
    dsimp [S]
    rw [Finset.sum_image (fun a _ b _ hab => Finsupp.single_injective (0 : Fin 2) hab)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  exact ⟨p, hp_ne, hp_deg, hp_coeff, hp_eval⟩

private lemma extract_univar_one (Q : MvPolynomial (Fin 2) ℤ) (x y : ℝ)
    (hQ : Q ≠ 0) (hdeg0 : Q.degreeOf 0 = 0) :
    ∃ p : Polynomial ℤ,
      p ≠ 0 ∧
      p.natDegree ≤ Q.totalDegree ∧
      (∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ (maxCoeff Q : ℝ)) ∧
      Polynomial.aeval y p = MvPolynomial.aeval ![x, y] Q := by
  let p : Polynomial ℤ :=
    ∑ k ∈ Finset.range (Q.totalDegree + 1),
      Polynomial.monomial k (Q.coeff (Finsupp.single (1 : Fin 2) k))
  have hcoeff : ∀ k : ℕ, p.coeff k = Q.coeff (Finsupp.single (1 : Fin 2) k) := by
    intro k
    dsimp [p]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < Q.totalDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    · have hsum0 :
          (∑ j ∈ Finset.range (Q.totalDegree + 1),
            (Polynomial.monomial j (Q.coeff (Finsupp.single (1 : Fin 2) j))).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := by
          have hjlt := Finset.mem_range.mp hj
          omega
        simp [Polynomial.coeff_monomial, hjk]
      rw [hsum0]
      symm
      by_contra hne
      have hmem : Finsupp.single (1 : Fin 2) k ∈ Q.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hmem
      rw [finsupp_fin2_sum] at hle
      simp at hle
      omega
  have hp_ne : p ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
    have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ degreeOf_le_of_mem_support hm 0)
    have hmeq : m = Finsupp.single (1 : Fin 2) (m 1) := by
      ext i
      fin_cases i <;> simp [hm0]
    intro hp0
    have hc : p.coeff (m 1) = 0 := by rw [hp0]; simp
    rw [hcoeff, ← hmeq] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hp_deg : p.natDegree ≤ Q.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    by_contra hne
    have hmem : Finsupp.single (1 : Fin 2) k ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    rw [finsupp_fin2_sum] at hle
    simp at hle
    omega
  have hp_coeff : ∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ (maxCoeff Q : ℝ) := by
    intro k
    rw [hcoeff]
    exact abs_coeff_le_maxCoeff Q _
  have hp_eval : Polynomial.aeval y p = MvPolynomial.aeval ![x, y] Q := by
    rw [aeval_fin2_eq]
    dsimp [p]
    rw [map_sum]
    have hterm :
        ∀ k : ℕ,
          Polynomial.aeval y (Polynomial.monomial k (Q.coeff (Finsupp.single (1 : Fin 2) k))) =
            ((Q.coeff (Finsupp.single (1 : Fin 2) k) : ℤ) : ℝ) * y ^ k := by
      intro k
      simp [Polynomial.aeval_monomial]
    simp_rw [hterm]
    let S : Finset (Fin 2 →₀ ℕ) :=
      (Finset.range (Q.totalDegree + 1)).image (Finsupp.single (1 : Fin 2))
    have hsub : Q.support ⊆ S := by
      intro m hm
      have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ degreeOf_le_of_mem_support hm 0)
      have hle := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at hle
      rw [Finset.mem_image]
      refine ⟨m 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext i
      fin_cases i <;> simp [hm0]
    have hsum_eq :
        ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) =
          ∑ m ∈ S, ((Q.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) := by
      refine Finset.sum_subset hsub fun m _ hnot => ?_
      have hc : Q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
      simp [hc]
    rw [hsum_eq]
    dsimp [S]
    rw [Finset.sum_image (fun a _ b _ hab => Finsupp.single_injective (1 : Fin 2) hab)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  exact ⟨p, hp_ne, hp_deg, hp_coeff, hp_eval⟩

private lemma finite_bounded_polys (Dmax M : ℕ) :
    {Q : MvPolynomial (Fin 2) ℤ | Q ≠ 0 ∧ Q.totalDegree ≤ Dmax ∧ maxCoeff Q ≤ M}.Finite := by
  let S : Set (MvPolynomial (Fin 2) ℤ) :=
    {Q | Q ≠ 0 ∧ Q.totalDegree ≤ Dmax ∧ maxCoeff Q ≤ M}
  let f : MvPolynomial (Fin 2) ℤ → (Fin (Dmax + 1) × Fin (Dmax + 1) → ℤ) :=
    fun Q p => Q.coeff (Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.2.1)
  have hf_img : f '' S ⊆ Set.pi Set.univ (fun _ => Set.Icc (-(M : ℤ)) (M : ℤ)) := by
    rintro _ ⟨Q, ⟨_, _, hM⟩, rfl⟩ p _
    have hle : (Q.coeff (Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.2.1)).natAbs ≤ M := by
      by_cases hm : Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.2.1 ∈ Q.support
      · exact le_trans (Finset.le_sup (f := fun m => (Q.coeff m).natAbs) hm) hM
      · have hc := MvPolynomial.notMem_support_iff.mp hm
        simp [hc]
    have habs : |Q.coeff (Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.2.1)| ≤ (M : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hle
    exact abs_le.mp habs
  have hfin_pi : (Set.pi Set.univ (fun _ : Fin (Dmax + 1) × Fin (Dmax + 1) =>
      Set.Icc (-(M : ℤ)) (M : ℤ))).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hf_inj : Set.InjOn f S := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    ext m
    by_cases hdeg : m 0 + m 1 ≤ Dmax
    · have h0 : m 0 < Dmax + 1 := by omega
      have h1 : m 1 < Dmax + 1 := by omega
      have hmeq : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
        ext i
        fin_cases i <;> simp
      have hval := congrFun heq (⟨m 0, h0⟩, ⟨m 1, h1⟩)
      dsimp [f] at hval
      rwa [← hmeq] at hval
    · have hc1 : Q₁.coeff m = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [finsupp_fin2_sum] at hle
        have := hQ₁.2.1
        omega
      have hc2 : Q₂.coeff m = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [finsupp_fin2_sum] at hle
        have := hQ₂.2.1
        omega
      rw [hc1, hc2]
  exact Set.Finite.of_finite_image (hfin_pi.subset hf_img) hf_inj

private lemma aeval_ne_zero_of_algIndep {ω : ℝ}
    (hind : AlgebraicIndependent ℚ ![Real.pi, ω])
    {Q : MvPolynomial (Fin 2) ℤ} (hQ : Q ≠ 0) :
    MvPolynomial.aeval ![Real.pi, ω] Q ≠ 0 := by
  let Qq : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) Q
  have hQq_ne : Qq ≠ 0 := by
    intro h0
    apply hQ
    ext m
    have hm := congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff m) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hm
    exact Int.cast_eq_zero.mp hm
  have heval : MvPolynomial.aeval ![Real.pi, ω] Q = MvPolynomial.aeval ![Real.pi, ω] Qq := by
    dsimp [Qq]
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
  rw [heval]
  intro h0
  exact hQq_ne (hind.eq_zero_of_aeval_eq_zero Qq h0)

private lemma list_prod_le_prod {L : List (MvPolynomial (Fin 2) ℤ)}
    {f g : MvPolynomial (Fin 2) ℤ → ℝ}
    (hf0 : ∀ Q ∈ L, 0 ≤ f Q) (hfg : ∀ Q ∈ L, f Q ≤ g Q) :
    (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    have htl0 : 0 ≤ (tl.map f).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨R, hR, rfl⟩; exact hf0 R (by simp [hR]))
    exact mul_le_mul (hfg Q (by simp))
      (ih (fun R hR => hf0 R (by simp [hR])) (fun R hR => hfg R (by simp [hR])))
      htl0 (le_trans (hf0 Q (by simp)) (hfg Q (by simp)))

private lemma list_prod_pow_exp (δ c : ℝ) (L : List (MvPolynomial (Fin 2) ℤ))
    (g : MvPolynomial (Fin 2) ℤ → ℝ) :
    (L.map (fun Q => δ ^ Q.totalDegree * Real.exp (-(c * g Q)))).prod =
      δ ^ (L.map MvPolynomial.totalDegree).sum * Real.exp (-(c * (L.map g).sum)) := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, pow_add]
    have hexp :
        Real.exp (-(c * g Q)) * Real.exp (-(c * (tl.map g).sum)) =
          Real.exp (-(c * (g Q + (tl.map g).sum))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (δ ^ Q.totalDegree * Real.exp (-(c * g Q))) *
            (δ ^ (tl.map MvPolynomial.totalDegree).sum * Real.exp (-(c * (tl.map g).sum)))
        = (δ ^ Q.totalDegree * δ ^ (tl.map MvPolynomial.totalDegree).sum) *
            (Real.exp (-(c * g Q)) * Real.exp (-(c * (tl.map g).sum))) := by ring
      _ = (δ ^ Q.totalDegree * δ ^ (tl.map MvPolynomial.totalDegree).sum) *
            Real.exp (-(c * (g Q + (tl.map g).sum))) := by rw [hexp]

private lemma list_sum_log_maxCoeff {L : List (MvPolynomial (Fin 2) ℤ)}
    (hL : ∀ Q ∈ L, Q ≠ 0) :
    (L.map (fun Q => Real.log (maxCoeff Q : ℝ))).sum =
      Real.log ((L.map maxCoeff).prod : ℝ) := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    have hQpos : (0 : ℝ) < (maxCoeff Q : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (maxCoeff_pos (hL Q (by simp))))
    have htl_pos : (0 : ℝ) < ((tl.map maxCoeff).prod : ℝ) := by
      have hnat : 0 < (tl.map maxCoeff).prod := by
        refine List.prod_pos ?_
        intro a ha
        rcases List.mem_map.mp ha with ⟨R, hR, rfl⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (maxCoeff_pos (hL R (by simp [hR])))
      exact_mod_cast hnat
    rw [List.map_cons, List.sum_cons, ih (fun R hR => hL R (by simp [hR])),
      List.map_cons, List.prod_cons, Nat.cast_mul, Real.log_mul hQpos.ne' htl_pos.ne']

/-- Bivariate Gel'fond multi-factor height inequality: for any list of nonzero polynomials in
`Z[X, Y]` whose total degrees sum to at most `D`, the product of their maximum coefficient
magnitudes is bounded by `2 ^ (D * (D + 1)) * (D + 1) ^ 2` times the maximum coefficient
magnitude of their product. -/
def H1 : Prop :=
  let mc : MvPolynomial (Fin 2) ℤ → ℕ := fun Q => Q.support.sup (fun m => (Q.coeff m).natAbs)
  ∀ (D : ℕ) (L : List (MvPolynomial (Fin 2) ℤ)),
    (∀ Q ∈ L, Q ≠ 0) →
    (L.map MvPolynomial.totalDegree).sum ≤ D →
    ((L.map mc).prod : ℝ) ≤
      (2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2) * (mc L.prod : ℝ)

/-- Chudnovsky's theorem (1976): `pi` and the half-lemniscate constant `omega` are algebraically
independent over `Q`. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  AlgebraicIndependent ℚ ![Real.pi, ω]

/-- Univariate transcendence measures for `pi` (Mahler-Feldman) and `omega` (Reyssat-Philippon)
at bounded degree `D <= 3 * 10 ^ 14`. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (p : Polynomial ℤ),
    1 ≤ D →
    D ≤ 3 * 10 ^ 14 →
    H₁ ≤ H →
    p ≠ 0 →
    p.natDegree ≤ D →
    (∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H) ≤ |Polynomial.aeval Real.pi p| ∧
    Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H) ≤ |Polynomial.aeval ω p|

/-- Irreducible genuinely-bivariate algebraic independence measure for `(pi, omega)` at bounded
degree `D <= 3 * 10 ^ 14`. -/
def H4 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℤ),
    1 ≤ D →
    D ≤ 3 * 10 ^ 14 →
    H₁ ≤ H →
    Irreducible P →
    1 ≤ P.degreeOf 0 →
    1 ≤ P.degreeOf 1 →
    P.totalDegree ≤ D →
    (∀ m : Fin 2 →₀ ℕ, |((P.coeff m : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H) ≤
      |MvPolynomial.aeval ![Real.pi, ω] P|

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h3 with ⟨H₁_u, hH3⟩
  rcases h4 with ⟨H₁_b, hH4⟩
  let Dmax : ℕ := 3 * 10 ^ 14
  let H₁ : ℝ := max 0 (max H₁_u H₁_b)
  have hH₁_u : H₁_u ≤ H₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH₁_b : H₁_b ≤ H₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  let M : ℕ := Nat.ceil (Real.exp H₁)
  let S_small : Set (MvPolynomial (Fin 2) ℤ) :=
    {Q | Q ≠ 0 ∧ Q.totalDegree ≤ Dmax ∧ maxCoeff Q ≤ M}
  have hS_fin : S_small.Finite := finite_bounded_polys Dmax M
  let F_small : Finset (MvPolynomial (Fin 2) ℤ) := hS_fin.toFinset
  let δ : ℝ :=
    if hne : F_small.Nonempty then
      min 1 (F_small.inf' hne (fun Q => |MvPolynomial.aeval ![Real.pi, ω] Q|))
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro Q hQ
      have hQm : Q ∈ S_small := hS_fin.mem_toFinset.mp hQ
      exact abs_pos.mpr (aeval_ne_zero_of_algIndep h2 hQm.1)
    · exact zero_lt_one
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_bound : ∀ Q ∈ S_small, δ ≤ |MvPolynomial.aeval ![Real.pi, ω] Q| := by
    intro Q hQ
    have hQm : Q ∈ F_small := hS_fin.mem_toFinset.mpr hQ
    have hne : F_small.Nonempty := ⟨Q, hQm⟩
    dsimp [δ]
    rw [dif_pos hne]
    exact le_trans (min_le_right _ _) (Finset.inf'_le (fun R => |MvPolynomial.aeval ![Real.pi, ω] R|) hQm)
  let CG : ℝ := Real.log ((2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2))
  have hCG_nonneg : 0 ≤ CG := by
    dsimp [CG]
    apply Real.log_nonneg
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (Dmax * (Dmax + 1)) := one_le_pow₀ (by norm_num)
    have hsq : (1 : ℝ) ≤ (Dmax + 1 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Dmax + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) Dmax]
      exact one_le_pow₀ h1
    exact one_le_mul_of_one_le_of_one_le hpow hsq
  have hlogδ_nonpos : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le hδ_le1
  let K₀ : ℝ := -(Dmax : ℝ) * Real.log δ
  have hK₀_nonneg : 0 ≤ K₀ := by
    dsimp [K₀]
    nlinarith
  let H₀ : ℝ := max 1 (9 * CG + K₀ / (10 : ℝ) ^ 9 + 1)
  refine ⟨H₀, ?_⟩
  intro D H P hD1 hDmax hHH0 hP_ne hP_deg hP_coeff
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hHH0)
  have hH_ge_big : 9 * CG + K₀ / (10 : ℝ) ^ 9 + 1 ≤ H := le_trans (le_max_right _ _) hHH0
  obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP_ne
  let L : List (MvPolynomial (Fin 2) ℤ) := f.toList
  have hL_prod_eq : L.prod = f.prod := by
    rw [← Multiset.prod_coe, Multiset.coe_toList]
  have hL_irred : ∀ Q ∈ L, Irreducible Q := by
    intro Q hQ
    exact (hf_prime Q (Multiset.mem_toList.mp hQ)).irreducible
  have hL_ne : ∀ Q ∈ L, Q ≠ 0 := by
    intro Q hQ
    exact (hf_prime Q (Multiset.mem_toList.mp hQ)).ne_zero
  rcases hf_assoc with ⟨u, hu⟩
  rw [← hL_prod_eq] at hu
  have hu_pm : (u : MvPolynomial (Fin 2) ℤ) = 1 ∨ (u : MvPolynomial (Fin 2) ℤ) = -1 :=
    isUnit_mvPoly_int u.isUnit
  have hP_eval_eq : |MvPolynomial.aeval ![Real.pi, ω] P| =
      (L.map (fun Q => |MvPolynomial.aeval ![Real.pi, ω] Q|)).prod := by
    rw [← hu, map_mul, abs_mul, aeval_list_prod_abs]
    rcases hu_pm with hu1 | hu1
    · rw [hu1, map_one, abs_one, mul_one]
    · rw [hu1, map_neg, map_one, abs_neg, abs_one, mul_one]
  have hP_deg_eq : (L.map MvPolynomial.totalDegree).sum = P.totalDegree := by
    rw [← totalDegree_list_prod hL_ne, ← hu]
    rcases hu_pm with hu1 | hu1
    · rw [hu1, mul_one]
    · rw [hu1, mul_neg, mul_one, MvPolynomial.totalDegree_neg]
  have hP_mc_eq : maxCoeff L.prod = maxCoeff P := by
    rw [← hu]
    rcases hu_pm with hu1 | hu1
    · rw [hu1, mul_one]
    · rw [hu1, mul_neg, mul_one, maxCoeff_neg]
  have hL_deg_sum_le : (L.map MvPolynomial.totalDegree).sum ≤ D := hP_deg_eq ▸ hP_deg
  set c : ℝ := 9 * (10 : ℝ) ^ 9 * (D : ℝ) ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hfactor_bound :
      ∀ Q ∈ L,
        δ ^ Q.totalDegree * Real.exp (-(c * Real.log (maxCoeff Q : ℝ))) ≤
          |MvPolynomial.aeval ![Real.pi, ω] Q| := by
    intro Q hQ
    have hQ_ne : Q ≠ 0 := hL_ne Q hQ
    have hQ_irred : Irreducible Q := hL_irred Q hQ
    have hQ_mc_ge1 : (1 : ℝ) ≤ (maxCoeff Q : ℝ) := by exact_mod_cast maxCoeff_pos hQ_ne
    have hQ_mc_pos : (0 : ℝ) < (maxCoeff Q : ℝ) := lt_of_lt_of_le zero_lt_one hQ_mc_ge1
    set hQ_log : ℝ := Real.log (maxCoeff Q : ℝ)
    have hhQ_nonneg : 0 ≤ hQ_log := Real.log_nonneg hQ_mc_ge1
    have hexp_le1 : Real.exp (-(c * hQ_log)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hQ_deg_le_D : Q.totalDegree ≤ D := by
      have hmem : Q.totalDegree ∈ L.map MvPolynomial.totalDegree :=
        List.mem_map.mpr ⟨Q, hQ, rfl⟩
      exact le_trans (List.le_sum_of_mem hmem) hL_deg_sum_le
    have hQ_deg_le_Dmax : Q.totalDegree ≤ Dmax := le_trans hQ_deg_le_D hDmax
    by_cases hdeg0 : Q.totalDegree = 0
    · rw [hdeg0, pow_zero, one_mul]
      have hQC := eq_C_of_totalDegree_eq_zero Q hdeg0
      have hc0_ne : Q.coeff 0 ≠ 0 := by
        intro h0
        apply hQ_ne
        rw [hQC, h0, map_zero]
      have hge1 : (1 : ℝ) ≤ |MvPolynomial.aeval ![Real.pi, ω] Q| := by
        rw [hQC, MvPolynomial.aeval_C]
        change (1 : ℝ) ≤ |((Q.coeff 0 : ℤ) : ℝ)|
        have h1 : (1 : ℤ) ≤ |Q.coeff 0| := Int.one_le_abs hc0_ne
        exact_mod_cast h1
      exact le_trans hexp_le1 hge1
    · have hQ_deg_ge1 : 1 ≤ Q.totalDegree := Nat.pos_of_ne_zero hdeg0
      by_cases hsmall : hQ_log < H₁
      · have hmc_le_M : maxCoeff Q ≤ M := by
          have hlt : (maxCoeff Q : ℝ) < Real.exp H₁ := by
            rw [← Real.exp_log hQ_mc_pos]
            exact Real.exp_lt_exp.mpr hsmall
          exact_mod_cast (le_trans hlt.le (Nat.le_ceil (Real.exp H₁)))
        have hQ_mem : Q ∈ S_small := ⟨hQ_ne, hQ_deg_le_Dmax, hmc_le_M⟩
        have hQ_ge_δ : δ ≤ |MvPolynomial.aeval ![Real.pi, ω] Q| := hδ_bound Q hQ_mem
        have hpow_le : δ ^ Q.totalDegree ≤ δ := by
          have h1 : δ ^ Q.totalDegree ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le1 hQ_deg_ge1
          simpa using h1
        calc δ ^ Q.totalDegree * Real.exp (-(c * hQ_log))
            ≤ δ * 1 := mul_le_mul hpow_le hexp_le1 (Real.exp_pos _).le hδ_pos.le
          _ = δ := mul_one δ
          _ ≤ |MvPolynomial.aeval ![Real.pi, ω] Q| := hQ_ge_δ
      · push Not at hsmall
        have hQ_coeff_exp : ∀ m : Fin 2 →₀ ℕ, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp hQ_log := by
          intro m
          rw [Real.exp_log hQ_mc_pos]
          exact abs_coeff_le_maxCoeff Q m
        have hQ_lower :
            Real.exp (-(9 * (10 : ℝ) ^ 9) * (Q.totalDegree : ℝ) ^ 2 * hQ_log) ≤
              |MvPolynomial.aeval ![Real.pi, ω] Q| := by
          by_cases hd1 : Q.degreeOf 1 = 0
          · obtain ⟨p, hp_ne, hp_deg, hp_coeff, hp_eval⟩ :=
              extract_univar_zero Q Real.pi ω hQ_ne hd1
            have hp_exp : ∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp hQ_log := by
              intro k
              rw [Real.exp_log hQ_mc_pos]
              exact hp_coeff k
            have hres := (hH3 Q.totalDegree hQ_log p hQ_deg_ge1 hQ_deg_le_Dmax
              (le_trans hH₁_u hsmall) hp_ne hp_deg hp_exp).1
            rwa [hp_eval] at hres
          · by_cases hd0 : Q.degreeOf 0 = 0
            · obtain ⟨p, hp_ne, hp_deg, hp_coeff, hp_eval⟩ :=
                extract_univar_one Q Real.pi ω hQ_ne hd0
              have hp_exp : ∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp hQ_log := by
                intro k
                rw [Real.exp_log hQ_mc_pos]
                exact hp_coeff k
              have hres := (hH3 Q.totalDegree hQ_log p hQ_deg_ge1 hQ_deg_le_Dmax
                (le_trans hH₁_u hsmall) hp_ne hp_deg hp_exp).2
              rwa [hp_eval] at hres
            · exact hH4 Q.totalDegree hQ_log Q hQ_deg_ge1 hQ_deg_le_Dmax
                (le_trans hH₁_b hsmall) hQ_irred (Nat.pos_of_ne_zero hd0)
                (Nat.pos_of_ne_zero hd1) le_rfl hQ_coeff_exp
        have hQ_deg_r : (Q.totalDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hQ_deg_le_D
        have hexp_mono :
            Real.exp (-(c * hQ_log)) ≤
              Real.exp (-(9 * (10 : ℝ) ^ 9) * (Q.totalDegree : ℝ) ^ 2 * hQ_log) := by
          apply Real.exp_le_exp.mpr
          have hsq : (Q.totalDegree : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
          dsimp [c]
          nlinarith
        have hpow_le1 : δ ^ Q.totalDegree ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
        calc δ ^ Q.totalDegree * Real.exp (-(c * hQ_log))
            ≤ 1 * Real.exp (-(c * hQ_log)) :=
              mul_le_mul_of_nonneg_right hpow_le1 (Real.exp_pos _).le
          _ = Real.exp (-(c * hQ_log)) := one_mul _
          _ ≤ Real.exp (-(9 * (10 : ℝ) ^ 9) * (Q.totalDegree : ℝ) ^ 2 * hQ_log) := hexp_mono
          _ ≤ |MvPolynomial.aeval ![Real.pi, ω] Q| := hQ_lower
  have hprod_ge :
      δ ^ (L.map MvPolynomial.totalDegree).sum *
          Real.exp (-(c * (L.map (fun Q => Real.log (maxCoeff Q : ℝ))).sum)) ≤
        |MvPolynomial.aeval ![Real.pi, ω] P| := by
    rw [hP_eval_eq, ← list_prod_pow_exp]
    exact list_prod_le_prod
      (fun Q _ => mul_nonneg (pow_nonneg hδ_pos.le _) (Real.exp_pos _).le)
      hfactor_bound
  have hsum_log : (L.map (fun Q => Real.log (maxCoeff Q : ℝ))).sum ≤ CG + H := by
    rw [list_sum_log_maxCoeff hL_ne]
    have hgelf := h1 D L hL_ne hL_deg_sum_le
    change ((L.map maxCoeff).prod : ℝ) ≤
      (2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ) at hgelf
    rw [hP_mc_eq] at hgelf
    have hmcP_le : (maxCoeff P : ℝ) ≤ Real.exp H :=
      maxCoeff_le_of_forall (Real.exp_pos H).le hP_coeff
    have hD_le_Dmax_r : (D : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hDmax
    have hDpow : (2 : ℝ) ^ (D * (D + 1)) ≤ (2 : ℝ) ^ (Dmax * (Dmax + 1)) := by
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.mul_le_mul hDmax (Nat.add_le_add_right hDmax 1)
    have hDsq : (D + 1 : ℝ) ^ 2 ≤ (Dmax + 1 : ℝ) ^ 2 := by nlinarith
    have hconst_le :
        (2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2) :=
      mul_le_mul hDpow hDsq (by positivity) (by positivity)
    have hprod_le :
        ((L.map maxCoeff).prod : ℝ) ≤
          ((2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2)) * Real.exp H := by
      calc ((L.map maxCoeff).prod : ℝ)
          ≤ ((2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2)) * (maxCoeff P : ℝ) := hgelf
        _ ≤ ((2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2)) * Real.exp H :=
            mul_le_mul hconst_le hmcP_le (by positivity) (by positivity)
    have hprod_pos : (0 : ℝ) < ((L.map maxCoeff).prod : ℝ) := by
      have hnat : 0 < (L.map maxCoeff).prod := by
        refine List.prod_pos ?_
        intro a ha
        rcases List.mem_map.mp ha with ⟨R, hR, rfl⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (maxCoeff_pos (hL_ne R hR))
      exact_mod_cast hnat
    have hconst_pos : (0 : ℝ) < (2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2) := by
      positivity
    calc Real.log ((L.map maxCoeff).prod : ℝ)
        ≤ Real.log (((2 : ℝ) ^ (Dmax * (Dmax + 1)) * ((Dmax + 1 : ℝ) ^ 2)) * Real.exp H) :=
          Real.log_le_log hprod_pos hprod_le
      _ = CG + H := by
          rw [Real.log_mul hconst_pos.ne' (Real.exp_pos H).ne', Real.log_exp]
  have hδ_pow_ge : Real.exp (-K₀) ≤ δ ^ (L.map MvPolynomial.totalDegree).sum := by
    have hdeg_le_Dmax : (L.map MvPolynomial.totalDegree).sum ≤ Dmax :=
      le_trans hL_deg_sum_le hDmax
    have h1 : δ ^ Dmax ≤ δ ^ (L.map MvPolynomial.totalDegree).sum :=
      pow_le_pow_of_le_one hδ_pos.le hδ_le1 hdeg_le_Dmax
    have h2 : Real.exp (-K₀) = δ ^ Dmax := by
      dsimp [K₀]
      rw [neg_mul, neg_neg, mul_comm, ← Real.rpow_def_of_pos hδ_pos, Real.rpow_natCast]
    linarith
  have hD_r_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hexp_cmp :
      -((10 : ℝ) ^ 10) * (D : ℝ) ^ 2 * H ≤ -(K₀ + c * (CG + H)) := by
    have h1 : K₀ ≤ (10 : ℝ) ^ 9 * (D : ℝ) ^ 2 * (K₀ / (10 : ℝ) ^ 9) := by
      have hK1 : (10 : ℝ) ^ 9 * (K₀ / (10 : ℝ) ^ 9) = K₀ := by ring
      have hK2 : K₀ / (10 : ℝ) ^ 9 ≥ 0 := by positivity
      nlinarith
    have h2 : c * CG + K₀ ≤ (10 : ℝ) ^ 9 * (D : ℝ) ^ 2 * H := by
      dsimp [c]
      nlinarith
    dsimp [c] at h2 ⊢
    nlinarith
  calc Real.exp (-((10 : ℝ) ^ 10) * (D : ℝ) ^ 2 * H)
      ≤ Real.exp (-(K₀ + c * (CG + H))) := Real.exp_le_exp.mpr hexp_cmp
    _ = Real.exp (-K₀) * Real.exp (-(c * (CG + H))) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ δ ^ (L.map MvPolynomial.totalDegree).sum *
          Real.exp (-(c * (L.map (fun Q => Real.log (maxCoeff Q : ℝ))).sum)) := by
        apply mul_le_mul hδ_pow_ge
        · apply Real.exp_le_exp.mpr
          nlinarith
        · exact (Real.exp_pos _).le
        · exact pow_nonneg hδ_pos.le _
    _ ≤ |MvPolynomial.aeval ![Real.pi, ω] P| := hprod_ge

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1
