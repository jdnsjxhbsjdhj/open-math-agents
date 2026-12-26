import OMAReductions.R_mo_217638_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_217638_R1_H2_R1_H2_R1_H2

open MvPolynomial

private lemma sum_finsupp_eq_deg {K : Type} [CommSemiring K] {n d : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    ∑ i : Fin n, m i = d := by
  have hcoeff : MvPolynomial.coeff m f ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hcoeff
  have hsum : m.degree = ∑ i : Fin n, m i := by
    change m.sum (fun _ k => k) = _
    exact Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)
  omega

private lemma eq_single_of_le_sum {n d : ℕ} (i0 : Fin n) {m : Fin n →₀ ℕ}
    (hsum : ∑ i : Fin n, m i = d) (hge : d ≤ m i0) :
    m = Finsupp.single i0 d := by
  have hle : m i0 ≤ ∑ i : Fin n, m i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have heq0 : m i0 = d := le_antisymm (hsum ▸ hle) hge
  have hrest : ∑ i ∈ Finset.univ.erase i0, m i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => m i) (Finset.mem_univ i0)
    omega
  ext i
  by_cases hi : i = i0
  · subst hi
    simp [heq0]
  · have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hzero : m i = 0 := (Finset.sum_eq_zero_iff.mp hrest) i hmem
    simp [hi, hzero]

private lemma eval_e0_eq_coeff {K : Type} [CommSemiring K] {n d : ℕ} (i0 : Fin n)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval (fun i : Fin n => if i = i0 then (1 : K) else 0) f =
      MvPolynomial.coeff (Finsupp.single i0 d) f := by
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ m ∈ f.support,
      MvPolynomial.coeff m f * ∏ i : Fin n, (if i = i0 then (1 : K) else 0) ^ (m i) =
        if m = Finsupp.single i0 d then MvPolynomial.coeff m f else 0 := by
    intro m hm
    have hsum := sum_finsupp_eq_deg hf hm
    by_cases heq : m = Finsupp.single i0 d
    · subst heq
      have hprod : ∏ i : Fin n, (if i = i0 then (1 : K) else 0) ^ (Finsupp.single i0 d i) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        by_cases hi : i = i0
        · subst hi; simp
        · simp [hi]
      rw [hprod, mul_one, if_pos rfl]
    · have hex : ∃ j : Fin n, j ≠ i0 ∧ m j ≠ 0 := by
        by_contra hno
        push Not at hno
        apply heq
        have hmi0 : d ≤ m i0 := by
          have h1 : ∑ i : Fin n, m i = m i0 := by
            rw [Finset.sum_eq_single i0]
            · intro j _ hj; exact hno j hj
            · intro h; exact absurd (Finset.mem_univ i0) h
          omega
        exact eq_single_of_le_sum i0 hsum hmi0
      rcases hex with ⟨j, hjne, hmj⟩
      have hprod0 : ∏ i : Fin n, (if i = i0 then (1 : K) else 0) ^ (m i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hjne, hmj]
      rw [hprod0, mul_zero, if_neg heq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single i0 d ∈ f.support
  · rw [Finset.sum_ite_eq' f.support (Finsupp.single i0 d) (fun m => MvPolynomial.coeff m f)]
    simp [hmem]
  · rw [Finset.sum_ite_eq' f.support (Finsupp.single i0 d) (fun m => MvPolynomial.coeff m f)]
    simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]

private lemma line_poly_eval {K : Type} [CommSemiring K] {n : ℕ} (i0 i1 : Fin n)
    (f : MvPolynomial (Fin n) K) (r : K) :
    (MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin n => if i = i0 then Polynomial.X else if i = i1 then 1 else 0) f).eval r =
      MvPolynomial.eval (fun i : Fin n => if i = i0 then r else if i = i1 then 1 else 0) f := by
  change Polynomial.evalRingHom r
      (MvPolynomial.eval₂ Polynomial.C
        (fun i : Fin n => if i = i0 then Polynomial.X else if i = i1 then 1 else 0) f) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id K := by
    ext a
    simp
  rw [hC]
  change MvPolynomial.eval
      (fun i : Fin n => Polynomial.evalRingHom r
        (if i = i0 then Polynomial.X else if i = i1 then 1 else 0)) f = _
  refine congr_arg (fun w => MvPolynomial.eval w f) ?_
  ext i
  split_ifs <;> simp

private lemma line_poly_natDegree {K : Type} [Field K] {n d : ℕ} (i0 i1 : Fin n) (hne : i0 ≠ i1)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (he0 : MvPolynomial.eval (fun i : Fin n => if i = i0 then (1 : K) else 0) f ≠ 0) :
    (MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin n => if i = i0 then Polynomial.X else if i = i1 then 1 else 0) f).natDegree =
      d := by
  let v : Fin n → Polynomial K :=
    fun i => if i = i0 then Polynomial.X else if i = i1 then 1 else 0
  let g : Polynomial K := MvPolynomial.eval₂ Polynomial.C v f
  have hg_sum : g = ∑ m ∈ f.support,
      Polynomial.C (MvPolynomial.coeff m f) * ∏ i : Fin n, (v i) ^ (m i) := by
    dsimp [g]
    rw [MvPolynomial.eval₂_eq']
  have hprod_eval : ∀ m ∈ f.support,
      (∏ i : Fin n, (v i) ^ (m i) = Polynomial.X ^ (m i0) ∨ ∏ i : Fin n, (v i) ^ (m i) = 0) := by
    intro m _
    by_cases hex : ∃ j : Fin n, j ≠ i0 ∧ j ≠ i1 ∧ m j ≠ 0
    · right
      rcases hex with ⟨j, hj0, hj1, hmj⟩
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [v, hj0, hj1, hmj]
    · left
      push Not at hex
      rw [Finset.prod_eq_single i0]
      · simp [v]
      · intro j _ hj0
        by_cases hj1 : j = i1
        · subst hj1
          simp [v, hj0]
        · have hmj : m j = 0 := hex j hj0 hj1
          simp [hmj]
      · intro h
        exact absurd (Finset.mem_univ i0) h
  have hle : g.natDegree ≤ d := by
    rw [hg_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, ?_⟩
    intro m hm
    dsimp only [Function.comp_apply]
    have hsum := sum_finsupp_eq_deg hf hm
    have hmi0 : m i0 ≤ d := by
      have h1 : m i0 ≤ ∑ i : Fin n, m i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    rcases hprod_eval m hm with hpow | hzero
    · rw [hpow]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le (m i0)).trans hmi0)
    · rw [hzero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le d
  have hcoeff_d : g.coeff d = MvPolynomial.coeff (Finsupp.single i0 d) f := by
    rw [hg_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ f.support,
        (Polynomial.C (MvPolynomial.coeff m f) * ∏ i : Fin n, (v i) ^ (m i)).coeff d =
          if m = Finsupp.single i0 d then MvPolynomial.coeff m f else 0 := by
      intro m hm
      have hsum := sum_finsupp_eq_deg hf hm
      rcases hprod_eval m hm with hpow | hzero
      · rw [hpow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmd : d = m i0
        · have hmeq : m = Finsupp.single i0 d := eq_single_of_le_sum i0 hsum (by omega)
          rw [if_pos hmd, mul_one, if_pos hmeq]
        · have hmne : m ≠ Finsupp.single i0 d := by
            intro hmeq
            apply hmd
            simp [hmeq]
          rw [if_neg hmd, mul_zero, if_neg hmne]
      · rw [hzero, mul_zero, Polynomial.coeff_zero]
        have hmne : m ≠ Finsupp.single i0 d := by
          intro hmeq
          subst hmeq
          have h1 : ∏ i : Fin n, (v i) ^ (Finsupp.single i0 d i) = Polynomial.X ^ d := by
            rw [Finset.prod_eq_single i0]
            · simp [v]
            · intro j _ hj0
              simp [hj0]
            · intro h
              exact absurd (Finset.mem_univ i0) h
          rw [h1] at hzero
          exact pow_ne_zero d Polynomial.X_ne_zero hzero
        rw [if_neg hmne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single i0 d ∈ f.support
    · rw [Finset.sum_ite_eq' f.support (Finsupp.single i0 d) (fun m => MvPolynomial.coeff m f)]
      simp [hmem]
    · rw [Finset.sum_ite_eq' f.support (Finsupp.single i0 d) (fun m => MvPolynomial.coeff m f)]
      simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
  have hne_coeff : g.coeff d ≠ 0 := by
    rw [hcoeff_d, ← eval_e0_eq_coeff i0 hf]
    exact he0
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hne_coeff

end OMA.P_mo_217638_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1_H2_R1.H2 := by
  intro p d n hn hd hndiv K _ hcl f hf
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  let e0 : Fin n → K := fun i => if i = i0 then 1 else 0
  by_cases he0 : MvPolynomial.eval e0 f = 0
  · refine ⟨e0, ?_, he0⟩
    intro h0
    have := congr_fun h0 i0
    simp [e0] at this
  · let g : Polynomial K := MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin n => if i = i0 then Polynomial.X else if i = i1 then 1 else 0) f
    have hdeg : g.natDegree = d :=
      OMA.P_mo_217638_R1_H2_R1_H2_R1_H2.line_poly_natDegree i0 i1 hne01 hf he0
    rcases hcl g (by omega) (by rwa [hdeg]) with ⟨r, hr⟩
    let x : Fin n → K := fun i => if i = i0 then r else if i = i1 then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 i1
      simp [x, hne01.symm] at this
    · rw [← OMA.P_mo_217638_R1_H2_R1_H2_R1_H2.line_poly_eval i0 i1 f r]
      exact hr
