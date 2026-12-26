import OMAStatements.S_mo_426168

open scoped BigOperators

namespace OMA.S_mo_426168.Proof

/-- Map a multiset of size `m` in `Fin 4` to its exponent vector in `Fin 4 →₀ ℕ`. -/
private noncomputable def symToFinsupp {m : ℕ} (s : Sym (Fin 4) m) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (s : Multiset (Fin 4)).count i)

private lemma symToFinsupp_apply {m : ℕ} (s : Sym (Fin 4) m) (i : Fin 4) :
    symToFinsupp s i = (s : Multiset (Fin 4)).count i := rfl

private lemma symToFinsupp_injective (m : ℕ) : Function.Injective (@symToFinsupp m) := by
  intro s t h
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  have := congrArg (fun d : Fin 4 →₀ ℕ => d i) h
  simpa [symToFinsupp_apply] using this

private lemma sum_count_eq_card (M : Multiset (Fin 4)) :
    ∑ i : Fin 4, M.count i = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq']

private lemma symToFinsupp_degree {m : ℕ} (s : Sym (Fin 4) m) :
    (symToFinsupp s).degree = m := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
  · simp only [smul_eq_mul, mul_one, symToFinsupp_apply, sum_count_eq_card]
    exact s.2
  · intro i; simp

private lemma finsupp_to_sym {m : ℕ} (d : Fin 4 →₀ ℕ) (hd : d.degree = m) :
    ∃ s : Sym (Fin 4) m, symToFinsupp s = d := by
  have hsum : ∑ i : Fin 4, d i = m := by
    have h1 := hd
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] at h1
    · simpa using h1
    · intro i; simp
  let M : Multiset (Fin 4) := Multiset.ofList
    (List.replicate (d 0) 0 ++ List.replicate (d 1) 1 ++
     List.replicate (d 2) 2 ++ List.replicate (d 3) 3)
  have hcard : M.card = m := by
    rw [Fin.sum_univ_four] at hsum
    simp only [M, Multiset.coe_card, List.length_append, List.length_replicate]
    omega
  let s : Sym (Fin 4) m := ⟨M, hcard⟩
  refine ⟨s, ?_⟩
  ext i
  change M.count i = d i
  fin_cases i <;> simp [M, Multiset.coe_count, List.count_append, List.count_replicate]

/-- The monomial basis of `MvPolynomial.homogeneousSubmodule (Fin 4) k m` yields
`Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 4) k m) = Nat.choose (m + 3) 3`. -/
private lemma finrank_homogeneous_fin4 (k : Type*) [Field k] (m : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 4) k m) = Nat.choose (m + 3) 3 := by
  let b : Sym (Fin 4) m → MvPolynomial.homogeneousSubmodule (Fin 4) k m :=
    fun s => ⟨MvPolynomial.monomial (symToFinsupp s) (1 : k), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (1 : k) (symToFinsupp_degree s)⟩
  have hli : LinearIndependent k b := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hcoeff : MvPolynomial.coeff (symToFinsupp i)
        (∑ j ∈ t, c j • (b j : MvPolynomial (Fin 4) k)) = 0 := by
      have hv : (∑ j ∈ t, c j • (b j : MvPolynomial (Fin 4) k)) = 0 := by
        simpa using congrArg Subtype.val hc
      simp [hv]
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [b, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      have hne : symToFinsupp j ≠ symToFinsupp i := fun h => hji (symToFinsupp_injective m h)
      simp [hne]
    · intro hni; exact absurd hi hni
  have hspan : ⊤ ≤ Submodule.span k (Set.range b) := by
    intro ⟨g, hg⟩ _
    have hgh : g.IsHomogeneous m := by
      rwa [MvPolynomial.mem_homogeneousSubmodule] at hg
    have hdeg_of : ∀ d ∈ g.support, d.degree = m := fun d hd => by
      rw [Finsupp.degree_eq_weight_one]
      exact hgh (MvPolynomial.mem_support_iff.mp hd)
    have hdecomp : g = ∑ d ∈ g.support, g.coeff d • MvPolynomial.monomial d (1 : k) := by
      conv_lhs => rw [g.as_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmem : ∀ d ∈ g.support,
        MvPolynomial.monomial d (1 : k) ∈
          (Submodule.span k (Set.range b)).map (MvPolynomial.homogeneousSubmodule (Fin 4) k m).subtype := by
      intro d hd
      obtain ⟨s, hs⟩ := finsupp_to_sym d (hdeg_of d hd)
      refine ⟨b s, Submodule.subset_span ⟨s, rfl⟩, ?_⟩
      simp [b, hs]
    have hsub : (⟨g, hg⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) k m) ∈
        Submodule.span k (Set.range b) := by
      have hg_in : g ∈ (Submodule.span k (Set.range b)).map
          (MvPolynomial.homogeneousSubmodule (Fin 4) k m).subtype := by
        rw [hdecomp]
        exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hmem d hd)
      obtain ⟨y, hy, hyeq⟩ := hg_in
      have : y = ⟨g, hg⟩ := Subtype.ext hyeq
      rwa [← this]
    exact hsub
  let B : Module.Basis (Sym (Fin 4) m) k (MvPolynomial.homogeneousSubmodule (Fin 4) k m) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have h1 : 4 + m - 1 = m + 3 := by omega
  rw [h1, ← Nat.choose_symm (by omega : m ≤ m + 3)]
  congr 1
  omega

private lemma six_mul_choose_three (n : ℕ) :
    6 * (Nat.choose (n + 3) 3 : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hrec : Nat.choose (k + 4) 3 = Nat.choose (k + 3) 2 + Nat.choose (k + 3) 3 :=
      Nat.choose_succ_succ (k + 3) 2
    have h2 : 2 * (Nat.choose (k + 3) 2 : ℤ) = ((k : ℤ) + 3) * ((k : ℤ) + 2) := by
      have : Nat.choose (k + 3) 2 * 2 = (k + 3) * (k + 2) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 3)).two_dvd
      have hz : ((Nat.choose (k + 3) 2 * 2 : ℕ) : ℤ) = (((k + 3) * (k + 2) : ℕ) : ℤ) :=
        congrArg Nat.cast this
      push_cast at hz
      linarith
    push_cast [hrec] at ih ⊢
    linarith

private lemma six_mul_chiP3 (m : ℤ) :
    6 * chiP3 m = (m + 1) * (m + 2) * (m + 3) := by
  simp only [chiP3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hiP3]
  simp only [if_true,
    show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide, if_false,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide,
    show (3 : ℕ) ≠ 0 by decide]
  simp only [pow_zero, pow_succ, one_mul, zero_add]
  have hneg : (-1 : ℤ) * (-1) * (-1) = -1 := by ring
  rw [hneg, neg_one_mul]
  by_cases h0 : 0 ≤ m
  · have hm4 : ¬ m ≤ -4 := by omega
    simp only [h0P3, h3P3, h0, hm4, if_true, if_false, Nat.cast_zero]
    have heq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg h0
    have h := six_mul_choose_three m.toNat
    rw [heq] at h
    exact h
  · by_cases hm4 : m ≤ -4
    · simp only [h0P3, h3P3, h0, hm4, if_true, if_false, Nat.cast_zero]
      have hnn : 0 ≤ -m - 4 := by omega
      have hto : (-m - 1).toNat = (-m - 4).toNat + 3 := by omega
      rw [hto]
      have h := six_mul_choose_three (-m - 4).toNat
      have hcast : ((-m - 4).toNat : ℤ) = -m - 4 := Int.toNat_of_nonneg hnn
      rw [hcast] at h
      linarith
    · simp only [h0P3, h3P3, h0, hm4, if_false, Nat.cast_zero, mul_zero]
      have hgap : m = -1 ∨ m = -2 ∨ m = -3 := by omega
      rcases hgap with rfl | rfl | rfl <;> norm_num

private lemma chiP1_eq (m : ℤ) : chiP1 m = m + 1 := by
  unfold chiP1
  by_cases h0 : 0 ≤ m
  · have h2 : ¬ m ≤ -2 := by omega
    simp [h0, h2]
  · by_cases h2 : m ≤ -2
    · simp [h0, h2]
      ring
    · have : m = -1 := by omega
      subst this
      norm_num

private lemma detPoly_isHomogeneous (k : Type*) [CommRing k] :
    (detPoly k).IsHomogeneous 2 := by
  unfold detPoly
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k 0
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k 1
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k 2
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k 3
  exact (h0.mul h3).sub (h1.mul h2)

private lemma detPoly_ne_zero (k : Type*) [Field k] : detPoly k ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 0 ∨ i = 3 then (1 : k) else 0)) h
  simp [detPoly] at hev

end OMA.S_mo_426168.Proof

theorem OMA.solution : type_of% @OMA.S_mo_426168.main := by
  intro k _ p _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simpa [OMA.S_mo_426168.h0P3] using OMA.S_mo_426168.Proof.finrank_homogeneous_fin4 k m
  · intro m
    unfold OMA.S_mo_426168.h3P3 OMA.S_mo_426168.h0P3
    by_cases hm : m ≤ -4
    · have hnn : 0 ≤ -m - 4 := by omega
      simp only [hm, hnn, if_true]
      congr 1
      omega
    · have hnn : ¬ 0 ≤ -m - 4 := by omega
      simp only [hm, hnn, if_false]
  · intro m h1 h2 i
    unfold OMA.S_mo_426168.hiP3 OMA.S_mo_426168.h0P3 OMA.S_mo_426168.h3P3
    have h0 : ¬ 0 ≤ m := by omega
    have h4 : ¬ m ≤ -4 := by omega
    simp [h0, h4]
  · intro m
    simp [OMA.S_mo_426168.hiP3]
  · exact OMA.S_mo_426168.Proof.six_mul_chiP3
  · intro m
    have h1 := OMA.S_mo_426168.Proof.six_mul_chiP3 m
    have h2 := OMA.S_mo_426168.Proof.six_mul_chiP3 (m - 2)
    have h3 := OMA.S_mo_426168.Proof.chiP1_eq m
    rw [h3]
    linarith
  · exact OMA.S_mo_426168.Proof.detPoly_isHomogeneous k
  · exact OMA.S_mo_426168.Proof.detPoly_ne_zero k
  · intro m f g _ _ hmul
    exact mul_left_cancel₀ (OMA.S_mo_426168.Proof.detPoly_ne_zero k) hmul
