import OMAStatements.S_mo_323324

open MvPolynomial OMA.S_mo_323324

universe u v w

section koszul
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {ι : Type w} [LinearOrder ι] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma sg_sq (i : ι) (S : Finset ι) : sg i S * sg i S = 1 := by
  unfold sg
  rw [← mul_pow]
  simp

omit [Fintype ι] in
lemma sg_insert (i j : ι) (S : Finset ι) (hj : j ∉ S) :
    sg i (insert j S) = if j < i then - sg i S else sg i S := by
  unfold sg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring
  · rfl

omit [Fintype ι] in
lemma sg_insert_self (i : ι) (S : Finset ι) : sg i (insert i S) = sg i S := by
  unfold sg
  rw [Finset.filter_insert, if_neg (lt_irrefl i)]

omit [Fintype ι] in
lemma sg_erase_self (i : ι) (S : Finset ι) : sg i (S.erase i) = sg i S := by
  by_cases h : i ∈ S
  · conv_rhs => rw [← Finset.insert_erase h]
    rw [sg_insert_self]
  · rw [Finset.erase_eq_of_notMem h]

omit [Fintype ι] in
lemma sg_swap {i j : ι} (hij : i ≠ j) {S : Finset ι} (hi : i ∉ S) (hj : j ∉ S) :
    sg i S * sg j (insert i S) = - (sg j S * sg i (insert j S)) := by
  rw [sg_insert j i S hi, sg_insert i j S hj]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg h.not_gt]; ring
  · rw [if_neg h.not_gt, if_pos h]; ring

lemma lower_apply (T : ι → V →ₗ[k] V) (c : Finset ι → V) (S : Finset ι) :
    lower T c S = ∑ i ∈ Sᶜ, sg i S • T i (c (insert i S)) := rfl

lemma raise_apply (T : ι → V →ₗ[k] V) (c : Finset ι → V) (S : Finset ι) :
    raise T c S = ∑ i ∈ S, sg i S • T i (c (S.erase i)) := rfl

/-- The Cartan type formula for the anticommutator of the two differentials. -/
lemma cartan (P Q : ι → V →ₗ[k] V) (h : ∀ i j, i ≠ j → ∀ v, P i (Q j v) = Q j (P i v))
    (c : Finset ι → V) (S : Finset ι) :
    lower P (raise Q c) S + raise Q (lower P c) S =
      ∑ i ∈ Sᶜ, P i (Q i (c S)) + ∑ i ∈ S, Q i (P i (c S)) := by
  have h1 : lower P (raise Q c) S = ∑ i ∈ Sᶜ, P i (Q i (c S)) +
      ∑ i ∈ Sᶜ, ∑ j ∈ S, (sg i S * sg j (insert i S)) • P i (Q j (c ((insert i S).erase j))) := by
    rw [lower_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ∉ S := Finset.mem_compl.1 hi
    rw [raise_apply, Finset.sum_insert hi', map_add, smul_add, Finset.erase_insert hi', sg_insert_self,
      map_zsmul, smul_smul, sg_sq, one_smul, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_smul]
  have h2 : raise Q (lower P c) S = ∑ i ∈ S, Q i (P i (c S)) +
      ∑ j ∈ S, ∑ i ∈ Sᶜ, (sg j S * sg i (S.erase j)) • Q j (P i (c (insert i (S.erase j)))) := by
    rw [raise_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [lower_apply, Finset.compl_erase, Finset.sum_insert (by simpa using hj), map_add, smul_add,
      Finset.insert_erase hj, sg_erase_self, map_zsmul, smul_smul, sg_sq, one_smul, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_smul]
  rw [h1, h2, Finset.sum_comm (s := S)]
  have h3 : ∑ i ∈ Sᶜ, ∑ j ∈ S, (sg i S * sg j (insert i S)) • P i (Q j (c ((insert i S).erase j))) +
      ∑ i ∈ Sᶜ, ∑ j ∈ S, (sg j S * sg i (S.erase j)) • Q j (P i (c (insert i (S.erase j)))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi' : i ∉ S := Finset.mem_compl.1 hi
    have hij : i ≠ j := fun e => hi' (e ▸ hj)
    rw [Finset.erase_insert_of_ne hij, h i j hij, ← add_smul]
    have e1 := sg_insert i j (S.erase j) (by simp)
    rw [Finset.insert_erase hj] at e1
    have e2 := sg_insert j i S hi'
    have : sg i S * sg j (insert i S) + sg j S * sg i (S.erase j) = 0 := by
      rw [e1, e2]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [if_pos h, if_neg h.not_gt]; ring
      · rw [if_neg h.not_gt, if_pos h]; ring
    rw [this, zero_smul]
  rw [add_add_add_comm, h3, add_zero]

omit [Fintype ι] [LinearOrder ι] in
lemma anti_sum [CharZero k] (s : Finset ι) (t : ι → ι → V)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i j = - t j i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, t i j = 0 := by
  have e : ∑ i ∈ s, ∑ j ∈ s.erase i, t i j = ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then t i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [and_comm, eq_comm]
  have e2 : ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then t i j else 0) =
      - ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then t i j else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [if_pos hij, if_pos (Ne.symm hij), h j hj i hi (Ne.symm hij)]
  rw [e]
  have h2 : (2 : k) • ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then t i j else 0) = 0 := by
    rw [two_smul]
    nth_rw 1 [e2]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma lower_lower [CharZero k] (T : ι → V →ₗ[k] V) (h : ∀ i j v, T i (T j v) = T j (T i v))
    (c : Finset ι → V) : lower T (lower T c) = 0 := by
  funext S
  have : lower T (lower T c) S = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i,
      (sg i S * sg j (insert i S)) • T i (T j (c (insert j (insert i S)))) := by
    rw [lower_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lower_apply, Finset.compl_insert, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_smul]
  rw [this]
  refine anti_sum (k := k) _ _ fun i hi j hj hij => ?_
  rw [sg_swap hij (Finset.mem_compl.1 hi) (Finset.mem_compl.1 hj), h i j, Finset.insert_comm, neg_smul]

lemma raise_raise [CharZero k] (T : ι → V →ₗ[k] V) (h : ∀ i j v, T i (T j v) = T j (T i v))
    (c : Finset ι → V) : raise T (raise T c) = 0 := by
  funext S
  have : raise T (raise T c) S = ∑ i ∈ S, ∑ j ∈ S.erase i,
      (sg i S * sg j (S.erase i)) • T i (T j (c ((S.erase i).erase j))) := by
    rw [raise_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [raise_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_smul]
  rw [this]
  refine anti_sum (k := k) _ _ fun i hi j hj hij => ?_
  have e1 := sg_insert j i (S.erase i) (by simp)
  have e2 := sg_insert i j (S.erase j) (by simp)
  rw [Finset.insert_erase hi] at e1
  rw [Finset.insert_erase hj] at e2
  have : sg i S * sg j (S.erase i) = - (sg j S * sg i (S.erase j)) := by
    rw [e1, e2]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, if_neg h.not_gt]; ring
    · rw [if_neg h.not_gt, if_pos h]; ring
  rw [this, h i j, Finset.erase_right_comm, neg_smul]

lemma lower_deg (T : ι → V →ₗ[k] V) {p : ℕ} {c : Finset ι → V} (hc : c ∈ deg k V ι (· = p + 1)) :
    lower T c ∈ deg k V ι (· = p) := by
  intro S hS
  rw [lower_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]; omega), map_zero, smul_zero]

lemma raise_deg (T : ι → V →ₗ[k] V) {p : ℕ} {c : Finset ι → V} (hc : c ∈ deg k V ι (· = p)) :
    raise T c ∈ deg k V ι (· = p + 1) := by
  intro S hS
  rw [raise_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega), map_zero, smul_zero]

lemma raise_deg' (T : ι → V →ₗ[k] V) {p : ℕ} {c : Finset ι → V} (hc : c ∈ deg k V ι (· + 1 = p)) :
    raise T c ∈ deg k V ι (· = p) := by
  intro S hS
  rw [raise_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega), map_zero, smul_zero]

lemma bdLower_le [CharZero k] (T : ι → V →ₗ[k] V) (h : ∀ i j v, T i (T j v) = T j (T i v)) (p : ℕ) :
    bdLower (lower T) p ≤ cyc (lower T) p := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨lower_deg T hc, lower_lower T h c⟩

lemma bdRaise_le [CharZero k] (T : ι → V →ₗ[k] V) (h : ∀ i j v, T i (T j v) = T j (T i v)) (p : ℕ) :
    bdRaise (raise T) p ≤ cyc (raise T) p := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨raise_deg' T hc, raise_raise T h c⟩
end koszul

/-- Homotopy equivalences induce isomorphisms of subquotients. -/
lemma isoH {k K L : Type*} [Field k] [AddCommGroup K] [Module k K] [AddCommGroup L] [Module k L]
    (Z₁ B₁ : Submodule k K) (Z₂ B₂ : Submodule k L) (P : K →ₗ[k] L) (J : L →ₗ[k] K)
    (hP : ∀ z ∈ Z₁, P z ∈ Z₂) (hP' : ∀ z ∈ B₁, P z ∈ B₂) (hJ : ∀ z ∈ Z₂, J z ∈ Z₁) (hJ' : ∀ z ∈ B₂, J z ∈ B₁)
    (h1 : ∀ z ∈ Z₁, z - J (P z) ∈ B₁) (h2 : ∀ z ∈ Z₂, z - P (J z) ∈ B₂) :
    Nonempty ((↥Z₁ ⧸ B₁.submoduleOf Z₁) ≃ₗ[k] (↥Z₂ ⧸ B₂.submoduleOf Z₂)) := by
  let P' : ↥Z₁ →ₗ[k] ↥Z₂ := P.restrict hP
  let J' : ↥Z₂ →ₗ[k] ↥Z₁ := J.restrict hJ
  refine ⟨LinearEquiv.ofLinearMap (Submodule.mapQ _ _ P' fun z hz => hP' _ hz)
    (Submodule.mapQ _ _ J' fun z hz => hJ' _ hz) ?_ ?_⟩
  · apply Submodule.linearMap_qext
    ext1 z
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact h2 z.1 z.2
  · apply Submodule.linearMap_qext
    ext1 z
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact h1 z.1 z.2

section transport
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] {V' : Type v} [AddCommGroup V']
  [Module k V'] {ι : Type w} [LinearOrder ι] [Fintype ι] [DecidableEq ι]

/-- Apply a linear map to all coefficients. -/
def coefs (ι : Type w) (e : V →ₗ[k] V') : (Finset ι → V) →ₗ[k] (Finset ι → V') where
  toFun c S := e (c S)
  map_add' a b := by funext S; simp
  map_smul' r a := by funext S; simp

lemma coefs_lower (e : V →ₗ[k] V') (T : ι → V →ₗ[k] V) (T' : ι → V' →ₗ[k] V') (h : ∀ i v, e (T i v) = T' i (e v))
    (c : Finset ι → V) : coefs ι e (lower T c) = lower T' (coefs ι e c) := by
  funext S
  show e (lower T c S) = lower T' (coefs ι e c) S
  rw [lower_apply, lower_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, h]
  rfl

omit [LinearOrder ι] [Fintype ι] in
lemma coefs_deg (e : V →ₗ[k] V') {h : ℕ → Prop} {c : Finset ι → V} (hc : c ∈ deg k V ι h) :
    coefs ι e c ∈ deg k V' ι h := fun S hS => by
  show e (c S) = 0
  rw [hc S hS, map_zero]

lemma transport (e : V ≃ₗ[k] V') (T : ι → V →ₗ[k] V) (T' : ι → V' →ₗ[k] V') (h : ∀ i v, e (T i v) = T' i (e v))
    (p : ℕ) : Nonempty (HLower T p ≃ₗ[k] HLower T' p) := by
  have h' : ∀ i v, e.symm (T' i v) = T i (e.symm v) := fun i v => by
    rw [LinearEquiv.symm_apply_eq, h, e.apply_symm_apply]
  have a1 := coefs_lower (e : V →ₗ[k] V') T T' h
  have a2 := coefs_lower (e.symm : V' →ₗ[k] V) T' T h'
  refine isoH _ _ _ _ (coefs ι (e : V →ₗ[k] V')) (coefs ι (e.symm : V' →ₗ[k] V)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro z ⟨hz, hz'⟩
    refine ⟨coefs_deg _ hz, ?_⟩
    have hz2 : lower T z = 0 := hz'
    show lower T' _ = 0
    rw [← a1, hz2, map_zero]
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, coefs_deg _ hc, (a1 c).symm⟩
  · rintro z ⟨hz, hz'⟩
    refine ⟨coefs_deg _ hz, ?_⟩
    have hz2 : lower T' z = 0 := hz'
    show lower T _ = 0
    rw [← a2, hz2, map_zero]
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, coefs_deg _ hc, (a2 c).symm⟩
  · intro z _
    have : z - coefs ι (e.symm : V' →ₗ[k] V) (coefs ι (e : V →ₗ[k] V') z) = 0 := by
      funext S
      show z S - e.symm (e (z S)) = 0
      simp
    rw [this]
    exact zero_mem _
  · intro z _
    have : z - coefs ι (e : V →ₗ[k] V') (coefs ι (e.symm : V' →ₗ[k] V) z) = 0 := by
      funext S
      show z S - e (e.symm (z S)) = 0
      simp
    rw [this]
    exact zero_mem _
end transport

section chart
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {n : ℕ}

lemma coeff_baseD (δ : Derivation k A A) (f : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) :
    coeff α (baseD δ f) = δ (coeff α f) := by
  classical
  show coeff α (∑ β ∈ f.support, monomial β (δ (coeff β f))) = _
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : coeff α f = 0 <;> simp [h]

lemma coeff_fibD (i : Fin n) (f : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) :
    coeff α (fibD (k := k) i f) = coeff (α + Finsupp.single i 1) f * (α i + 1) := coeff_pderiv f α

lemma baseD_C (δ : Derivation k A A) (a : A) : baseD δ (C a : MvPolynomial (Fin n) A) = C (δ a) := by
  classical
  ext α
  rw [coeff_baseD, coeff_C, coeff_C]
  split_ifs <;> simp

lemma baseD_mul_X (δ : Derivation k A A) (f : MvPolynomial (Fin n) A) (i : Fin n) :
    baseD δ (f * X i) = baseD δ f * X i := by
  classical
  ext α
  rw [coeff_baseD, coeff_mul_X', coeff_mul_X', coeff_baseD]
  split_ifs <;> simp

lemma baseD_X (δ : Derivation k A A) (i : Fin n) : baseD δ (X i : MvPolynomial (Fin n) A) = 0 := by
  have := baseD_mul_X δ (C (1 : A)) i
  rwa [baseD_C, δ.map_one_eq_zero, C_0, zero_mul, C_1, one_mul] at this

variable (δ : Fin n → Derivation k A A) (x : Fin n → A)

lemma poisson_inl (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) (i : Fin n) (f : MvPolynomial (Fin n) A) :
    poissonOp δ x (toLex (Sum.inl i)) f = fibD (k := k) i f := by
  have : ∀ j, fibD (k := k) j (C (x i) : MvPolynomial (Fin n) A) = 0 := fun j => pderiv_C
  show (∑ j, _ : MvPolynomial (Fin n) A →ₗ[k] _) f = _
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · show fibD i f * baseD (δ i) (C (x i)) - baseD (δ i) f * fibD i (C (x i)) = _
    rw [this, baseD_C, hx, if_pos rfl, C_1]
    simp
  · intro j _ hj
    show fibD j f * baseD (δ j) (C (x i)) - baseD (δ j) f * fibD j (C (x i)) = _
    rw [this, baseD_C, hx, if_neg hj, C_0]
    simp
  · simp

lemma poisson_inr (i : Fin n) (f : MvPolynomial (Fin n) A) :
    poissonOp δ x (toLex (Sum.inr i)) f = - baseD (δ i) f := by
  classical
  have : ∀ j, fibD (k := k) j (X i : MvPolynomial (Fin n) A) = if j = i then 1 else 0 := fun j => by
    refine (pderiv_X j i).trans ?_
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
  show (∑ j, _ : MvPolynomial (Fin n) A →ₗ[k] _) f = _
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · show fibD i f * baseD (δ i) (X i) - baseD (δ i) f * fibD i (X i) = _
    rw [this, baseD_X]
    simp
  · intro j _ hj
    show fibD j f * baseD (δ j) (X i) - baseD (δ j) f * fibD j (X i) = _
    rw [this, baseD_X, if_neg hj]
    simp
  · simp

lemma poisson_comm (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (y z : Idx n) (f : MvPolynomial (Fin n) A) :
    poissonOp δ x y (poissonOp δ x z f) = poissonOp δ x z (poissonOp δ x y f) := by
  have hm : ∀ (i : Fin n) (a : A) (m : ℕ), δ i (a * ((m : A) + 1)) = δ i a * (m + 1) := fun i a m => by
    rw [Derivation.leibniz]
    simp [mul_comm]
  obtain ⟨y | y, rfl⟩ := toLex.surjective y <;> obtain ⟨z | z, rfl⟩ := toLex.surjective z
  · simp only [poisson_inl δ x hx]
    ext α
    rw [coeff_fibD, coeff_fibD, coeff_fibD, coeff_fibD, add_right_comm]
    by_cases h : y = z
    · subst h; rfl
    · simp [Finsupp.single_apply, h, Ne.symm h]
      ring
  · simp only [poisson_inl δ x hx, poisson_inr δ x, map_neg]
    congr 1
    ext α
    rw [coeff_fibD, coeff_baseD, coeff_baseD, coeff_fibD, hm]
  · simp only [poisson_inl δ x hx, poisson_inr δ x, map_neg]
    congr 1
    ext α
    rw [coeff_fibD, coeff_baseD, coeff_baseD, coeff_fibD, hm]
  · simp only [poisson_inr δ x, map_neg, neg_neg]
    ext α
    rw [coeff_baseD, coeff_baseD, coeff_baseD, coeff_baseD, hδ]

/-- Powers of commuting derivations. -/
lemma pw_exists (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) : ∃ pw : (Fin n →₀ ℕ) → Module.End k A,
    pw 0 = 1 ∧ ∀ α i, pw (α + Finsupp.single i 1) = pw α * (δ i : A →ₗ[k] A) := by
  let s : Set (Module.End k A) := Set.range fun i => (δ i : A →ₗ[k] A)
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact LinearMap.ext fun a => hδ i j a
  let _ : CommRing (Algebra.adjoin k s) := Algebra.adjoinCommRingOfComm k hs
  let g : Fin n → Algebra.adjoin k s := fun i => ⟨(δ i : A →ₗ[k] A), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨fun α => ((∏ i, g i ^ α i : Algebra.adjoin k s) : Module.End k A), by simp, fun α i => ?_⟩
  have : (∏ j, g j ^ (α + Finsupp.single i 1 : Fin n →₀ ℕ) j) = (∏ j, g j ^ α j) * g i := by
    classical
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i] <;> simp +contextual [Finsupp.single_apply, eq_comm]
  show ((∏ j, g j ^ (α + Finsupp.single i 1 : Fin n →₀ ℕ) j : Algebra.adjoin k s) : Module.End k A) = _
  rw [this]
  rfl

/-- Normal ordering as a map to all operators. -/
lemma normal_exists (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) :
    ∃ ψ : MvPolynomial (Fin n) A →ₗ[k] Module.End k A,
      (∀ a, ψ (C a) = Algebra.lmul k A a) ∧ ∀ f i, ψ (f * X i) = ψ f * (δ i : A →ₗ[k] A) := by
  obtain ⟨pw, h0, h1⟩ := pw_exists δ hδ
  let ψ₀ : MvPolynomial (Fin n) A →ₗ[A] Module.End k A := (basisMonomials (Fin n) A).constr ℕ pw
  have hm : ∀ α a, ψ₀ (monomial α a) = a • pw α := fun α a => by
    have : (monomial α a : MvPolynomial (Fin n) A) = a • basisMonomials (Fin n) A α := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]
    congr 1
    exact Module.Basis.constr_basis _ _ _ _
  refine ⟨ψ₀.restrictScalars k, fun a => ?_, fun f i => ?_⟩
  · show ψ₀ (monomial 0 a) = _
    rw [hm, h0]
    ext b
    show a • b = a * b
    rfl
  · show ψ₀ (f * X i) = ψ₀ f * _
    induction f using MvPolynomial.induction_on' with
    | monomial α a =>
      have : (monomial α a * X i : MvPolynomial (Fin n) A) = monomial (α + Finsupp.single i 1) a := by
        rw [monomial_add_single, pow_one]
      rw [this, hm, hm, h1]
      rfl
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

variable {δ x}

lemma smul_cancel [CharZero k] {a : A} {m : ℕ} (h : a * ((m : A) + 1) = 0) : a = 0 := by
  have h1 : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h2 : ((m : k) + 1) • a = 0 := by
    rw [Algebra.smul_def, mul_comm]
    simpa using h
  exact (smul_eq_zero.1 h2).resolve_left h1

/-- Normal ordering is an isomorphism that turns the bracket into the commutator. -/
lemma normal_iso [CharZero k] (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a))
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    ∃ σ : MvPolynomial (Fin n) A ≃ₗ[k] DiffOp δ,
        (∀ a, σ (C a) = opFun δ a) ∧ (∀ f i, σ (f * X i) = σ f * opDer δ i) ∧
        ∀ y f, σ (poissonOp δ x y f) = weylOp δ x y (σ f) := by
  obtain ⟨ψ, hC, hX⟩ := normal_exists δ hδ
  have mem : ∀ f, ψ f ∈ DiffOp δ := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [hC]; exact (opFun δ a).2
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [hX]; exact mul_mem hp (opDer δ i).2
  have c1 : ∀ i f, ψ f * Algebra.lmul k A (x i) - Algebra.lmul k A (x i) * ψ f = ψ (fibD (k := k) i f) := by
    intro i f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have : fibD (k := k) i (C a : MvPolynomial (Fin n) A) = 0 := pderiv_C
      rw [this, map_zero, hC, ← map_mul, ← map_mul, mul_comm, sub_self]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, ← hp, ← hq]
      noncomm_ring
    | mul_X p j hp =>
      have e : fibD (k := k) i (p * X j) = fibD (k := k) i p * X j + p * C (if j = i then 1 else 0) := by
        classical
        show pderiv i (p * X j) = pderiv i p * X j + _
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (X j)]
        congr 2
        by_cases h : j = i
        · subst h; simp
        · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
      have e2 : (δ j : A →ₗ[k] A) * Algebra.lmul k A (x i) =
          Algebra.lmul k A (x i) * (δ j : A →ₗ[k] A) + Algebra.lmul k A (if j = i then 1 else 0) := by
        ext b
        show δ j (x i * b) = x i * δ j b + (if j = i then 1 else 0) * b
        rw [Derivation.leibniz, hx]
        simp only [smul_eq_mul]
        ring
      have e3 : ψ (p * C (if j = i then 1 else 0)) = ψ p * Algebra.lmul k A (if j = i then 1 else 0) := by
        split_ifs
        · rw [C_1, mul_one, map_one, mul_one]
        · rw [C_0, mul_zero, map_zero, map_zero, mul_zero]
      rw [e, map_add, hX, hX, e3, ← hp, mul_assoc, e2]
      simp only [sub_mul, mul_add, mul_assoc]
      abel
  have c2 : ∀ i f, ψ f * (δ i : A →ₗ[k] A) - (δ i : A →ₗ[k] A) * ψ f = ψ (- baseD (δ i) f) := by
    intro i f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [baseD_C, map_neg, hC, hC]
      ext b
      show a * δ i b - δ i (a * b) = - (δ i a * b)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    | add p q hp hq =>
      rw [map_add, map_add, neg_add, map_add, ← hp, ← hq]
      noncomm_ring
    | mul_X p j hp =>
      have e : (δ j : A →ₗ[k] A) * (δ i : A →ₗ[k] A) = (δ i : A →ₗ[k] A) * (δ j : A →ₗ[k] A) :=
        LinearMap.ext fun a => hδ j i a
      rw [baseD_mul_X, ← neg_mul, hX, hX, ← hp, mul_assoc, e]
      simp only [sub_mul, mul_assoc]
  have one : ∀ f, ψ f 1 = coeff 0 f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [hC, coeff_zero_C]
      exact mul_one a
    | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, coeff_add]
    | mul_X p i hp =>
      rw [hX]
      show ψ p (δ i 1) = _
      rw [Derivation.map_one_eq_zero, map_zero, coeff_mul_X', if_neg (by simp)]
  have inj0 : ∀ (m : ℕ) (α : Fin n →₀ ℕ), α.degree = m → ∀ f, ψ f = 0 → coeff α f = 0 := by
    intro m
    induction m with
    | zero =>
      intro α hα f hf
      rw [Finsupp.degree_eq_zero_iff] at hα
      rw [hα, ← one, hf, LinearMap.zero_apply]
    | succ m ih =>
      intro α hα f hf
      have : α ≠ 0 := by rintro rfl; simp at hα
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
      have hi' : Finsupp.single i 1 ≤ α := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 hi
      obtain ⟨β, rfl⟩ := exists_add_of_le hi'
      rw [add_comm] at hα ⊢
      have h1 : β.degree = m := by
        rw [map_add, Finsupp.degree_single] at hα
        omega
      have h2 := ih β h1 (fibD (k := k) i f) (by rw [← c1, hf]; simp)
      rw [coeff_fibD] at h2
      exact smul_cancel (k := k) h2
  let σ₀ : MvPolynomial (Fin n) A →ₗ[k] DiffOp δ := ψ.codRestrict (Subalgebra.toSubmodule (DiffOp δ)) mem
  have hσ₀ : ∀ f, (σ₀ f : Module.End k A) = ψ f := fun f => rfl
  have inj : Function.Injective σ₀ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext α
    exact inj0 _ α rfl f (by rw [← hσ₀, hf]; rfl)
  have surj : Function.Surjective σ₀ := by
    have key : ∀ T ∈ DiffOp δ, ∀ f, ∃ g, ψ g = T * ψ f := by
      intro T hT
      induction hT using Algebra.adjoin_induction with
      | mem T hT =>
        intro f
        rcases hT with ⟨a, rfl⟩ | ⟨i, rfl⟩
        · refine ⟨C a * f, ?_⟩
          induction f using MvPolynomial.induction_on with
          | C b => rw [← C_mul, hC, hC, map_mul]
          | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
          | mul_X p i hp => rw [← mul_assoc, hX, hX, hp, mul_assoc]
        · refine ⟨f * X i + baseD (δ i) f, ?_⟩
          have := c2 i f
          rw [map_neg] at this
          rw [map_add, hX, ← neg_neg (ψ (baseD (δ i) f)), ← this]
          noncomm_ring
      | algebraMap r =>
        intro f
        refine ⟨r • f, ?_⟩
        rw [map_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      | add S T _ _ hS hT =>
        intro f
        obtain ⟨g, hg⟩ := hS f
        obtain ⟨h, hh⟩ := hT f
        exact ⟨g + h, by rw [map_add, hg, hh, add_mul]⟩
      | mul S T _ _ hS hT =>
        intro f
        obtain ⟨h, hh⟩ := hT f
        obtain ⟨g, hg⟩ := hS h
        exact ⟨g, by rw [hg, hh, mul_assoc]⟩
    rintro ⟨T, hT⟩
    obtain ⟨g, hg⟩ := key T hT (C 1)
    refine ⟨g, Subtype.ext ?_⟩
    rw [hσ₀, hg, hC, map_one, mul_one]
  refine ⟨LinearEquiv.ofBijective σ₀ ⟨inj, surj⟩, fun a => Subtype.ext (hC a), fun f i => Subtype.ext (hX f i),
    fun y f => ?_⟩
  obtain ⟨y | y, rfl⟩ := toLex.surjective y
  · rw [poisson_inl δ x hx]
    exact Subtype.ext (c1 y f).symm
  · rw [poisson_inr δ x]
    exact Subtype.ext (c2 y f).symm

/-- Multiply the coefficient of ξ^α by r α. -/
noncomputable def scal (r : (Fin n →₀ ℕ) → k) : MvPolynomial (Fin n) A →ₗ[k] MvPolynomial (Fin n) A :=
  ((basisMonomials (Fin n) A).constr ℕ fun α => monomial α (algebraMap k A (r α))).restrictScalars k

lemma coeff_scal (r : (Fin n →₀ ℕ) → k) (f : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) :
    coeff α (scal r f) = r α • coeff α f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial β a =>
    have h : (monomial β a : MvPolynomial (Fin n) A) = a • basisMonomials (Fin n) A β := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    have : scal r (monomial β a : MvPolynomial (Fin n) A) = a • monomial β (algebraMap k A (r β)) := by
      show ((basisMonomials (Fin n) A).constr ℕ fun α => monomial α (algebraMap k A (r α))) _ = _
      rw [h, map_smul]
      congr 1
      exact Module.Basis.constr_basis _ _ _ _
    rw [this, coeff_smul, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, smul_eq_mul, mul_comm, ← Algebra.smul_def]
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, smul_add]
end chart

/-- A lowering contraction with diagonal rescaling: everything except weight zero is contractible. -/
lemma homotopy {k K : Type*} [Field k] [AddCommGroup K] [Module k K] (d h G E : K →ₗ[k] K)
    (hE : ∀ c, d (h c) + h (d c) = E c) (hG : ∀ c, d (G c) = G (d c)) (c : K) :
    G (E c) = d (G (h c)) + G (h (d c)) := by
  rw [← hE, map_add, hG]

section disc
variable {k : Type u} [Field k] {n : ℕ}

/-- Multiply by a coordinate of the disc. -/
noncomputable def mulX (i : Fin n) : MvPowerSeries (Fin n) k →ₗ[k] MvPowerSeries (Fin n) k :=
  LinearMap.mulLeft k (MvPowerSeries.X i)

/-- Rescale the coefficients of a power series. -/
def pscal (r : (Fin n →₀ ℕ) → k) : MvPowerSeries (Fin n) k →ₗ[k] MvPowerSeries (Fin n) k where
  toFun f := fun α => r α * f α
  map_add' f g := by funext α; exact mul_add _ _ _
  map_smul' c f := by funext α; exact mul_left_comm _ _ _

lemma coeff_pscal (r : (Fin n →₀ ℕ) → k) (f : MvPowerSeries (Fin n) k) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (pscal r f) = r α * MvPowerSeries.coeff α f := rfl

lemma coeff_X_pderiv (i : Fin n) (f : MvPowerSeries (Fin n) k) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * MvPowerSeries.pderiv k i f) = α i * MvPowerSeries.coeff α f := by
  classical
  by_cases h : Finsupp.single i 1 ≤ α
  · obtain ⟨β, rfl⟩ := exists_add_of_le h
    have := MvPowerSeries.coeff_add_monomial_mul (Finsupp.single i 1) β (MvPowerSeries.pderiv k i f) (1 : k)
    rw [MvPowerSeries.X, this, one_mul, MvPowerSeries.coeff_pderiv, add_comm β]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    ring
  · have h0 : α i = 0 := by
      by_contra h0
      exact h (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, if_neg h, h0]
    simp

lemma coeff_pderiv_X (i : Fin n) (f : MvPowerSeries (Fin n) k) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.pderiv k i (MvPowerSeries.X i * f)) =
      (α i + 1) * MvPowerSeries.coeff α f := by
  rw [Derivation.leibniz, MvPowerSeries.pderiv_X_self, smul_eq_mul, smul_eq_mul, map_add, coeff_X_pderiv, mul_one]
  ring

lemma pderiv_pderiv (i j : Fin n) (f : MvPowerSeries (Fin n) k) :
    MvPowerSeries.pderiv k i (MvPowerSeries.pderiv k j f) = MvPowerSeries.pderiv k j (MvPowerSeries.pderiv k i f) := by
  ext α
  simp only [MvPowerSeries.coeff_pderiv]
  rw [add_right_comm]
  by_cases h : i = j
  · subst h; rfl
  · simp [Finsupp.single_apply, h, Ne.symm h]
    ring

/-- The weight of a coefficient of a differential form on the disc. -/
noncomputable def pw (R : Finset (Fin n)) (α : Fin n →₀ ℕ) : ℕ := α.degree + R.card

/-- The rescaled contraction on the disc. -/
noncomputable def pG : (Finset (Fin n) → MvPowerSeries (Fin n) k) →ₗ[k] (Finset (Fin n) → MvPowerSeries (Fin n) k) where
  toFun c R := pscal (fun α => ((pw R α : ℕ) : k)⁻¹) (c R)
  map_add' a b := by funext R; simp
  map_smul' r a := by funext R; simp

lemma pG_apply (c : Finset (Fin n) → MvPowerSeries (Fin n) k) (R : Finset (Fin n)) :
    pG c R = pscal (fun α => ((pw R α : ℕ) : k)⁻¹) (c R) := rfl

lemma pG_comm (c : Finset (Fin n) → MvPowerSeries (Fin n) k) :
    raise (deRhamOp (MvPowerSeries.pderiv k)) (pG c) = pG (raise (deRhamOp (MvPowerSeries.pderiv k)) c) := by
  funext R
  rw [pG_apply, raise_apply, raise_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_zsmul]
  congr 1
  show MvPowerSeries.pderiv k i (pscal _ (c (R.erase i))) = pscal _ (MvPowerSeries.pderiv k i (c (R.erase i)))
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_pscal, coeff_pscal, MvPowerSeries.coeff_pderiv, mul_assoc]
  congr 3
  unfold pw
  rw [map_add, Finsupp.degree_single, Finset.card_erase_of_mem hi]
  have := Finset.card_pos.2 ⟨i, hi⟩
  omega

lemma disc_cartan (c : Finset (Fin n) → MvPowerSeries (Fin n) k) (R : Finset (Fin n)) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α ((lower mulX (raise (deRhamOp (MvPowerSeries.pderiv k)) c) +
      raise (deRhamOp (MvPowerSeries.pderiv k)) (lower mulX c)) R) = (pw R α : k) * MvPowerSeries.coeff α (c R) := by
  rw [Pi.add_apply, cartan]
  · rw [map_add, map_sum, map_sum]
    have h1 : ∀ i ∈ Rᶜ, MvPowerSeries.coeff α (mulX i (deRhamOp (MvPowerSeries.pderiv k) i (c R))) =
        α i * MvPowerSeries.coeff α (c R) := fun i _ => coeff_X_pderiv i _ α
    have h2 : ∀ i ∈ R, MvPowerSeries.coeff α (deRhamOp (MvPowerSeries.pderiv k) i (mulX i (c R))) =
        (α i + 1) * MvPowerSeries.coeff α (c R) := fun i _ => coeff_pderiv_X i _ α
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
      Finset.sum_add_distrib, ← add_assoc, Finset.sum_compl_add_sum]
    congr 1
    simp [pw, Finsupp.degree_eq_sum]
  · intro i j hij f
    show MvPowerSeries.X i * MvPowerSeries.pderiv k j f = MvPowerSeries.pderiv k j (MvPowerSeries.X i * f)
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne hij]
    simp

/-- A closed form on the disc is exact up to its constant part. -/
lemma disc_exact [CharZero k] (c : Finset (Fin n) → MvPowerSeries (Fin n) k)
    (hc : raise (deRhamOp (MvPowerSeries.pderiv k)) c = 0) (R : Finset (Fin n)) (α : Fin n →₀ ℕ) (h : pw R α ≠ 0) :
    MvPowerSeries.coeff α (raise (deRhamOp (MvPowerSeries.pderiv k)) (pG (lower mulX c)) R) =
      MvPowerSeries.coeff α (c R) := by
  have := disc_cartan c R α
  rw [hc, map_zero, zero_add] at this
  rw [pG_comm, pG_apply, coeff_pscal, this, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h), one_mul]

lemma lower_deg' {V : Type*} [AddCommGroup V] [Module k V] (T : Fin n → V →ₗ[k] V) {p : ℕ}
    {c : Finset (Fin n) → V} (hc : c ∈ deg k V (Fin n) (· = p)) :
    lower T c ∈ deg k V (Fin n) (· + 1 = p) := by
  intro S hS
  rw [lower_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]; exact hS), map_zero, smul_zero]

lemma disc_pos [CharZero k] (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (HRaise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k)) q) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
  rintro ⟨c, hc, hc'⟩ -
  refine ⟨pG (lower mulX c), ?_, ?_⟩
  · intro R hR
    rw [pG_apply, lower_deg' mulX hc R hR, map_zero]
  · funext R
    ext α
    by_cases h : pw R α = 0
    · have hR : c R = 0 := hc R (by unfold pw at h; show ¬ R.card = q; omega)
      have h1 : raise (deRhamOp (MvPowerSeries.pderiv k)) (pG (lower mulX c)) R = 0 := by
        have : R = ∅ := by
          rw [← Finset.card_eq_zero]
          unfold pw at h
          omega
        rw [this, raise_apply, Finset.sum_empty]
      show MvPowerSeries.coeff α (raise _ _ R) = MvPowerSeries.coeff α (c R)
      rw [h1, hR]
    · exact disc_exact c hc' R α h

lemma disc_zero [CharZero k] : Nonempty (HRaise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k)) 0 ≃ₗ[k] k) := by
  classical
  let ev : ↥(cyc (raise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k))) 0) →ₗ[k] k :=
    { toFun := fun c => MvPowerSeries.coeff 0 (c.1 ∅)
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  have hB : ∀ z ∈ (bdRaise (raise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k))) 0).submoduleOf
      (cyc (raise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k))) 0),
      z = 0 := by
    rintro z ⟨c, hc, hz⟩
    have : c = 0 := by
      funext R
      exact hc R (by simp)
    rw [this, map_zero] at hz
    exact Subtype.ext hz.symm
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ _ ev fun z hz => ?_) ⟨?_, ?_⟩⟩
  · rw [hB z hz]
    exact zero_mem _
  · rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨⟨c, hc, hc'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    intro h
    have h' : MvPowerSeries.coeff 0 (c ∅) = 0 := h
    have : c = 0 := by
      funext R
      by_cases hR : R = ∅
      · subst hR
        ext α
        by_cases hα : α = 0
        · rw [hα, h']; simp
        · rw [← disc_exact c hc' ∅ α (by unfold pw; simpa [Finsupp.degree_eq_zero_iff] using hα), raise_apply, Finset.sum_empty]
          simp
      · exact hc R (by simpa using hR)
    subst this
    exact Submodule.Quotient.mk_zero _
  · intro r
    let w : Finset (Fin n) → MvPowerSeries (Fin n) k := fun R => if R = ∅ then MvPowerSeries.C r else 0
    have w0 : w ∅ = MvPowerSeries.C r := if_pos rfl
    have w1 : ∀ R, R ≠ ∅ → w R = 0 := fun R hR => if_neg hR
    have wc : w ∈ cyc (raise (deRhamOp (MvPowerSeries.pderiv (σ := Fin n) k))) 0 := by
      refine ⟨fun R hR => w1 R (by simpa using hR), ?_⟩
      show raise _ _ = 0
      funext R
      rw [raise_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : deRhamOp (MvPowerSeries.pderiv k) i (w (R.erase i)) = 0 := by
        by_cases h : R.erase i = ∅
        · rw [h, w0]
          exact MvPowerSeries.pderiv_C
        · rw [w1 _ h, map_zero]
      rw [this, smul_zero]
    refine ⟨Submodule.Quotient.mk ⟨w, wc⟩, ?_⟩
    have : ev ⟨w, wc⟩ = r := by
      show MvPowerSeries.coeff 0 (w ∅) = r
      rw [w0]
      simp
    exact this
end disc

section contraction
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {n : ℕ}

lemma sum_idx {M : Type*} [AddCommMonoid M] (H : Idx n → M) :
    ∑ y, H y = ∑ i, H (toLex (Sum.inl i)) + ∑ i, H (toLex (Sum.inr i)) := by
  rw [← Equiv.sum_comp toLex H, Fintype.sum_sum_type]

lemma prod_idx {M : Type*} [CommMonoid M] (H : Idx n → M) :
    ∏ y, H y = (∏ i, H (toLex (Sum.inl i))) * ∏ i, H (toLex (Sum.inr i)) := by
  rw [← Equiv.prod_comp toLex H, Fintype.prod_sum_type]

lemma sg_prod {ι : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    sg i S = ∏ j, if j ∈ S ∧ j < i then (-1 : ℤ) else 1 := by
  unfold sg
  rw [← Finset.prod_const, ← Finset.prod_filter]
  congr 1
  ext j
  simp

/-- The index sets containing all fibre coordinates. -/
def topS (R : Finset (Fin n)) : Finset (Idx n) :=
  Finset.univ.filter fun y => Sum.elim (fun _ => true) (fun i => decide (i ∉ R)) (ofLex y) = true

/-- The base part of an index set. -/
def base (S : Finset (Idx n)) : Finset (Fin n) := Finset.univ.filter fun i => toLex (Sum.inr i) ∉ S

lemma inl_topS (R : Finset (Fin n)) (i : Fin n) : toLex (Sum.inl i) ∈ topS R := by simp [topS]

lemma inr_topS (R : Finset (Fin n)) (i : Fin n) : toLex (Sum.inr i) ∈ topS R ↔ i ∉ R := by simp [topS]

lemma idx_ext {S S' : Finset (Idx n)} (h1 : ∀ i, toLex (Sum.inl i) ∈ S ↔ toLex (Sum.inl i) ∈ S')
    (h2 : ∀ i, toLex (Sum.inr i) ∈ S ↔ toLex (Sum.inr i) ∈ S') : S = S' := by
  ext y
  obtain ⟨y | y, rfl⟩ := toLex.surjective y
  · exact h1 y
  · exact h2 y

lemma base_topS (R : Finset (Fin n)) : base (topS R) = R := by
  ext i
  simp [base, inr_topS]

lemma topS_base {S : Finset (Idx n)} (h : ∀ i, toLex (Sum.inl i) ∈ S) : topS (base S) = S :=
  idx_ext (fun i => ⟨fun _ => h i, fun _ => inl_topS _ i⟩) fun i => by
    rw [inr_topS]
    simp [base]

lemma card_topS (R : Finset (Fin n)) : (topS R).card + R.card = 2 * n := by
  have h : (topS R).card = ∑ y : Idx n, if y ∈ topS R then 1 else 0 := by simp
  rw [h, sum_idx]
  have h1 : ∀ i : Fin n, (if toLex (Sum.inl i) ∈ topS R then 1 else 0) = 1 := fun i => if_pos (inl_topS R i)
  have h2 : ∀ i : Fin n, (if toLex (Sum.inr i) ∈ topS R then 1 else 0) = if i ∈ Rᶜ then 1 else 0 := fun i => by
    simp only [inr_topS, Finset.mem_compl]
  simp only [h1, h2]
  have := Finset.card_add_card_compl R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.sum_ite_mem, Finset.univ_inter] at this ⊢
  omega

lemma insert_topS {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    insert (toLex (Sum.inr i)) (topS R) = topS (R.erase i) := by
  refine idx_ext (fun j => ?_) fun j => ?_
  · simp [inl_topS]
  · rw [Finset.mem_insert, inr_topS, inr_topS, Finset.mem_erase, toLex_inj, Sum.inr.injEq]
    tauto

/-- The sign of the Hodge star. -/
def ep (R : Finset (Fin n)) : ℤ := ∏ i ∈ Rᶜ, sg i Finset.univ

lemma ep_sq (R : Finset (Fin n)) : ep R * ep R = 1 := by
  unfold ep
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sg_sq i _

lemma ep_erase {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) : ep (R.erase i) = sg i Finset.univ * ep R := by
  unfold ep
  rw [Finset.compl_erase, Finset.prod_insert (by simpa using hi)]

lemma sg_compl (R : Finset (Fin n)) (i : Fin n) : sg i Rᶜ * sg i R = sg i Finset.univ := by
  rw [sg_prod, sg_prod, sg_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ R <;> by_cases h' : j < i <;> simp [h, h']

lemma sg_topS (R : Finset (Fin n)) (i : Fin n) : sg (toLex (Sum.inr i)) (topS R) = (-1) ^ n * sg i Rᶜ := by
  rw [sg_prod, prod_idx, sg_prod]
  congr 1
  · have : ∀ j : Fin n, (if toLex (Sum.inl j) ∈ topS R ∧ toLex (Sum.inl j) < toLex (Sum.inr i) then (-1 : ℤ) else 1)
        = -1 := fun j => if_pos ⟨inl_topS R j, Sum.Lex.inl_lt_inr _ _⟩
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [inr_topS, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr, Finset.mem_compl]

lemma sign_key {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    ep R * sg (toLex (Sum.inr i)) (topS R) = (-1) ^ n * (sg i R * ep (R.erase i)) := by
  rw [sg_topS, ep_erase hi, ← sg_compl]
  linear_combination (-(-1) ^ n * ep R * sg i Rᶜ) * sg_sq i R

/-- Restriction to the zero section, with the Hodge star. -/
noncomputable def resP (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (n : ℕ) :
    (Finset (Idx n) → MvPolynomial (Fin n) A) →ₗ[k] (Finset (Fin n) → A) where
  toFun c R := ep R • coeff 0 (c (topS R))
  map_add' a b := by funext R; simp
  map_smul' r a := by funext R; simp [smul_comm r]

open Classical in
/-- Extension from the zero section. -/
noncomputable def extJ (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (n : ℕ) :
    (Finset (Fin n) → A) →ₗ[k] (Finset (Idx n) → MvPolynomial (Fin n) A) where
  toFun w S := if ∀ i, toLex (Sum.inl i) ∈ S then ep (base S) • C (w (base S)) else 0
  map_add' a b := by funext S; by_cases h : ∀ i, toLex (Sum.inl i) ∈ S <;> simp [h]
  map_smul' r w := by
    funext S
    by_cases h : ∀ i, toLex (Sum.inl i) ∈ S
    · simp only [Pi.smul_apply, if_pos h, RingHom.id_apply]
      have : (C (r • w (base S)) : MvPolynomial (Fin n) A) = r • C (w (base S)) := by
        rw [Algebra.smul_def, C_mul, Algebra.smul_def, MvPolynomial.algebraMap_apply]
      rw [this, smul_comm r]
    · simp only [Pi.smul_apply, if_neg h, smul_zero]

lemma resP_apply (c : Finset (Idx n) → MvPolynomial (Fin n) A) (R : Finset (Fin n)) :
    resP k A n c R = ep R • coeff 0 (c (topS R)) := rfl

lemma extJ_pos (w : Finset (Fin n) → A) {S : Finset (Idx n)} (h : ∀ i, toLex (Sum.inl i) ∈ S) :
    extJ k A n w S = ep (base S) • C (w (base S)) := if_pos h

lemma extJ_neg (w : Finset (Fin n) → A) {S : Finset (Idx n)} (h : ¬ ∀ i, toLex (Sum.inl i) ∈ S) :
    extJ k A n w S = 0 := if_neg h

lemma res_ext (w : Finset (Fin n) → A) : resP k A n (extJ k A n w) = w := by
  funext R
  rw [resP_apply, extJ_pos w (inl_topS R), base_topS, coeff_smul, smul_smul, ep_sq, one_smul, coeff_zero_C]

lemma ext_res (c : Finset (Idx n) → MvPolynomial (Fin n) A) {S : Finset (Idx n)}
    (h : ∀ i, toLex (Sum.inl i) ∈ S) : extJ k A n (resP k A n c) S = C (coeff 0 (c S)) := by
  rw [extJ_pos _ h, resP_apply, topS_base h, ← map_zsmul, smul_smul, ep_sq, one_smul]

variable (δ : Fin n → Derivation k A A) (x : Fin n → A)

lemma res_lower (c : Finset (Idx n) → MvPolynomial (Fin n) A) :
    resP k A n (lower (poissonOp δ x) c) = (-(-1) ^ n : ℤ) • raise (deRhamOp δ) (resP k A n c) := by
  funext R
  have hc : (topS R)ᶜ = R.image fun i => (toLex (Sum.inr i) : Idx n) := by
    refine idx_ext (fun i => ?_) fun i => ?_
    · rw [Finset.mem_compl, Finset.mem_image]
      refine ⟨fun h => absurd (inl_topS R i) h, ?_⟩
      rintro ⟨j, _, hj⟩
      cases toLex.injective hj
    · rw [Finset.mem_compl, inr_topS, Finset.mem_image, not_not]
      refine ⟨fun h => ⟨i, h, rfl⟩, ?_⟩
      rintro ⟨j, h, hj⟩
      cases toLex.injective hj
      exact h
  rw [resP_apply, lower_apply, hc, Finset.sum_image (fun i _ j _ h => Sum.inr_injective (toLex.injective h)),
    coeff_sum, Finset.smul_sum, Pi.smul_apply, raise_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  show ep R • coeff 0 (sg (toLex (Sum.inr i)) (topS R) • poissonOp δ x (toLex (Sum.inr i))
    (c (insert (toLex (Sum.inr i)) (topS R)))) = _ • sg i R • δ i (ep (R.erase i) • coeff 0 (c (topS (R.erase i))))
  rw [poisson_inr, insert_topS hi, coeff_smul, coeff_neg, coeff_baseD, map_zsmul, smul_smul, smul_smul, smul_smul,
    sign_key hi, smul_neg, ← neg_smul]
  congr 1
  ring

/-- The weight of a coefficient of a polyvector on the cotangent bundle. -/
noncomputable def wt (S : Finset (Idx n)) (α : Fin n →₀ ℕ) : ℕ :=
  α.degree + ∑ i, if toLex (Sum.inl i) ∈ S then 0 else 1

/-- Multiplication by the fibre coordinates. -/
noncomputable def mulXi (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (y : Idx n) :
    MvPolynomial (Fin n) A →ₗ[k] MvPolynomial (Fin n) A :=
  Sum.elim (fun i => LinearMap.mulLeft k (X i)) (fun _ => 0) (ofLex y)

/-- The rescaled operator. -/
noncomputable def cG (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (n : ℕ) :
    (Finset (Idx n) → MvPolynomial (Fin n) A) →ₗ[k] (Finset (Idx n) → MvPolynomial (Fin n) A) where
  toFun c S := scal (fun α => ((wt S α : ℕ) : k)⁻¹) (c S)
  map_add' a b := by funext R; simp
  map_smul' r a := by funext R; simp

lemma cG_apply (c : Finset (Idx n) → MvPolynomial (Fin n) A) (S : Finset (Idx n)) :
    cG k A n c S = scal (fun α => ((wt S α : ℕ) : k)⁻¹) (c S) := rfl

variable {δ x}

lemma cG_comm (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) (c : Finset (Idx n) → MvPolynomial (Fin n) A) :
    lower (poissonOp δ x) (cG k A n c) = cG k A n (lower (poissonOp δ x) c) := by
  funext S
  rw [cG_apply, lower_apply, lower_apply, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [map_zsmul, cG_apply]
  congr 1
  have hy' : y ∉ S := Finset.mem_compl.1 hy
  obtain ⟨i | i, rfl⟩ := toLex.surjective y
  · rw [poisson_inl δ x hx, poisson_inl δ x hx]
    ext α
    rw [coeff_fibD, coeff_scal, coeff_scal, coeff_fibD, smul_mul_assoc]
    congr 3
    unfold wt
    rw [map_add, Finsupp.degree_single, add_assoc]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      if_pos (Finset.mem_insert_self _ _), if_neg hy', zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have : toLex (Sum.inl j) ≠ (toLex (Sum.inl i) : Idx n) := fun h =>
      (Finset.ne_of_mem_erase hj) (Sum.inl_injective (toLex.injective h))
    simp only [Finset.mem_insert, this, false_or]
  · rw [poisson_inr δ x, poisson_inr δ x, map_neg]
    congr 1
    ext α
    rw [coeff_baseD, coeff_scal, coeff_scal, coeff_baseD, Derivation.map_smul]
    congr 3
    unfold wt
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : toLex (Sum.inl j) ≠ (toLex (Sum.inr i) : Idx n) := fun h => by
      cases toLex.injective h
    simp only [Finset.mem_insert, this, false_or]

lemma coeff_X_fibD (i : Fin n) (f : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) :
    coeff α (X i * fibD (k := k) i f) = (α i : A) * coeff α f := by
  classical
  rw [coeff_X_mul']
  split_ifs with h
  · have hi : 1 ≤ α i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)
    rw [coeff_fibD, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi), mul_comm]
    congr 1
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have := congrArg (Nat.cast : ℕ → A) (Nat.sub_add_cancel hi)
    rwa [Nat.cast_add, Nat.cast_one] at this
  · rw [Finsupp.notMem_support_iff.1 h]
    simp

lemma coeff_fibD_X (i : Fin n) (f : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) :
    coeff α (fibD (k := k) i (X i * f)) = ((α i : A) + 1) * coeff α f := by
  have : fibD (k := k) i (X i * f) = X i * fibD (k := k) i f + f := by
    show pderiv i (X i * f) = X i * pderiv i f + f
    rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
  rw [this, coeff_add, coeff_X_fibD]
  ring

lemma mulXi_comm (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) {y z : Idx n} (hyz : y ≠ z)
    (f : MvPolynomial (Fin n) A) :
    poissonOp δ x y (mulXi k A z f) = mulXi k A z (poissonOp δ x y f) := by
  have h1 : ∀ i f, mulXi k A (toLex (Sum.inl i) : Idx n) f = X i * f := fun i f => rfl
  have h2 : ∀ i f, mulXi k A (toLex (Sum.inr i) : Idx n) f = 0 := fun i f => rfl
  obtain ⟨z | z, rfl⟩ := toLex.surjective z
  · rw [h1, h1]
    obtain ⟨y | y, rfl⟩ := toLex.surjective y
    · have : z ≠ y := fun h => hyz (by rw [h])
      rw [poisson_inl δ x hx, poisson_inl δ x hx]
      show pderiv y (X z * f) = X z * pderiv y f
      rw [Derivation.leibniz, pderiv_X_of_ne this]
      simp
    · rw [poisson_inr δ x, poisson_inr δ x, mul_comm, baseD_mul_X, mul_neg, mul_comm]
  · rw [h2, h2, map_zero]

lemma chart_cartan (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (c : Finset (Idx n) → MvPolynomial (Fin n) A) (S : Finset (Idx n)) (α : Fin n →₀ ℕ) :
    coeff α ((lower (poissonOp δ x) (raise (mulXi k A) c) + raise (mulXi k A) (lower (poissonOp δ x) c)) S) =
      (wt S α : A) * coeff α (c S) := by
  rw [Pi.add_apply, cartan]
  · have h0 : ∑ y ∈ Sᶜ, poissonOp δ x y (mulXi k A y (c S)) + ∑ y ∈ S, mulXi k A y (poissonOp δ x y (c S)) =
        ∑ y, if y ∈ S then mulXi k A y (poissonOp δ x y (c S)) else poissonOp δ x y (mulXi k A y (c S)) := by
      rw [← Finset.sum_compl_add_sum S]
      congr 1
      · exact Finset.sum_congr rfl fun y hy => (if_neg (Finset.mem_compl.1 hy)).symm
      · exact Finset.sum_congr rfl fun y hy => (if_pos hy).symm
    have h1 : ∀ i f, mulXi k A (toLex (Sum.inl i) : Idx n) f = X i * f := fun i f => rfl
    have h2 : ∀ i f, mulXi k A (toLex (Sum.inr i) : Idx n) f = 0 := fun i f => rfl
    rw [h0, sum_idx]
    simp only [h1, h2, poisson_inl δ x hx, map_zero, ite_self, Finset.sum_const_zero, add_zero]
    rw [coeff_sum]
    have h3 : ∀ i, coeff α (if toLex (Sum.inl i) ∈ S then X i * fibD (k := k) i (c S) else
        fibD (k := k) i (X i * c S)) = ((α i : A) + if toLex (Sum.inl i) ∈ S then 0 else 1) * coeff α (c S) := by
      intro i
      split_ifs
      · rw [coeff_X_fibD, add_zero]
      · rw [coeff_fibD_X]
    simp only [h3]
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    unfold wt
    rw [Finsupp.degree_eq_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · exact fun y z hyz f => mulXi_comm hx hyz f

lemma wt_zero {S : Finset (Idx n)} {α : Fin n →₀ ℕ} : wt S α = 0 ↔ α = 0 ∧ ∀ i, toLex (Sum.inl i) ∈ S := by
  unfold wt
  rw [Nat.add_eq_zero_iff, Finsupp.degree_eq_zero_iff, Finset.sum_eq_zero_iff]
  simp

variable [CharZero k]

lemma chart_homotopy (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (c : Finset (Idx n) → MvPolynomial (Fin n) A) :
    c - extJ k A n (resP k A n c) = lower (poissonOp δ x) (cG k A n (raise (mulXi k A) c)) +
      cG k A n (raise (mulXi k A) (lower (poissonOp δ x) c)) := by
  rw [cG_comm hx, ← map_add]
  funext S
  ext α
  rw [cG_apply, coeff_scal, chart_cartan hx, Pi.sub_apply, coeff_sub]
  by_cases h : wt S α = 0
  · obtain ⟨rfl, h2⟩ := wt_zero.1 h
    rw [h, ext_res c h2, coeff_zero_C]
    simp
  · have h0 : coeff α (extJ k A n (resP k A n c) S) = 0 := by
      classical
      by_cases h2 : ∀ i, toLex (Sum.inl i) ∈ S
      · rw [ext_res c h2, coeff_C, if_neg fun e => h (wt_zero.2 ⟨e.symm, h2⟩)]
      · rw [extJ_neg _ h2, coeff_zero]
    have h3 : ((wt S α : ℕ) : k) ≠ 0 := by exact_mod_cast h
    have h4 : (wt S α : A) * coeff α (c S) = ((wt S α : ℕ) : k) • coeff α (c S) := by
      rw [Algebra.smul_def, map_natCast]
    rw [h0, sub_zero, h4, smul_smul, inv_mul_cancel₀ h3, one_smul]

lemma ext_raise (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (w : Finset (Fin n) → A) :
    extJ k A n (raise (deRhamOp δ) w) = lower (poissonOp δ x) ((-(-1) ^ n : ℤ) • extJ k A n w) := by
  have dd := lower_lower (poissonOp δ x) (poisson_comm δ x hδ hx)
  set d := lower (poissonOp δ x)
  set c := extJ k A n w
  have h1 := chart_homotopy hx c
  rw [res_ext, sub_self] at h1
  have h2 := chart_homotopy hx (d c)
  rw [res_lower, res_ext] at h2
  change _ = d _ + cG k A n (raise (mulXi k A) (d (d c))) at h2
  rw [dd, map_zero, map_zero, add_zero] at h2
  have h3 : d (cG k A n (raise (mulXi k A) (d c))) = 0 := by
    have := congrArg d h1
    rw [map_zero] at this
    change _ = d (d _ + _) at this
    rw [map_add, dd, zero_add] at this
    exact this.symm
  rw [h3, sub_eq_zero, map_zsmul] at h2
  have e : (-(-1) ^ n : ℤ) * (-(-1) ^ n) = 1 := by
    rw [neg_mul_neg, ← mul_pow]
    simp
  rw [map_zsmul, h2, smul_smul, e, one_smul]

omit [CharZero k] in
lemma cG_deg {h : ℕ → Prop} {c : Finset (Idx n) → MvPolynomial (Fin n) A} (hc : c ∈ deg k _ (Idx n) h) :
    cG k A n c ∈ deg k _ (Idx n) h := fun S hS => by rw [cG_apply, hc S hS, map_zero]

omit [CharZero k] in
lemma resP_deg {h h' : ℕ → Prop} (H : ∀ a b, a + b = 2 * n → h a → h' b)
    {c : Finset (Idx n) → MvPolynomial (Fin n) A} (hc : c ∈ deg k _ (Idx n) h) :
    resP k A n c ∈ deg k A (Fin n) h' := fun R hR => by
  rw [resP_apply, hc _ fun e => hR (H _ _ (card_topS R) e), coeff_zero, smul_zero]

omit [CharZero k] in
lemma extJ_deg {h h' : ℕ → Prop} (H : ∀ a b, a + b = 2 * n → h' b → h a)
    {w : Finset (Fin n) → A} (hw : w ∈ deg k A (Fin n) h') : extJ k A n w ∈ deg k _ (Idx n) h := fun S hS => by
  by_cases h2 : ∀ i, toLex (Sum.inl i) ∈ S
  · have := card_topS (base S)
    rw [topS_base h2] at this
    rw [extJ_pos w h2, hw _ fun e => hS (H _ _ this e), C_0, smul_zero]
  · exact extJ_neg w h2

/-- The homology of the Poisson complex of a chart is de Rham cohomology. -/
lemma poisson_deRham (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (p q : ℕ) (hpq : p + q = 2 * n) : Nonempty (HPoisson δ x p ≃ₗ[k] HRaise (deRhamOp δ) q) := by
  refine isoH _ _ _ _ (resP k A n) (extJ k A n) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro c ⟨hc, hc'⟩
    refine ⟨resP_deg (fun a b h h' => by omega) hc, ?_⟩
    have h1 : lower (poissonOp δ x) c = 0 := hc'
    have h2 := res_lower δ x c
    rw [h1, map_zero] at h2
    show raise (deRhamOp δ) (resP k A n c) = 0
    have e : (-(-1) ^ n : ℤ) * (-(-1) ^ n) = 1 := by
      rw [neg_mul_neg, ← mul_pow]
      simp
    rw [← one_smul ℤ (raise (deRhamOp δ) (resP k A n c)), ← e, ← smul_smul, ← h2, smul_zero]
  · rintro _ ⟨c, hc, rfl⟩
    rw [res_lower, ← map_zsmul]
    exact ⟨_, zsmul_mem (resP_deg (fun a b h h' => by omega) hc) _, rfl⟩
  · rintro w ⟨hw, hw'⟩
    refine ⟨extJ_deg (fun a b h h' => by omega) hw, ?_⟩
    have h1 : raise (deRhamOp δ) w = 0 := hw'
    have h2 := ext_raise hδ hx w
    rw [h1, map_zero, map_zsmul] at h2
    show lower (poissonOp δ x) (extJ k A n w) = 0
    have e : (-(-1) ^ n : ℤ) * (-(-1) ^ n) = 1 := by
      rw [neg_mul_neg, ← mul_pow]
      simp
    rw [← one_smul ℤ (lower (poissonOp δ x) (extJ k A n w)), ← e, ← smul_smul, ← h2, smul_zero]
  · rintro _ ⟨w, hw, rfl⟩
    rw [ext_raise hδ hx]
    exact ⟨_, zsmul_mem (extJ_deg (fun a b h h' => by omega) hw) _, rfl⟩
  · rintro c ⟨hc, hc'⟩
    have h1 : lower (poissonOp δ x) c = 0 := hc'
    rw [chart_homotopy hx, h1, map_zero, map_zero, add_zero]
    exact ⟨_, cG_deg (raise_deg _ hc), rfl⟩
  · intro w _
    rw [res_ext, sub_self]
    exact zero_mem _
end contraction

lemma high {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] {n : ℕ} (T : Idx n → V →ₗ[k] V)
    (p : ℕ) (hp : 2 * n < p) : Subsingleton (HLower T p) := by
  have : Subsingleton ↥(cyc (lower T) p) := by
    refine ⟨fun a b => ?_⟩
    have h : ∀ c : ↥(cyc (lower T) p), c = 0 := fun c => by
      refine Subtype.ext (funext fun S => c.2.1 S ?_)
      have := Finset.card_le_univ S
      have e : Fintype.card (Idx n) = 2 * n := by
        rw [Fintype.card_lex, Fintype.card_sum, Fintype.card_fin]
        ring
      show ¬ S.card = p
      omega
    rw [h a, h b]
  exact (Submodule.Quotient.mk_surjective _).subsingleton

theorem OMA.solution : type_of% @OMA.S_mo_323324.main := by
  intro k _ _ n
  have hw : ∀ (A : Type _) [CommRing A] [Algebra k A] (δ : Fin n → Derivation k A A) (x : Fin n → A)
      (_ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (_ : ∀ i j, δ i (x j) = if i = j then 1 else 0) (p : ℕ),
      Nonempty (HWeyl δ x p ≃ₗ[k] HPoisson δ x p) := by
    intro A _ _ δ x hδ hx p
    obtain ⟨σ, -, -, h⟩ := normal_iso hδ hx
    obtain ⟨e⟩ := transport (V' := DiffOp δ) σ (poissonOp δ x) (weylOp δ x) h p
    exact ⟨e.symm⟩
  constructor
  · intro A _ _ δ x hδ hx
    have hw' : ∀ p, Nonempty (HWeyl δ x p ≃ₗ[k] HPoisson δ x p) := by
      intro p
      obtain ⟨σ, -, -, h⟩ := normal_iso hδ hx
      obtain ⟨e⟩ := transport (V' := DiffOp δ) σ (poissonOp δ x) (weylOp δ x) h p
      exact ⟨e.symm⟩
    refine ⟨⟨fun p => bdLower_le _ (poisson_comm δ x hδ hx) p, fun p => bdLower_le _ ?_ p,
      fun p => bdRaise_le _ hδ p⟩, normal_iso hδ hx, fun p q hpq => ?_⟩
    · obtain ⟨σ, -, -, h⟩ := normal_iso hδ hx
      intro y z P
      obtain ⟨f, rfl⟩ := σ.surjective P
      rw [← h, ← h, ← h, ← h, poisson_comm δ x hδ hx]
    · obtain ⟨e⟩ := poisson_deRham hδ hx p q hpq
      obtain ⟨e'⟩ := hw' p
      exact ⟨⟨e⟩, ⟨e'.trans e⟩⟩
  · have hδ : ∀ i j (a : MvPowerSeries (Fin n) k), MvPowerSeries.pderiv k i (MvPowerSeries.pderiv k j a) =
        MvPowerSeries.pderiv k j (MvPowerSeries.pderiv k i a) := pderiv_pderiv
    have hx : ∀ i j : Fin n, MvPowerSeries.pderiv k i (MvPowerSeries.X j : MvPowerSeries (Fin n) k) =
        if i = j then 1 else 0 := fun i j => by
      split_ifs with h
      · rw [h, MvPowerSeries.pderiv_X_self]
      · exact MvPowerSeries.pderiv_X_of_ne (Ne.symm h)
    obtain ⟨e0⟩ := disc_zero (k := k) (n := n)
    obtain ⟨e1⟩ := poisson_deRham hδ hx (2 * n) 0 rfl
    obtain ⟨e2⟩ := hw _ _ _ hδ hx (2 * n)
    refine ⟨⟨e1.trans e0⟩, ⟨e2.trans (e1.trans e0)⟩, fun p hp => ?_⟩
    have hs : Subsingleton (HPoisson (MvPowerSeries.pderiv k)
        (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k) p) := by
      rcases lt_or_gt_of_ne hp with h | h
      · obtain ⟨e⟩ := poisson_deRham hδ hx p (2 * n - p) (by omega)
        have := disc_pos (k := k) (n := n) (2 * n - p) (by omega)
        exact e.toEquiv.subsingleton
      · exact high _ p h
    obtain ⟨e⟩ := hw _ _ _ hδ hx p
    exact ⟨hs, e.toEquiv.subsingleton⟩
