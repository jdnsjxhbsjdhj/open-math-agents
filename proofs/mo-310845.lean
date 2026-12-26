import OMAStatements.S_mo_310845

open OMA.S_mo_310845

private lemma part1
    (K : Type) [Field K] (C : ℕ → Type)
    [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)] [∀ k, FiniteDimensional K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) (N : ℕ)
    (hchain : ∀ k x, d k (d (k + 1) x) = 0)
    (hvanish : ∀ k ≥ N, Subsingleton (C k)) :
    (betti d 0 + Module.finrank K (LinearMap.range (d 0)) =
      Module.finrank K (C 0)) ∧
    (∀ k, betti d (k + 1) +
      Module.finrank K (LinearMap.range (d k)) +
      Module.finrank K (LinearMap.range (d (k + 1))) = Module.finrank K (C (k + 1))) ∧
    (∑ k ∈ Finset.range N, betti d k ≤
      ∑ k ∈ Finset.range N, Module.finrank K (C k)) ∧
    (∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (betti d k : ℤ) =
      ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (Module.finrank K (C k) : ℤ)) := by
  have h0 : betti d 0 + Module.finrank K (LinearMap.range (d 0)) =
      Module.finrank K (C 0) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (d 0))
  have hsucc : ∀ k,
      betti d (k + 1) +
      Module.finrank K (LinearMap.range (d k)) +
      Module.finrank K (LinearMap.range (d (k + 1))) = Module.finrank K (C (k + 1)) := by
    intro k
    have hle : LinearMap.range (d (k + 1)) ≤ LinearMap.ker (d k) := by
      rintro _ ⟨x, rfl⟩
      exact hchain k x
    have hq := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype)
    have heq_sub : Module.finrank K
        ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype) =
        Module.finrank K (LinearMap.range (d (k + 1))) :=
      (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker (d k)
    change betti d (k + 1) +
        Module.finrank K ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype) =
      Module.finrank K (LinearMap.ker (d k)) at hq
    omega
  have hle_sum : ∑ k ∈ Finset.range N, betti d k ≤
      ∑ k ∈ Finset.range N, Module.finrank K (C k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    cases k with
    | zero => omega
    | succ m =>
      have := hsucc m
      omega
  let tail : ℕ → ℤ
    | 0 => 0
    | m + 1 => (-1 : ℤ) ^ m * (Module.finrank K (LinearMap.range (d m)) : ℤ)
  have heuler_aux : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (-1 : ℤ) ^ k * (betti d k : ℤ) =
        (∑ k ∈ Finset.range M, (-1 : ℤ) ^ k * (Module.finrank K (C k) : ℤ)) - tail M := by
    intro M
    induction M with
    | zero => simp [tail]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      cases m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, tail, pow_zero, one_mul]
        omega
      | succ j =>
        simp only [tail]
        have hjm := hsucc j
        have hpow : (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) := by
          rw [pow_succ]; ring
        have hjmZ : (betti d (j + 1) : ℤ) +
            (Module.finrank K (LinearMap.range (d j)) : ℤ) +
            (Module.finrank K (LinearMap.range (d (j + 1))) : ℤ) =
            (Module.finrank K (C (j + 1)) : ℤ) := by exact_mod_cast hjm
        linear_combination (-1 : ℤ) ^ (j + 1) * hjmZ +
          (Module.finrank K (LinearMap.range (d j)) : ℤ) * hpow
  have heuler : ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (betti d k : ℤ) =
      ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (Module.finrank K (C k) : ℤ) := by
    rw [heuler_aux N]
    cases N with
    | zero => simp [tail]
    | succ M =>
      simp only [tail]
      have hsub : Subsingleton (C (M + 1)) := hvanish (M + 1) (le_refl _)
      have hrange0 : LinearMap.range (d M) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx, map_zero]
        exact Submodule.zero_mem _
      have hdim0 : Module.finrank K (LinearMap.range (d M)) = 0 := by
        rw [hrange0]
        exact finrank_bot K (C M)
      rw [hdim0]
      simp
  exact ⟨h0, hsucc, hle_sum, heuler⟩

private noncomputable def indicatorDeg {V : Type*} [DecidableEq V] (s : Finset V) : V →₀ ℕ :=
  ∑ v ∈ s, Finsupp.single v 1

private lemma indicatorDeg_apply {V : Type*} [DecidableEq V] (s : Finset V) (w : V) :
    indicatorDeg s w = if w ∈ s then 1 else 0 := by
  classical
  unfold indicatorDeg
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private lemma indicatorDeg_inj {V : Type*} [DecidableEq V] {s t : Finset V}
    (h : indicatorDeg s = indicatorDeg t) : s = t := by
  ext w
  have hw := congrFun (congrArg DFunLike.coe h) w
  simp only [indicatorDeg_apply] at hw
  by_cases hs : w ∈ s <;> by_cases ht : w ∈ t <;> simp [hs, ht] at hw ⊢

private lemma prod_X_eq_monomial {V K : Type*} [DecidableEq V] [CommRing K] (s : Finset V) :
    (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V K)) =
      MvPolynomial.monomial (indicatorDeg s) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [indicatorDeg, MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    unfold indicatorDeg
    rw [Finset.sum_insert ha, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

private lemma monomial_eq_indicator {V : Type*} [DecidableEq V] (d : V →₀ ℕ)
    (h1 : ∀ v, d v ≤ 1) : d = indicatorDeg d.support := by
  ext w
  simp only [indicatorDeg_apply, Finsupp.mem_support_iff]
  have hw := h1 w
  by_cases h0 : d w = 0
  · simp [h0]
  · simp [h0]
    omega

private lemma coeff_mul_X_sq_indicator {V K : Type*} [DecidableEq V] [CommRing K]
    (r : MvPolynomial V K) (v : V) (s : Finset V) :
    MvPolynomial.coeff (indicatorDeg s) (r * MvPolynomial.X v ^ 2) = 0 := by
  have hX2 : (MvPolynomial.X v : MvPolynomial V K) ^ 2 =
      MvPolynomial.monomial (Finsupp.single v 2) (1 : K) := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← Finsupp.single_add]
  rw [hX2]
  induction r using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_mul, MvPolynomial.coeff_add, ihp, ihq, add_zero]
  | monomial a c =>
    rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hv := congrFun (congrArg DFunLike.coe h) v
      rw [Finsupp.add_apply, Finsupp.single_eq_same, indicatorDeg_apply] at hv
      split_ifs at hv <;> omega
    · rfl

private lemma coeff_mul_X_mul_X_indicator {V K : Type*} [DecidableEq V] [CommRing K]
    {G : SimpleGraph V} (r : MvPolynomial V K) {u v : V} (hadj : G.Adj u v)
    (s : IndepSets G) :
    MvPolynomial.coeff (indicatorDeg s.1) (r * (MvPolynomial.X u * MvPolynomial.X v)) = 0 := by
  have hXuv : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [hXuv]
  induction r using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_mul, MvPolynomial.coeff_add, ihp, ihq, add_zero]
  | monomial a c =>
    rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hu_eq := congrFun (congrArg DFunLike.coe h) u
      have hv_eq := congrFun (congrArg DFunLike.coe h) v
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        indicatorDeg_apply] at hu_eq
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        indicatorDeg_apply] at hv_eq
      have hu_mem : u ∈ s.1 := by
        by_contra hnu
        simp [hnu] at hu_eq
      have hv_mem : v ∈ s.1 := by
        by_contra hnv
        simp [hnv] at hv_eq
      exact s.2 u hu_mem v hv_mem hadj
    · rfl

private lemma monomial_mem_sr_of_ge_two {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (d : V →₀ ℕ) (v : V) (hv : 2 ≤ d v) :
    MvPolynomial.monomial d (1 : K) ∈ stanleyReisnerIdeal G K := by
  classical
  have hle : Finsupp.single v 2 ≤ d := by
    intro w
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hv
    · exact Nat.zero_le _
  have hadd : (d - Finsupp.single v 2) + Finsupp.single v 2 = d :=
    tsub_add_cancel_of_le hle
  have hX2 : (MvPolynomial.X v : MvPolynomial V K) ^ 2 =
      MvPolynomial.monomial (Finsupp.single v 2) (1 : K) := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← Finsupp.single_add]
  have hmul : MvPolynomial.monomial d (1 : K) =
      MvPolynomial.monomial (d - Finsupp.single v 2) (1 : K) * (MvPolynomial.X v ^ 2) := by
    rw [hX2, MvPolynomial.monomial_mul, mul_one, hadd]
  rw [hmul]
  refine Ideal.mul_mem_left _ _ ?_
  exact Ideal.subset_span (Or.inl ⟨v, rfl⟩)

private lemma monomial_mem_sr_of_adj {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (d : V →₀ ℕ) {u v : V} (hu : u ∈ d.support) (hv : v ∈ d.support)
    (hadj : G.Adj u v) :
    MvPolynomial.monomial d (1 : K) ∈ stanleyReisnerIdeal G K := by
  classical
  have hne : u ≠ v := G.ne_of_adj hadj
  have hu1 : 1 ≤ d u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
  have hv1 : 1 ≤ d v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ d := by
    intro w
    rw [Finsupp.add_apply]
    simp only [Finsupp.single_apply]
    by_cases hwu : u = w
    · subst hwu
      simp [hne.symm, hu1]
    · by_cases hwv : v = w
      · subst hwv
        simp [hwu, hv1]
      · simp [hwu, hwv]
  have hadd : (d - (Finsupp.single u 1 + Finsupp.single v 1)) +
      (Finsupp.single u 1 + Finsupp.single v 1) = d := tsub_add_cancel_of_le hle
  have hXuv : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have hmul : MvPolynomial.monomial d (1 : K) =
      MvPolynomial.monomial (d - (Finsupp.single u 1 + Finsupp.single v 1)) (1 : K) *
        (MvPolynomial.X u * MvPolynomial.X v) := by
    rw [hXuv, MvPolynomial.monomial_mul, mul_one, hadd]
  rw [hmul]
  refine Ideal.mul_mem_left _ _ ?_
  exact Ideal.subset_span (Or.inr ⟨u, v, hadj, rfl⟩)

private lemma part2
    (V K : Type) [Fintype V] [DecidableEq V] [Field K] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nonempty ((MvPolynomial V K ⧸ stanleyReisnerIdeal G K) ≃ₗ[K] (IndepSets G → K)) ∧
    Module.finrank K (MvPolynomial V K ⧸ stanleyReisnerIdeal G K) =
      Fintype.card (IndepSets G) := by
  classical
  let I := stanleyReisnerIdeal G K
  let evalLin : MvPolynomial V K →ₗ[K] (IndepSets G → K) :=
    { toFun := fun p s => MvPolynomial.coeff (indicatorDeg s.1) p
      map_add' := fun p q => by
        funext s; simp [MvPolynomial.coeff_add]
      map_smul' := fun c p => by
        funext s; simp [MvPolynomial.coeff_smul] }
  have hI_mul_zero : ∀ p ∈ I, ∀ r : MvPolynomial V K, evalLin (r * p) = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro g hg r
      funext s
      rcases hg with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
      · exact coeff_mul_X_sq_indicator r v s.1
      · exact coeff_mul_X_mul_X_indicator r hadj s
    · intro r
      simp
    · intro x y _ _ hx hy r
      rw [mul_add, map_add, hx r, hy r, add_zero]
    · intro r' x _ ih r
      change evalLin (r * (r' * x)) = 0
      rw [← mul_assoc]
      exact ih (r * r')
  have hI_zero : ∀ p ∈ I, evalLin p = 0 := fun p hp => by
    simpa using hI_mul_zero p hp 1
  let mkQ : MvPolynomial V K →ₗ[K] (MvPolynomial V K ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap
  have hmkQ_smul : ∀ (c : K) (p : MvPolynomial V K),
      c • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (c • p) :=
    fun c p => (mkQ.map_smul c p).symm
  let toFunQ : (MvPolynomial V K ⧸ I) → (IndepSets G → K) :=
    Quotient.lift evalLin fun a b hab => by
      have hmem : a - b ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hab)
      have h0 : evalLin (a - b) = 0 := hI_zero (a - b) hmem
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
  have htoFunQ_mk : ∀ p : MvPolynomial V K, toFunQ (Ideal.Quotient.mk I p) = evalLin p :=
    fun _ => rfl
  let invFunQ : (IndepSets G → K) → (MvPolynomial V K ⧸ I) :=
    fun f => ∑ s : IndepSets G, f s • Ideal.Quotient.mk I (∏ v ∈ s.1, MvPolynomial.X v)
  have hright : ∀ f : IndepSets G → K, toFunQ (invFunQ f) = f := by
    intro f
    have hinv_eq : invFunQ f =
        Ideal.Quotient.mk I
          (∑ s : IndepSets G, f s • ∏ v ∈ s.1, (MvPolynomial.X v : MvPolynomial V K)) := by
      unfold invFunQ
      rw [map_sum (Ideal.Quotient.mk I)]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact hmkQ_smul (f s) _
    rw [hinv_eq, htoFunQ_mk]
    funext t
    change MvPolynomial.coeff (indicatorDeg t.1)
      (∑ s : IndepSets G, f s • ∏ v ∈ s.1, (MvPolynomial.X v : MvPolynomial V K)) = f t
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ s : IndepSets G,
        MvPolynomial.coeff (indicatorDeg t.1)
          (f s • ∏ v ∈ s.1, (MvPolynomial.X v : MvPolynomial V K)) =
        if s = t then f t else 0 := by
      intro s
      rw [MvPolynomial.coeff_smul, prod_X_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hst : s = t
      · subst hst; simp
      · have hne : indicatorDeg s.1 ≠ indicatorDeg t.1 := fun h =>
          hst (Subtype.ext (indicatorDeg_inj h))
        simp [hne, hst]
    simp [hterm]
  have hleft_mon : ∀ (d : V →₀ ℕ) (c : K),
      invFunQ (toFunQ (Ideal.Quotient.mk I (MvPolynomial.monomial d c))) =
        Ideal.Quotient.mk I (MvPolynomial.monomial d c) := by
    intro d c
    rw [htoFunQ_mk]
    by_cases hle1 : ∀ v, d v ≤ 1
    · by_cases hind : ∀ u ∈ d.support, ∀ v ∈ d.support, ¬ G.Adj u v
      · let s0 : IndepSets G := ⟨d.support, hind⟩
        have hd_eq : d = indicatorDeg s0.1 := monomial_eq_indicator d hle1
        have heval : ∀ s : IndepSets G, evalLin (MvPolynomial.monomial d c) s =
            if s = s0 then c else 0 := by
          intro s
          change MvPolynomial.coeff (indicatorDeg s.1) (MvPolynomial.monomial d c) = _
          rw [hd_eq, MvPolynomial.coeff_monomial]
          by_cases hss : s = s0
          · subst hss; simp
          · have hne : indicatorDeg s0.1 ≠ indicatorDeg s.1 := fun h =>
              hss (Subtype.ext (indicatorDeg_inj h).symm)
            simp [hne, hss]
        unfold invFunQ
        simp only [heval, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [prod_X_eq_monomial, ← hd_eq, hmkQ_smul]
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      · push Not at hind
        rcases hind with ⟨u, hu, v, hv, hadj⟩
        have hmemI : MvPolynomial.monomial d c ∈ I := by
          have h1 : MvPolynomial.monomial d (1 : K) ∈ I :=
            monomial_mem_sr_of_adj G d hu hv hadj
          have hceq : MvPolynomial.monomial d c =
              MvPolynomial.C c * MvPolynomial.monomial d (1 : K) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hceq]
          exact Ideal.mul_mem_left I _ h1
        have hmk0 : Ideal.Quotient.mk I (MvPolynomial.monomial d c) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hmemI
        rw [hI_zero _ hmemI, hmk0]
        simp [invFunQ]
    · push Not at hle1
      rcases hle1 with ⟨v, hv⟩
      have hmemI : MvPolynomial.monomial d c ∈ I := by
        have h1 : MvPolynomial.monomial d (1 : K) ∈ I :=
          monomial_mem_sr_of_ge_two G d v (by omega)
        have hceq : MvPolynomial.monomial d c =
            MvPolynomial.C c * MvPolynomial.monomial d (1 : K) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hceq]
        exact Ideal.mul_mem_left I _ h1
      have hmk0 : Ideal.Quotient.mk I (MvPolynomial.monomial d c) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hmemI
      rw [hI_zero _ hmemI, hmk0]
      simp [invFunQ]
  have hleft : ∀ q : MvPolynomial V K ⧸ I, invFunQ (toFunQ q) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
      change invFunQ (toFunQ (Ideal.Quotient.mk I p)) = Ideal.Quotient.mk I p
      induction p using MvPolynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [htoFunQ_mk, map_add evalLin]
        have hinv_add : ∀ f g : IndepSets G → K, invFunQ (f + g) = invFunQ f + invFunQ g := by
          intro f g
          simp [invFunQ, add_smul, Finset.sum_add_distrib]
        rw [hinv_add, ← htoFunQ_mk p₁, ← htoFunQ_mk p₂, ih₁, ih₂, ← map_add]
      | monomial d c =>
        exact hleft_mon d c
  let e : (MvPolynomial V K ⧸ I) ≃ₗ[K] (IndepSets G → K) :=
    { toFun := toFunQ
      map_add' := fun x y => by
        induction x using Quotient.inductionOn with
        | h a =>
          induction y using Quotient.inductionOn with
          | h b =>
            change evalLin (a + b) = evalLin a + evalLin b
            exact map_add evalLin a b
      map_smul' := fun c x => by
        induction x using Quotient.inductionOn with
        | h a =>
          change toFunQ (c • Ideal.Quotient.mk I a) = c • toFunQ (Ideal.Quotient.mk I a)
          rw [hmkQ_smul, htoFunQ_mk, htoFunQ_mk, map_smul]
      invFun := invFunQ
      left_inv := hleft
      right_inv := hright }
  refine ⟨⟨e⟩, ?_⟩
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma part3 (n : ℕ) (K : Type) [Field K] :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ stanleyReisnerIdeal (⊥ : SimpleGraph (Fin n)) K) =
      2 ^ n := by
  have h2 := (part2 (Fin n) K (⊥ : SimpleGraph (Fin n))).2
  rw [h2]
  have e : IndepSets (⊥ : SimpleGraph (Fin n)) ≃ Finset (Fin n) :=
    { toFun := Subtype.val
      invFun := fun s => ⟨s, fun _ _ _ _ h => h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  convert (Fintype.card_congr e).trans (by rw [Fintype.card_finset, Fintype.card_fin])

private lemma part4 :
    (∀ n p : ℕ, 0 < n → Nat.Prime p → (p - 1) ∣ n → p ∣ vscDenom n) ∧
    (∀ k : ℕ, 2 ≤ k → OMA.S_mo_310845.primorial (k + 1) ∣ vscDenom (Nat.factorial k)) := by
  constructor
  · intro n p hn hp hdvd
    unfold vscDenom
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : p - 1 ≤ n := Nat.le_of_dvd hn hdvd
    exact ⟨by omega, hp, hdvd⟩
  · intro k hk
    unfold OMA.S_mo_310845.primorial vscDenom
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨hlt, hprime⟩
    have hp1_pos : 0 < p - 1 := by
      have := hprime.two_le
      omega
    have hp1_le : p - 1 ≤ k := by omega
    have hfact_pos : 0 < Nat.factorial k := Nat.factorial_pos k
    have hdvd : (p - 1) ∣ Nat.factorial k := Nat.dvd_factorial hp1_pos hp1_le
    have hle_fact : p - 1 ≤ Nat.factorial k := Nat.le_of_dvd hfact_pos hdvd
    exact ⟨by omega, hprime, hdvd⟩

theorem OMA.solution : type_of% @OMA.S_mo_310845.main :=
  ⟨part1, part2, part3, part4⟩
