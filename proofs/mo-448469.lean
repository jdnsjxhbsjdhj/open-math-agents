import OMAStatements.S_mo_448469

open OMA.S_mo_448469 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_448469.main := by
  intro k _ _ A _ _ hdim
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: every 2-dim commutative k-algebra over alg-closed k is k x k or k[X]/(X^2)
    haveI : Nontrivial A := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : Module.finrank k A = 0 := Module.finrank_zero_of_subsingleton
      omega
    have hnot_surj : ¬ Function.Surjective (algebraMap k A) := by
      intro hsurj
      have h1 : Module.finrank k A = 1 := by
        let e : k ≃ₗ[k] A := LinearEquiv.ofBijective (Algebra.linearMap k A)
          ⟨(algebraMap k A).injective, hsurj⟩
        rw [← e.finrank_eq, Module.finrank_self]
      omega
    obtain ⟨a, ha⟩ : ∃ a : A, a ∉ Set.range (algebraMap k A) := by
      by_contra h
      push_neg at h
      exact hnot_surj h
    have hli : LinearIndependent k ![1, a] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Algebra.smul_def, mul_one] at hg
      by_cases hg1 : g 1 = 0
      · simp only [hg1, map_zero, zero_mul, add_zero] at hg
        have hg0 : g 0 = 0 := (algebraMap k A).injective (by simpa using hg)
        intro i; fin_cases i <;> assumption
      · exfalso
        apply ha
        refine ⟨-(g 0 / g 1), ?_⟩
        have hmul : algebraMap k A (g 1) * a = algebraMap k A (-g 0) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right hg
        have hinv : algebraMap k A (g 1)⁻¹ * algebraMap k A (g 1) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hg1, map_one]
        calc
          algebraMap k A (-(g 0 / g 1))
              = algebraMap k A (g 1)⁻¹ * algebraMap k A (-g 0) := by
                  rw [← map_mul]; congr 1; field_simp
          _ = algebraMap k A (g 1)⁻¹ * (algebraMap k A (g 1) * a) := by rw [← hmul]
          _ = a := by rw [← mul_assoc, hinv, one_mul]
    haveI : FiniteDimensional k A := Module.finite_of_finrank_pos (by omega)
    let b : Module.Basis (Fin 2) k A := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    let c0 : k := b.repr (a ^ 2) 0
    let c1 : k := b.repr (a ^ 2) 1
    have ha2 : a ^ 2 = algebraMap k A c0 + algebraMap k A c1 * a := by
      have h := (b.sum_repr (a ^ 2)).symm
      simp only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Algebra.smul_def, mul_one] at h
      exact h
    let f : k[X] := X ^ 2 - C c1 * X - C c0
    have h_lin : (C c1 * X : k[X]).degree < (2 : WithBot ℕ) := by
      calc
        (C c1 * X : k[X]).degree ≤ (C c1 : k[X]).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
        _ < 2 := by decide
    have h_lt_X2 : (C c1 * X : k[X]).degree < (X ^ 2 : k[X]).degree := by
      rw [degree_X_pow]; exact h_lin
    have hf_monic : f.Monic := by
      have h1 : (X ^ 2 - C c1 * X : k[X]).Monic :=
        (monic_X_pow 2).sub_of_left h_lt_X2
      have h1_deg : (X ^ 2 - C c1 * X : k[X]).degree = (2 : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt h_lt_X2, degree_X_pow]; rfl
      exact h1.sub_of_left (by
        rw [h1_deg]
        exact lt_of_le_of_lt degree_C_le (by decide))
    have hf_deg : f.natDegree = 2 := by
      have hlt : (C c1 * X + C c0 : k[X]).degree < (X ^ 2 : k[X]).degree := by
        rw [degree_X_pow]
        exact lt_of_le_of_lt (degree_add_le _ _)
          (max_lt h_lin (lt_of_le_of_lt degree_C_le (by norm_num)))
      have heq : f = X ^ 2 - (C c1 * X + C c0) := by dsimp [f]; ring
      rw [heq, natDegree_eq_of_degree_eq_some (by
        rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow])]
    have hf_eval : Polynomial.aeval a f = 0 := by
      simp only [f, map_sub, map_pow, map_mul, aeval_X, aeval_C, ha2]
      ring
    -- Factor f over algebraically closed k
    obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree hf_monic.ne_zero, hf_deg]; decide)
    have hdvd1 : X - C r1 ∣ f := dvd_iff_isRoot.mpr hr1
    rcases hdvd1 with ⟨g, hg⟩
    have hg_monic : g.Monic := by
      have hf' : ((X - C r1) * g).Monic := by rwa [← hg]
      exact Monic.of_mul_monic_left (monic_X_sub_C r1) hf'
    have hg_deg : g.natDegree = 1 := by
      have := congrArg natDegree hg
      rw [hf_deg, natDegree_mul (monic_X_sub_C r1).ne_zero hg_monic.ne_zero, natDegree_X_sub_C] at this
      omega
    obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_root g (by rw [degree_eq_natDegree hg_monic.ne_zero, hg_deg]; decide)
    have hdvd2 : X - C r2 ∣ g := dvd_iff_isRoot.mpr hr2
    rcases hdvd2 with ⟨q, hq⟩
    have hq_monic : q.Monic := by
      have hg' : ((X - C r2) * q).Monic := by rwa [← hq]
      exact Monic.of_mul_monic_left (monic_X_sub_C r2) hg'
    have hq_deg : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [hg_deg, natDegree_mul (monic_X_sub_C r2).ne_zero hq_monic.ne_zero, natDegree_X_sub_C] at this
      omega
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_monic hq_deg
    have hf_fac : f = (X - C r1) * (X - C r2) := by rw [hg, hq, hq1, mul_one]
    -- Show A is isomorphic to k[X] / (f)
    let ev : k[X] →ₐ[k] A := Polynomial.aeval a
    have hspan_le : Ideal.span {f} ≤ RingHom.ker ev.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hf_eval
    let quotMap : (k[X] ⧸ Ideal.span {f}) →ₐ[k] A := Ideal.Quotient.liftₐ (Ideal.span {f}) ev (fun x hx => hspan_le hx)
    have hquot_surj : Function.Surjective quotMap := by
      intro x
      have hx := (b.sum_repr x).symm
      simp only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Algebra.smul_def, mul_one] at hx
      refine ⟨Ideal.Quotient.mk _ (C (b.repr x 0) + C (b.repr x 1) * X), ?_⟩
      change ev (C (b.repr x 0) + C (b.repr x 1) * X) = x
      simp only [ev, map_add, map_mul, aeval_C, aeval_X]
      exact hx.symm
    have hquot_dim : Module.finrank k (k[X] ⧸ Ideal.span {f}) = 2 := by
      let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
      change Module.finrank k (AdjoinRoot f) = 2
      rw [pb.finrank]
      simpa [pb] using hf_deg
    haveI : FiniteDimensional k (k[X] ⧸ Ideal.span {f}) :=
      Module.finite_of_finrank_pos (by omega)
    have hquot_bij : Function.Bijective quotMap := by
      have hinj : Function.Injective quotMap.toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := quotMap.toLinearMap) (by rw [hquot_dim, hdim])).mpr hquot_surj
      exact ⟨hinj, hquot_surj⟩
    let isoA : (k[X] ⧸ Ideal.span {f}) ≃ₐ[k] A := AlgEquiv.ofBijective quotMap hquot_bij
    by_cases hrr : r1 = r2
    · -- Local case: r1 = r2 -> k[X] / (X^2)
      right
      subst hrr
      have hfsq : f = (X - C r1) ^ 2 := by rw [hf_fac, sq]
      let shift : k[X] →ₐ[k] k[X] := Polynomial.aeval (X + C r1)
      let unshift : k[X] →ₐ[k] k[X] := Polynomial.aeval (X - C r1)
      let fwd : (k[X] ⧸ Ideal.span {f}) →ₐ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) :=
        Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp shift) (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          rcases hx with ⟨t, rfl⟩
          change Ideal.Quotient.mk _ (shift (f * t)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine ⟨shift t, ?_⟩
          rw [map_mul, hfsq]
          simp [shift, map_pow, map_sub, aeval_X, aeval_C])
      let bwd : (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) →ₐ[k] (k[X] ⧸ Ideal.span {f}) :=
        Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp unshift) (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          rcases hx with ⟨t, rfl⟩
          change Ideal.Quotient.mk _ (unshift (X ^ 2 * t)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine ⟨unshift t, ?_⟩
          rw [map_mul, hfsq]
          simp [unshift, map_pow, aeval_X])
      let iso2 : (k[X] ⧸ Ideal.span {f}) ≃ₐ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) :=
        AlgEquiv.ofAlgHom fwd bwd
          (by
            apply AlgHom.ext; intro x
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ (shift (unshift p)) = Ideal.Quotient.mk _ p
            congr 1
            have : shift.comp unshift = AlgHom.id k k[X] := by
              apply Polynomial.algHom_ext
              simp [shift, unshift]
            exact AlgHom.ext_iff.mp this p)
          (by
            apply AlgHom.ext; intro x
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ (unshift (shift p)) = Ideal.Quotient.mk _ p
            congr 1
            have : unshift.comp shift = AlgHom.id k k[X] := by
              apply Polynomial.algHom_ext
              simp [shift, unshift]
            exact AlgHom.ext_iff.mp this p)
      exact ⟨isoA.symm.trans iso2⟩
    · -- Split case: r1 != r2 -> k x k
      left
      let pairMap : k[X] →ₐ[k] (k × k) := AlgHom.prod (Polynomial.aeval r1) (Polynomial.aeval r2)
      let fwd : (k[X] ⧸ Ideal.span {f}) →ₐ[k] (k × k) :=
        Ideal.Quotient.liftₐ _ pairMap (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          rcases hx with ⟨t, rfl⟩
          change pairMap (f * t) = 0
          rw [map_mul, hf_fac]
          ext <;> simp [pairMap])
      have hfwd_surj : Function.Surjective fwd := by
        intro ⟨u, v⟩
        let d := r1 - r2
        have hd : d ≠ 0 := sub_ne_zero.mpr hrr
        let p : k[X] := C (u / d) * (X - C r2) - C (v / d) * (X - C r1)
        refine ⟨Ideal.Quotient.mk _ p, ?_⟩
        change (eval r1 p, eval r2 p) = (u, v)
        ext
        · simp [p]; field_simp [hd]; ring
        · simp [p]; field_simp [hd]; ring
      have hprod_dim : Module.finrank k (k × k) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      haveI : FiniteDimensional k (k[X] ⧸ Ideal.span {f}) :=
        Module.finite_of_finrank_pos (by omega)
      have hfwd_bij : Function.Bijective fwd := by
        have hinj : Function.Injective fwd.toLinearMap :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := fwd.toLinearMap) (by rw [hquot_dim, hprod_dim])).mpr hfwd_surj
        exact ⟨hinj, hfwd_surj⟩
      let iso2 : (k[X] ⧸ Ideal.span {f}) ≃ₐ[k] (k × k) := AlgEquiv.ofBijective fwd hfwd_bij
      exact ⟨isoA.symm.trans iso2⟩
  · -- Part 2: k[X] / (X^2) is a local ring
    haveI : Nontrivial (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      change Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (1 : k[X]) = 0 at h
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
      rcases h with ⟨q, hq⟩
      have h0 := congrArg (fun p : k[X] => p.coeff 0) hq
      simp [sq] at h0
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_cases h0 : p.coeff 0 = 0
    · right
      have hp_dvd : (X : k[X]) ∣ p := by
        rw [Polynomial.X_dvd_iff]; exact h0
      rcases hp_dvd with ⟨q, rfl⟩
      have hnil : (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨q ^ 2, ?_⟩; ring
      have hinv : (1 - Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) *
          (1 + Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) = 1 := by
        have : (1 - Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) *
            (1 + Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) =
            1 - (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (X * q)) ^ 2 := by ring
        rw [this, hnil, sub_zero]
      exact ⟨⟨_, _, hinv, by rw [mul_comm, hinv]⟩, rfl⟩
    · left
      let c := p.coeff 0
      let r : k[X] := p - C c
      have hr0 : r.coeff 0 = 0 := by simp [r, c]
      have hr_dvd : (X : k[X]) ∣ r := by rw [Polynomial.X_dvd_iff]; exact hr0
      rcases hr_dvd with ⟨q, hq⟩
      let xbar := Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) p
      let ybar := Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C c⁻¹ - C (c⁻¹ ^ 2) * r)
      have hr2 : (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) r) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hq]
        refine ⟨q ^ 2, ?_⟩; ring
      have hp_eq : p = C c + r := by dsimp [r]; ring
      have hmul : xbar * ybar = 1 := by
        change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (C c⁻¹ - C (c⁻¹ ^ 2) * r) = 1
        rw [hp_eq]
        simp only [map_add, map_sub, map_mul]
        have hc1 : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C c) *
            Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
        have hc2 : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C c) *
            Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C (c⁻¹ ^ 2)) =
            Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) (C c⁻¹) := by
          rw [← map_mul, ← map_mul]; congr 2; field_simp [h0]
        calc
          (Ideal.Quotient.mk _ (C c) + Ideal.Quotient.mk _ r) *
              (Ideal.Quotient.mk _ (C c⁻¹) - Ideal.Quotient.mk _ (C (c⁻¹ ^ 2)) * Ideal.Quotient.mk _ r)
              = Ideal.Quotient.mk _ (C c) * Ideal.Quotient.mk _ (C c⁻¹)
                + (Ideal.Quotient.mk _ (C c⁻¹) -
                    Ideal.Quotient.mk _ (C c) * Ideal.Quotient.mk _ (C (c⁻¹ ^ 2))) *
                  Ideal.Quotient.mk _ r
                - Ideal.Quotient.mk _ (C (c⁻¹ ^ 2)) * (Ideal.Quotient.mk _ r) ^ 2 := by ring
          _ = 1 + 0 - 0 := by rw [hc1, hc2, sub_self, zero_mul, hr2, mul_zero]
          _ = 1 := by ring
      exact ⟨⟨_, _, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  · -- Part 3: k x k is not a local ring
    intro hloc
    have h := hloc.isUnit_or_isUnit_one_sub_self ((1 : k), (0 : k))
    rcases h with h1 | h2
    · have : IsUnit (0 : k) := h1.map (RingHom.snd k k)
      exact not_isUnit_zero this
    · have : IsUnit (0 : k) := by
        simpa using h2.map (RingHom.fst k k)
      exact not_isUnit_zero this
