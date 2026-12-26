import OMAStatements.S_mo_195744

namespace OMA.Proof_mo_195744

private lemma coherent_of_noetherian (S : Type*) [CommRing S] [IsNoetherianRing S] :
    OMA.S_mo_195744.IsCoherentMod S S := by
  refine ⟨inferInstance, ?_⟩
  intro N _
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
  let e := s.equivFin
  let g : (Fin s.card → S) →ₗ[S] S :=
    { toFun := fun v => ∑ i : Fin s.card, v i * (e.symm i).val
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hmem : ∀ v : Fin s.card → S, g v ∈ N := by
    intro v
    change ∑ i : Fin s.card, v i * (e.symm i).val ∈ N
    apply Submodule.sum_mem
    intro i _
    have hi : (e.symm i).val ∈ N := by
      rw [← hs]
      exact Submodule.subset_span (e.symm i).property
    exact N.smul_mem (v i) hi
  let f : (Fin s.card → S) →ₗ[S] N :=
    { toFun := fun v => ⟨g v, hmem v⟩
      map_add' := fun v w => by ext; exact g.map_add v w
      map_smul' := fun r v => by ext; exact g.map_smul r v }
  refine ⟨s.card, f, ?_, IsNoetherian.noetherian _⟩
  intro y
  have hy : y.val ∈ Submodule.span S (s : Set S) := by rw [hs]; exact y.property
  rw [Submodule.mem_span_finset] at hy
  obtain ⟨c, _, hc⟩ := hy
  refine ⟨fun i => c (e.symm i).val, ?_⟩
  ext
  change ∑ i : Fin s.card, c (e.symm i).val * (e.symm i).val = y.val
  rw [← hc]
  exact (Fintype.sum_equiv e.symm (fun i => c (e.symm i).val * (e.symm i).val)
    (fun x : s => c x.val * x.val) (fun _ => rfl)).trans
    (Finset.sum_coe_sort s (fun x => c x * x))

end OMA.Proof_mo_195744

theorem OMA.solution : type_of% @OMA.S_mo_195744.main := by
  intro R _
  classical
  refine ⟨?_, ?_⟩
  · intro hNoeth
    haveI := hNoeth
    refine ⟨OMA.Proof_mo_195744.coherent_of_noetherian R,
            OMA.Proof_mo_195744.coherent_of_noetherian (Polynomial R), ?_⟩
    intro n
    exact OMA.Proof_mo_195744.coherent_of_noetherian (MvPolynomial (Fin n) R)
  · intro hcoh
    refine ⟨inferInstance, ?_⟩
    intro I hI
    obtain ⟨s, hs⟩ := hI
    let e := s.equivFin
    let n := s.card
    let a : Fin n → R := fun i => (e.symm i).val
    let gI : (Fin n → R) →ₗ[R] R :=
      { toFun := fun v => ∑ i : Fin n, v i * a i
        map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
    have hgI_mem : ∀ v, gI v ∈ I := by
      intro v
      change ∑ i : Fin n, v i * a i ∈ I
      apply Submodule.sum_mem
      intro i _
      exact I.smul_mem (v i) (by rw [← hs]; exact Submodule.subset_span (e.symm i).property)
    let fI : (Fin n → R) →ₗ[R] I :=
      { toFun := fun v => ⟨gI v, hgI_mem v⟩
        map_add' := fun v w => by ext; exact gI.map_add v w
        map_smul' := fun r v => by ext; exact gI.map_smul r v }
    have hfI_surj : Function.Surjective fI := by
      intro y
      have hy : y.val ∈ Submodule.span R (s : Set R) := by rw [hs]; exact y.property
      rw [Submodule.mem_span_finset] at hy
      obtain ⟨c, _, hc⟩ := hy
      refine ⟨fun i => c (e.symm i).val, ?_⟩
      ext
      change ∑ i : Fin n, c (e.symm i).val * (e.symm i).val = y.val
      rw [← hc]
      exact (Fintype.sum_equiv e.symm (fun i => c (e.symm i).val * (e.symm i).val)
        (fun x : s => c x.val * x.val) (fun _ => rfl)).trans
        (Finset.sum_coe_sort s (fun x => c x * x))
    let J : Submodule (Polynomial R) (Polynomial R) :=
      Submodule.span (Polynomial R) (Polynomial.C '' (s : Set R))
    have hJ_fg : J.FG := ⟨s.image Polynomial.C, by simp [J]⟩
    obtain ⟨m, fJ, hfJ_surj, hfJ_ker_fg⟩ := hcoh.2 J hJ_fg
    have hCa_mem : ∀ i : Fin n, Polynomial.C (a i) ∈ J := by
      intro i
      exact Submodule.subset_span ⟨a i, (e.symm i).property, rfl⟩
    choose u hu using fun i : Fin n => hfJ_surj ⟨Polynomial.C (a i), hCa_mem i⟩
    have hfJ_repr : ∀ j : Fin m, ∃ p : Fin n → Polynomial R,
        (fJ (Pi.single j 1)).val = ∑ i : Fin n, p i * Polynomial.C (a i) := by
      intro j
      have hmem : (fJ (Pi.single j 1)).val ∈ Submodule.span (Polynomial R)
          ((s.image Polynomial.C : Finset (Polynomial R)) : Set (Polynomial R)) := by
        simpa [J] using (fJ (Pi.single j 1)).property
      rw [Submodule.mem_span_finset] at hmem
      obtain ⟨c, _, hc⟩ := hmem
      refine ⟨fun i => c (Polynomial.C (a i)), ?_⟩
      rw [← hc]
      symm
      rw [Finset.sum_image (by intro x _ y _ hxy; exact Polynomial.C_injective hxy)]
      exact (Fintype.sum_equiv e.symm (fun i => c (Polynomial.C (e.symm i).val) * Polynomial.C (e.symm i).val)
        (fun x : s => c (Polynomial.C x.val) * Polynomial.C x.val) (fun _ => rfl)).trans
        (Finset.sum_coe_sort s (fun x => c (Polynomial.C x) * Polynomial.C x))
    choose p hp using hfJ_repr
    obtain ⟨t, ht⟩ := hfJ_ker_fg
    let genSet : Finset (Fin n → R) :=
      (t.image fun w i => (∑ j : Fin m, w j * p j i).coeff 0) ∪
      (Finset.univ.image fun k : Fin n => fun i =>
        ((if i = k then (1 : Polynomial R) else 0) -
         ∑ j : Fin m, u k j * p j i).coeff 0)
    have hker_mem : ∀ k : Fin n,
        (fun i => ((if i = k then (1 : Polynomial R) else 0) -
          ∑ j : Fin m, u k j * p j i).coeff 0) ∈ LinearMap.ker fI := by
      intro k
      rw [LinearMap.mem_ker]
      ext
      change ∑ i : Fin n, ((if i = k then (1 : Polynomial R) else 0) -
        ∑ j : Fin m, u k j * p j i).coeff 0 * a i = 0
      have hpoly : ∑ i : Fin n, ((if i = k then (1 : Polynomial R) else 0) -
          ∑ j : Fin m, u k j * p j i) * Polynomial.C (a i) = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        have h1 : ∑ i : Fin n, (if i = k then (1 : Polynomial R) else 0) * Polynomial.C (a i) =
            Polynomial.C (a k) := by
          simp
        rw [h1, Finset.sum_comm]
        have h2 : ∑ j : Fin m, ∑ i : Fin n, u k j * p j i * Polynomial.C (a i) =
            ∑ j : Fin m, u k j * (fJ (Pi.single j 1)).val := by
          congr 1; ext j
          rw [hp j, Finset.mul_sum]
          congr 1; ext i; ring
        rw [h2]
        have h3 : ∑ j : Fin m, u k j * (fJ (Pi.single j 1)).val = (fJ (u k)).val := by
          have : u k = ∑ j : Fin m, u k j • Pi.single j 1 := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [this, map_sum]
          simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, smul_eq_mul]
        rw [h3, hu k, sub_self]
      have h0 := congrArg (fun q : Polynomial R => q.coeff 0) hpoly
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
                 Polynomial.coeff_mul_C] at h0
      exact h0
    have hgen_sub : (genSet : Set (Fin n → R)) ⊆ LinearMap.ker fI := by
      intro v hv
      have hmem := Finset.mem_coe.mp hv
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h1
        have hw_ker : w ∈ LinearMap.ker fJ := by rw [← ht]; exact Submodule.subset_span hw
        rw [LinearMap.mem_ker] at hw_ker
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext
        change ∑ i : Fin n, (∑ j : Fin m, w j * p j i).coeff 0 * a i = 0
        have hpoly : ∑ i : Fin n, (∑ j : Fin m, w j * p j i) * Polynomial.C (a i) = 0 := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          have h2' : ∑ j : Fin m, ∑ i : Fin n, w j * p j i * Polynomial.C (a i) =
              ∑ j : Fin m, w j * (fJ (Pi.single j 1)).val := by
            congr 1; ext j
            rw [hp j, Finset.mul_sum]
            congr 1; ext i; ring
          rw [h2']
          have h3 : ∑ j : Fin m, w j * (fJ (Pi.single j 1)).val = (fJ w).val := by
            have : w = ∑ j : Fin m, w j • Pi.single j 1 := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [this, map_sum]
            simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, smul_eq_mul]
          rw [h3, hw_ker]; rfl
        have h0 := congrArg (fun q : Polynomial R => q.coeff 0) hpoly
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
                   Polynomial.coeff_mul_C] at h0
        simpa [Polynomial.finsetSum_coeff] using h0
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        exact hker_mem k
    have hgen_span : Submodule.span R (genSet : Set (Fin n → R)) = LinearMap.ker fI := by
      apply le_antisymm
      · exact Submodule.span_le.mpr hgen_sub
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have hv_val : ∑ i : Fin n, v i * a i = 0 := congrArg Subtype.val hv
        let w : Fin m → Polynomial R := fun j => ∑ k : Fin n, Polynomial.C (v k) * u k j
        have hw_ker : w ∈ LinearMap.ker fJ := by
          rw [LinearMap.mem_ker]
          ext
          have hw_eq : w = ∑ k : Fin n, Polynomial.C (v k) • u k := by
            ext j; simp [w, Finset.sum_apply]
          rw [hw_eq, map_sum]
          simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, smul_eq_mul, hu]
          simp only [← map_mul, ← map_sum, hv_val, map_zero]
          rfl
        have hw_span : w ∈ Submodule.span (Polynomial R) (t : Set (Fin m → Polynomial R)) := by
          rw [ht]; exact hw_ker
        let proj : (Fin m → Polynomial R) →ₗ[R] (Fin n → R) :=
          { toFun := fun q i => (∑ j : Fin m, q j * p j i).coeff 0
            map_add' := fun q₁ q₂ => by ext i; simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r q => by
              ext i
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                         Polynomial.smul_eq_C_mul, mul_assoc, ← Finset.mul_sum,
                         Polynomial.coeff_C_mul] }
        have hproj_mem : proj w ∈ Submodule.span R (genSet : Set (Fin n → R)) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
          · intro x hx
            exact Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro r x _ hx
            have hmul : proj (r • x) = r.coeff 0 • proj x := by
              ext i
              change (∑ j : Fin m, (r * x j) * p j i).coeff 0 =
                r.coeff 0 * (∑ j : Fin m, x j * p j i).coeff 0
              have hfac : ∑ j : Fin m, (r * x j) * p j i = r * ∑ j : Fin m, x j * p j i := by
                rw [Finset.mul_sum]; congr 1; ext j; ring
              rw [hfac, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero,
                  Finset.sum_singleton]
            rw [hmul]
            exact Submodule.smul_mem _ _ hx
        have hv_eq : v = proj w + ∑ k : Fin n, v k • (fun i =>
            ((if i = k then (1 : Polynomial R) else 0) -
             ∑ j : Fin m, u k j * p j i).coeff 0) := by
          ext i
          simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
                     Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
          have h1 : ∑ j : Fin m, (∑ k : Fin n, Polynomial.C (v k) * u k j) * p j i =
              ∑ k : Fin n, Polynomial.C (v k) * (∑ j : Fin m, u k j * p j i) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1; ext k
            rw [Finset.mul_sum]; congr 1; ext j; ring
          rw [h1]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
                     Polynomial.coeff_sub]
          have h2 : ∑ k : Fin n, v k * (if i = k then (1 : Polynomial R) else 0).coeff 0 = v i := by
            have : ∀ k : Fin n, (if i = k then (1 : Polynomial R) else 0).coeff 0 =
                if i = k then 1 else 0 := fun k => by split_ifs <;> simp
            simp [this]
          simp only [mul_sub, Finset.sum_sub_distrib, h2]
          ring
        rw [hv_eq]
        apply Submodule.add_mem _ hproj_mem
        apply Submodule.sum_mem
        intro k _
        apply Submodule.smul_mem
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    exact ⟨n, fI, hfI_surj, ⟨genSet, hgen_span⟩⟩
