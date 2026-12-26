import OMAStatements.S_mo_332941

open AddMonoidAlgebra

private theorem classify {R : Type*} [CommRing R] [IsDomain R]
    (u : (AddMonoidAlgebra R ℤ)ˣ) :
    ∃ (r : Rˣ) (n : ℤ), (u : AddMonoidAlgebra R ℤ) = single n (r : R) := by
  let f : AddMonoidAlgebra R ℤ := u
  let g : AddMonoidAlgebra R ℤ := u.inv
  have h : f * g = 1 := u.val_inv
  have hf : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hz
    rw [AddMonoidAlgebra.coeff_injective (hz.trans coeff_zero.symm), zero_mul] at h
    exact zero_ne_one h
  have hg : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hz
    rw [AddMonoidAlgebra.coeff_injective (hz.trans coeff_zero.symm), mul_zero] at h
    exact zero_ne_one h
  let a := f.coeff.support.min' hf
  let b := g.coeff.support.min' hg
  let c := f.coeff.support.max' hf
  let d := g.coeff.support.max' hg
  have ha : a ∈ f.coeff.support := Finset.min'_mem _ _
  have hb : b ∈ g.coeff.support := Finset.min'_mem _ _
  have hc : c ∈ f.coeff.support := Finset.max'_mem _ _
  have hd : d ∈ g.coeff.support := Finset.max'_mem _ _
  have hmin : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro i j hi hj he
    have hi' : a ≤ i := Finset.min'_le _ _ hi
    have hj' : b ≤ j := Finset.min'_le _ _ hj
    exact ⟨by omega, by omega⟩
  have hmax : UniqueAdd f.coeff.support g.coeff.support c d := by
    intro i j hi hj he
    have hi' : i ≤ c := Finset.le_max' _ _ hi
    have hj' : j ≤ d := Finset.le_max' _ _ hj
    exact ⟨by omega, by omega⟩
  have hsupport {i : ℤ} (hi : (f * g).coeff i ≠ 0) : i = 0 := by
    by_contra hn
    apply hi
    rw [h, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_eq_of_ne hn]
  have hlow : a + b = 0 := hsupport (by
    rw [coeff_mul_add_of_uniqueAdd hmin]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb))
  have hhigh : c + d = 0 := hsupport (by
    rw [coeff_mul_add_of_uniqueAdd hmax]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hc) (Finsupp.mem_support_iff.mp hd))
  have hac : a ≤ c := Finset.min'_le _ _ hc
  have hbd : b ≤ d := Finset.min'_le _ _ hd
  have heq : c = a := by omega
  have hab : f.coeff a * g.coeff b = 1 := by
    rw [← coeff_mul_add_of_uniqueAdd hmin, hlow, h, AddMonoidAlgebra.one_def,
      coeff_single, Finsupp.single_eq_same]
  refine ⟨⟨f.coeff a, g.coeff b, hab, (mul_comm _ _).trans hab⟩, a, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  ext i
  change f.coeff i = (Finsupp.single a (f.coeff a)) i
  by_cases hi : i = a
  · subst i
    rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hi]
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have h₁ : a ≤ i := Finset.min'_le _ _ hm
    have h₂ : i ≤ c := Finset.le_max' _ _ hm
    omega

private theorem normalized {R : Type*} [CommRing R] [IsDomain R]
    (u : (AddMonoidAlgebra R ℤ)ˣ)
    (h : (u : AddMonoidAlgebra R ℤ).coeff.sum (fun _ c => c) = 1) :
    ∃ n : ℤ, (u : AddMonoidAlgebra R ℤ) = single n (1 : R) := by
  obtain ⟨r, n, hn⟩ := classify u
  rw [hn] at h
  rw [coeff_single, Finsupp.sum_single_index (h := fun (_ : ℤ) (x : R) => x) rfl] at h
  exact ⟨n, hn.trans (congrArg (single n) h)⟩

private theorem exponent_inj {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℤ} (h : single m (1 : R) = single n (1 : R)) : m = n := by
  by_contra hn
  have hc := congrArg (fun f : AddMonoidAlgebra R ℤ => f.coeff m) h
  simpa [hn, Ne.symm hn] using hc

theorem OMA.solution : type_of% @OMA.S_mo_332941.main := by
  refine ⟨@classify, ?_, ?_⟩
  · intro R _ _ u h
    obtain ⟨n, hn⟩ := normalized u h
    exact ⟨n, hn, fun m hm => exponent_inj (hm.symm.trans hn)⟩
  · intro R S _ _ _ _ ι u h
    obtain ⟨n, hn⟩ := normalized u h
    let v : (AddMonoidAlgebra R ℤ)ˣ :=
      ⟨single n 1, single (-n) 1, by rw [single_mul_single, add_neg_cancel, mul_one]; rfl,
        by rw [single_mul_single, neg_add_cancel, mul_one]; rfl⟩
    have hm (m : ℤ) :
        AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp ι)
          (AddMonoidAlgebra.of S ℤ) (fun _ _ => Commute.all _ _)
          (single m (1 : R)) = single m (1 : S) := by
      rw [liftNCRingHom_single, map_one, one_mul, AddMonoidAlgebra.of_apply]
      rfl
    refine ⟨v, ⟨?_, (hm n).trans hn.symm⟩, ?_⟩
    · change (single n (1 : R)).coeff.sum _ = 1
      rw [coeff_single, Finsupp.sum_single_index (h := fun (_ : ℤ) (x : R) => x) rfl]
    ·
      intro w hw
      obtain ⟨m, hmw⟩ := normalized w hw.1
      have he := hw.2
      rw [hmw, hm, hn] at he
      apply Units.ext
      change (w : AddMonoidAlgebra R ℤ) = single n 1
      rw [← exponent_inj he]
      exact hmw
