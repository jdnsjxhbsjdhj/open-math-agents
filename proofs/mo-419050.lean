import OMAStatements.S_mo_419050

open Module OMA.S_mo_419050

private theorem equations {R D E I J S : Type}
    [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E) (u : I → S) :
    cuts a b d u ↔ d.range ≤ (b.constr R u).ker := by
  rw [LinearMap.range_le_ker_iff]
  constructor
  · intro h
    apply a.ext
    intro k
    simpa only [LinearMap.comp_apply, Basis.constr_apply_fintype,
      Algebra.smul_def, LinearMap.zero_apply] using h k
  · intro h k
    have he := LinearMap.congr_fun h (a k)
    simpa only [LinearMap.comp_apply, Basis.constr_apply_fintype,
      Algebra.smul_def, LinearMap.zero_apply] using he

private theorem vanish {R D E I J S : Type}
    [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E)
    (q : (E ⧸ d.range) →ₗ[R] S) : cuts a b d (coords b d.range q) := by
  apply (equations a b d _).mpr
  have h : b.constr R (coords b d.range q) = q.comp d.range.mkQ :=
    b.constr_eq R (fun _ => rfl)
  rw [h]
  intro x hx
  change q (Submodule.Quotient.mk x) = 0
  rw [(Submodule.Quotient.mk_eq_zero d.range).mpr hx, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    constructor
    · intro h
      let q := d.range.liftQ (b.constr R u) ((equations a b d u).mp h)
      have hq : coords b d.range q = u := by
        funext i
        change (b.constr R u) (b i) = u i
        exact b.constr_basis R u i
      refine ⟨q, ⟨by rw [hq, hj], hq⟩, ?_⟩
      rintro p ⟨_, hp⟩
      have eq : p.comp d.range.mkQ = q.comp d.range.mkQ :=
        b.ext (fun i => congrFun (hp.trans hq.symm) i)
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := d.range.mkQ_surjective x
      exact LinearMap.congr_fun eq y
    · rintro ⟨q, ⟨_, rfl⟩, _⟩
      exact vanish a b d q
  · intro T _ _ f q
    exact ⟨rfl, vanish a b d (f.toLinearMap.comp q)⟩
  · intro q k v hv
    exact ⟨hv, rfl, vanish a b d (v • q)⟩
