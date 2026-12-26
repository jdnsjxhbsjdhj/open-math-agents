import OMAStatements.S_mo_244110

open OMA.S_mo_244110

private theorem splitInvolution (R X : Type) [CommRing R] [AddCommGroup X]
    [Module R X] (σ : X →ₗ[R] X) (hu : IsUnit (2 : R))
    (hs : σ.comp σ = LinearMap.id) (x : X) :
    ∃! p : X × X, x = p.1 + p.2 ∧ σ p.1 = p.1 ∧ σ p.2 = -p.2 := by
  obtain ⟨u, hu⟩ := hu
  let a : R := ↑u⁻¹
  have ha : a * (2 : R) = 1 := by
    rw [← hu]
    exact u.inv_mul
  have half (z : X) : a • (z + z) = z := by
    rw [← two_smul R z, smul_smul, ha, one_smul]
  have invol (z : X) : σ (σ z) = z := DFunLike.congr_fun hs z
  refine ⟨(a • (x + σ x), a • (x - σ x)), ⟨?_, ?_, ?_⟩, ?_⟩
  · change x = a • (x + σ x) + a • (x - σ x)
    rw [← smul_add, show x + σ x + (x - σ x) = x + x by abel, half]
  · change σ (a • (x + σ x)) = a • (x + σ x)
    rw [map_smul, map_add, invol, add_comm (σ x) x]
  · change σ (a • (x - σ x)) = -(a • (x - σ x))
    rw [map_smul, map_sub, invol, ← smul_neg, neg_sub]
  · rintro ⟨p, q⟩ ⟨he, hp, hq⟩
    change x = p + q at he
    change σ p = p at hp
    change σ q = -q at hq
    apply Prod.ext
    · change p = a • (x + σ x)
      rw [he, map_add, hp, hq,
        show p + q + (p + -q) = p + p by abel, half]
    · change q = a • (x - σ x)
      rw [he, map_add, hp, hq,
        show p + q - (p + -q) = q + q by abel, half]

theorem OMA.solution : type_of% @OMA.S_mo_244110.main := by
  classical
  refine ⟨⟨by decide, by decide, by decide⟩, splitInvolution, ?_⟩
  intro F X _ _ _ _ σ h2 hs
  let P := LinearMap.ker (σ - LinearMap.id)
  let N := LinearMap.ker (σ + LinearMap.id)
  have pmem (x : X) : x ∈ P ↔ σ x = x := by
    change σ x - x = 0 ↔ σ x = x
    exact sub_eq_zero
  have nmem (x : X) : x ∈ N ↔ σ x = -x := by
    change σ x + x = 0 ↔ σ x = -x
    exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h, neg_add_cancel]⟩
  have decomp := splitInvolution F X σ (isUnit_iff_ne_zero.mpr h2) hs
  have hsup : P ⊔ N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨p,q⟩, ⟨he,hp,hq⟩, _⟩ := decomp x
    exact Submodule.mem_sup.mpr ⟨p, (pmem p).mpr hp, q, (nmem q).mpr hq, he.symm⟩
  have hinf : P ⊓ N = ⊥ := by
    apply bot_unique
    intro x hx
    have hp := (pmem x).mp hx.1
    have hn := (nmem x).mp hx.2
    have he : x = -x := hp.symm.trans hn
    have hxx : x + x = 0 := by
      calc
        x + x = -x + x := congrArg (fun y => y + x) he
        _ = 0 := neg_add_cancel x
    have hz : (2 : F) • x = 0 := (two_smul F x).trans hxx
    simpa only [Submodule.mem_bot] using (smul_eq_zero.mp hz).resolve_left h2
  change Module.finrank F P + Module.finrank F N = Module.finrank F X
  have h := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at h
  exact h.symm
