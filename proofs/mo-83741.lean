import OMAStatements.S_mo_83741

open OMA.S_mo_83741

theorem OMA.solution : type_of% @OMA.S_mo_83741.main := by
  classical
  intro k R M _ _ _ _ _ _ _ _ _ ε hSquare β₁ β₂ q d hq hExact hMin₁ hMin₂
  have hc' (a : k) : ε (algebraMap k R a) = a := by simp
  have heps : Function.Surjective ε.toLinearMap := fun a => ⟨algebraMap k R a, hc' a⟩
  have hr := ε.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr heps, finrank_top,
    CommSemiring.finrank_self] at hr
  have hqd (x : Fin β₂ → R) : q (d x) = 0 := by
    rw [← LinearMap.mem_ker, ← hExact]
    exact LinearMap.mem_range_self d x
  have hkill (x : Fin β₂ → R) (hx : ∀ i, ε (x i) = 0) : d x = 0 := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_eq_zero fun i hi => ?_
    ext j
    change x i * d (fun l => if i = l then 1 else 0) j = 0
    exact hSquare _ _ (hx i) (hMin₁ _ (hqd _) j)
  let c : (Fin β₂ → k) →ₗ[k] (Fin β₂ → R) :=
    LinearMap.pi fun i => (Algebra.linearMap k R).comp (LinearMap.proj i)
  have hc (v : Fin β₂ → k) (i : Fin β₂) : ε (c v i) = v i := hc' _
  let f := (d.restrictScalars k).comp c
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    exact (hc v i).symm.trans (hMin₂ _ (LinearMap.mem_ker.mp hv) i)
  have hfr : LinearMap.range f = LinearMap.range (d.restrictScalars k) := by
    ext y
    constructor
    · exact fun ⟨v, h⟩ => ⟨c v, h⟩
    · rintro ⟨x, rfl⟩
      let v : Fin β₂ → k := fun i => ε (x i)
      refine ⟨v, ?_⟩
      have hz : d (x - c v) = 0 := hkill _ (fun i => by
        simp [hc, v])
      exact (sub_eq_zero.mp (by rwa [map_sub] at hz)).symm
  have hdim := LinearMap.finrank_range_of_inj hf
  rw [hfr, LinearMap.range_restrictScalars, hExact, ← LinearMap.ker_restrictScalars,
    Module.finrank_pi, Fintype.card_fin] at hdim
  have hsurj : Function.Surjective (q.restrictScalars k) := hq
  have hqrank := (q.restrictScalars k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim,
    Module.finrank_pi_fintype] at hqrank
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
    ← hr, Nat.mul_add, Nat.mul_one] at hqrank
  rw [Nat.mul_comm β₁ (Module.finrank k (LinearMap.ker ε.toLinearMap))] at hqrank
  omega
