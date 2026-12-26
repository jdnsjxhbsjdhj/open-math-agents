import OMAStatements.S_mo_371244

open CategoryTheory TensorProduct

namespace OMA.S_mo_371244

section retraction

variable {K L : Type} [Field K] [Field L] [Algebra K L] (ρ : L →ₗ[K] K)
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The retraction L ⊗ M → M induced by ρ. -/
noncomputable def ret (M : Type) [AddCommGroup M] [Module K M] : L ⊗[K] M →ₗ[K] M :=
  (TensorProduct.lid K M).toLinearMap ∘ₗ LinearMap.rTensor M ρ

theorem ret_tmul (l : L) (x : M) : ret ρ M (l ⊗ₜ x) = ρ l • x := by
  simp [ret]

theorem ret_nat (f : M →ₗ[K] N) (t : L ⊗[K] M) : ret ρ N (f.baseChange L t) = f (ret ρ M t) := by
  induction t with
  | zero => simp
  | tmul l x => rw [LinearMap.baseChange_tmul, ret_tmul, ret_tmul, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ker_ext (f : M →ₗ[K] N) (z : L ⊗[K] M) (hz : f.baseChange L z = 0) :
    ∃ z' : L ⊗[K] LinearMap.ker f, LinearMap.lTensor L (LinearMap.ker f).subtype z' = z := by
  have h : Function.Exact (LinearMap.ker f).subtype f := LinearMap.exact_subtype_ker_map f
  exact (Module.Flat.lTensor_exact L h z).1 hz

end retraction

end OMA.S_mo_371244

open OMA.S_mo_371244 in
theorem OMA.solution : type_of% @OMA.S_mo_371244.main := by
  intro K L D _ _ _ _ P F Φ
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have hρ1 : ρ 1 = 1 := by
    have := LinearMap.congr_fun hρ 1
    simpa using this
  let g : ∀ X n, term P X n →ₗ[K] term F X n := fun X n =>
    ret ρ (term F X n) ∘ₗ (Φ.app X n).restrictScalars K ∘ₗ TensorProduct.mk K L (term P X n) 1
  have hg : ∀ X n x, g X n x = ret ρ (term F X n) (Φ.app X n (1 ⊗ₜ x)) := fun _ _ _ => rfl
  have gd : ∀ X i j x, dK F X i j (g X i x) = g X j (dK P X i j x) := by
    intro X i j x
    rw [hg, hg, ← ret_nat, ← Φ.comm, LinearMap.baseChange_tmul]
  have gn : ∀ {X Y : D} (f : X ⟶ Y) n x, g Y n (trK P f n x) = trK F f n (g X n x) := by
    intro X Y f n x
    rw [hg, hg, ← ret_nat, ← Φ.nat, LinearMap.baseChange_tmul]
  let φ : P ⟶ F :=
    { app := fun X =>
        { f := fun n => ModuleCat.ofHom (g X n)
          comm' := fun i j _ => by
            ext x
            exact gd X i j x }
      naturality := fun X Y f => by
        ext n x
        exact gn f n x }
  have hφ : ∀ X n x, ((φ.app X).f n).hom x = g X n x := fun _ _ _ => rfl
  have cls : ∀ X n x y, SendsTo Φ X n x y → ∃ u, g X n x = y + dK F X (n - 1) n u := by
    rintro X n x y ⟨u, hu⟩
    refine ⟨ret ρ _ u, ?_⟩
    rw [hg, hu, map_add, ret_tmul, hρ1, one_smul, ret_nat]
  refine ⟨φ, cls, fun hrat hq => ⟨?_, ?_⟩⟩
  · rintro X n x hx ⟨u, hu⟩
    rw [hφ] at hu
    obtain ⟨y, hy, hs⟩ := hrat X n x hx
    obtain ⟨u1, hu1⟩ := cls X n x y hs
    obtain ⟨u2, hu2⟩ := hs
    have hy' : y = dK F X (n - 1) n (u - u1) := by
      rw [map_sub, ← hu, hu1]; abel
    obtain ⟨v, hv⟩ := hq.1 X n (1 ⊗ₜ x)
      (by rw [LinearMap.baseChange_tmul, hx, tmul_zero])
      ⟨1 ⊗ₜ (u - u1) + u2, by rw [hu2, map_add, LinearMap.baseChange_tmul, ← hy']⟩
    refine ⟨ret ρ _ v, ?_⟩
    rw [← ret_nat, ← hv, ret_tmul, hρ1, one_smul]
  · intro X n w hw
    obtain ⟨z, u, hz, hzu⟩ := hq.2 X n (1 ⊗ₜ w)
      (by rw [LinearMap.baseChange_tmul, hw, tmul_zero])
    obtain ⟨z', rfl⟩ := ker_ext _ z hz
    have key : ∀ z' : L ⊗[K] LinearMap.ker (dK P X n (n + 1)), ∃ x v,
        dK P X n (n + 1) x = 0 ∧
        ret ρ (term F X n) (Φ.app X n
          (LinearMap.lTensor L (LinearMap.ker (dK P X n (n + 1))).subtype z'))
          = g X n x + dK F X (n - 1) n v := by
      intro z'
      induction z' with
      | zero => exact ⟨0, 0, by simp, by simp⟩
      | tmul l x =>
        obtain ⟨y, -, hs⟩ := hrat X n x.1 x.2
        obtain ⟨u1, hu1⟩ := cls X n x.1 y hs
        obtain ⟨u2, hu2⟩ := hs
        refine ⟨ρ l • x.1, ret ρ _ (l • u2) - ρ l • u1, ?_, ?_⟩
        · rw [map_smul, show dK P X n (n + 1) x.1 = 0 from x.2, smul_zero]
        · have e : (l ⊗ₜ[K] (x.1 : term P X n) : L ⊗[K] term P X n) = l • (1 ⊗ₜ x.1) := by
            rw [smul_tmul', smul_eq_mul, mul_one]
          have e2 : Φ.app X n (l ⊗ₜ[K] (x.1 : term P X n))
              = l ⊗ₜ y + (dK F X (n - 1) n).baseChange L (l • u2) := by
            rw [e, LinearMap.map_smul, hu2, smul_add, smul_tmul', smul_eq_mul, mul_one,
              LinearMap.map_smul]
          rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, e2, map_add, ret_tmul, ret_nat,
            LinearMap.map_smul (g X n), hu1, map_sub, LinearMap.map_smul (dK F X (n - 1) n),
            smul_add]
          abel
      | add a b ha hb =>
        obtain ⟨x1, v1, h1, h2⟩ := ha
        obtain ⟨x2, v2, h3, h4⟩ := hb
        refine ⟨x1 + x2, v1 + v2, by rw [map_add, h1, h3, add_zero], ?_⟩
        simp only [map_add, h2, h4]
        abel
    obtain ⟨x, v, hx, hv⟩ := key z'
    refine ⟨x, v + ret ρ _ u, hx, ?_⟩
    have h1 := congrArg (ret ρ (term F X n)) hzu
    rw [ret_tmul, hρ1, one_smul, map_add, hv, ret_nat] at h1
    rw [hφ, map_add, ← add_assoc]
    exact h1
