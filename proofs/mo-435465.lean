import OMAStatements.S_mo_435465
import Mathlib

open CategoryTheory CategoryTheory.Limits

private structure LazardObj (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] where
  n : ℕ
  f : (Fin n → R) →ₗ[R] M

private structure LazardHom {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (A B : LazardObj R M) where
  t : (Fin A.n → R) →ₗ[R] (Fin B.n → R)
  comm : B.f.comp t = A.f

private lemma lazard_hom_ext {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {A B : LazardObj R M} {φ ψ : LazardHom A B} (h : φ.t = ψ.t) : φ = ψ := by
  cases φ; cases ψ; congr

private def fin1Lin {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] (x : M) :
    (Fin 1 → R) →ₗ[R] M :=
  (LinearMap.toSpanSingleton R M x).comp (LinearMap.proj 0)

private instance {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] :
    Category (LazardObj R M) where
  Hom := LazardHom
  id A := ⟨LinearMap.id, LinearMap.comp_id A.f⟩
  comp φ ψ := ⟨ψ.t.comp φ.t, by rw [← LinearMap.comp_assoc, ψ.comm, φ.comm]⟩
  id_comp φ := lazard_hom_ext (LinearMap.comp_id φ.t)
  comp_id φ := lazard_hom_ext (LinearMap.id_comp φ.t)
  assoc φ ψ χ := lazard_hom_ext (by apply LinearMap.ext; intro v; rfl)

private instance {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Flat R M] : IsFiltered (LazardObj R M) where
  nonempty := ⟨⟨0, 0⟩⟩
  cocone_objs A B := by
    let AB : LazardObj R M :=
      ⟨A.n + B.n,
        { toFun := fun v => A.f (fun i => v (Fin.castAdd B.n i)) + B.f (fun j => v (Fin.natAdd A.n j))
          map_add' := fun u v => by
            simp only [Pi.add_apply]
            have h1 : A.f (fun i => u (Fin.castAdd B.n i) + v (Fin.castAdd B.n i)) =
                A.f (fun i => u (Fin.castAdd B.n i)) + A.f (fun i => v (Fin.castAdd B.n i)) := A.f.map_add _ _
            have h2 : B.f (fun j => u (Fin.natAdd A.n j) + v (Fin.natAdd A.n j)) =
                B.f (fun j => u (Fin.natAdd A.n j)) + B.f (fun j => v (Fin.natAdd A.n j)) := B.f.map_add _ _
            rw [h1, h2]; abel
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, RingHom.id_apply, smul_add]
            have h1 : A.f (fun i => r • v (Fin.castAdd B.n i)) =
                r • A.f (fun i => v (Fin.castAdd B.n i)) := A.f.map_smul r _
            have h2 : B.f (fun j => r • v (Fin.natAdd A.n j)) =
                r • B.f (fun j => v (Fin.natAdd A.n j)) := B.f.map_smul r _
            rw [h1, h2] }⟩
    let iA : LazardHom A AB :=
      ⟨{ toFun := fun v => Fin.addCases v (fun _ => 0)
         map_add' := fun u v => by
           funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
         map_smul' := fun r v => by
           funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp },
        by
          apply LinearMap.ext; intro v
          change A.f (fun i => Fin.addCases v (fun _ => 0) (Fin.castAdd B.n i)) +
            B.f (fun j => Fin.addCases v (fun _ => 0) (Fin.natAdd A.n j)) = A.f v
          simp only [Fin.addCases_left, Fin.addCases_right]
          have h0 : B.f (fun _ => 0) = 0 := B.f.map_zero
          rw [h0, add_zero]⟩
    let iB : LazardHom B AB :=
      ⟨{ toFun := fun v => Fin.addCases (fun _ => 0) v
         map_add' := fun u v => by
           funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
         map_smul' := fun r v => by
           funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp },
        by
          apply LinearMap.ext; intro v
          change A.f (fun i => Fin.addCases (fun _ => 0) v (Fin.castAdd B.n i)) +
            B.f (fun j => Fin.addCases (fun _ => 0) v (Fin.natAdd A.n j)) = B.f v
          simp only [Fin.addCases_left, Fin.addCases_right]
          have h0 : A.f (fun _ => 0) = 0 := A.f.map_zero
          rw [h0, zero_add]⟩
    exact ⟨AB, (iA : A ⟶ AB), (iB : B ⟶ AB), trivial⟩
  cocone_maps {A B} φ ψ := by
    let φ' : LazardHom A B := φ
    let ψ' : LazardHom A B := ψ
    have hcomp : B.f.comp (φ'.t - ψ'.t) = 0 := by
      rw [LinearMap.comp_sub, φ'.comm, ψ'.comm, sub_self]
    obtain ⟨m, a, y, hya, haf⟩ :=
      Module.Flat.exists_factorization_of_comp_eq_zero_of_free hcomp
    let em : (Fin m →₀ R) ≃ₗ[R] (Fin m → R) := Finsupp.linearEquivFunOnFinite R R (Fin m)
    let C : LazardObj R M := ⟨m, y.comp em.symm.toLinearMap⟩
    let χ : LazardHom B C := ⟨em.toLinearMap.comp a, by
      apply LinearMap.ext; intro v
      have := LinearMap.congr_fun hya v
      simpa [C] using this.symm⟩
    refine ⟨C, (χ : B ⟶ C), lazard_hom_ext ?_⟩
    change (em.toLinearMap.comp a).comp φ'.t = (em.toLinearMap.comp a).comp ψ'.t
    exact sub_eq_zero.mp (by
      rw [← LinearMap.comp_sub, LinearMap.comp_assoc, haf, LinearMap.comp_zero])

private lemma lazard_forward (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Flat R M] :
    ∃ (J : Type u) (_ : Category.{u} J) (_ : IsFiltered J) (D : J ⥤ ModuleCat.{u} R) (c : Cocone D),
      (∀ j : J, ∃ n : ℕ, Nonempty (D.obj j ≃ₗ[R] (Fin n → R))) ∧
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≃ₗ[R] M) := by
  let D : LazardObj R M ⥤ ModuleCat.{u} R :=
    { obj := fun A => ModuleCat.of R (Fin A.n → R)
      map := fun {X Y} (φ : LazardHom X Y) => ModuleCat.ofHom φ.t
      map_id := fun A => by ext v; rfl
      map_comp := fun φ ψ => by ext v; rfl }
  let c : Cocone D :=
    { pt := ModuleCat.of R M
      ι :=
        { app := fun A => ModuleCat.ofHom A.f
          naturality := fun {A B} (φ : LazardHom A B) => by
            apply ModuleCat.hom_ext; exact φ.comm } }
  have hcolim : IsColimit c :=
    { desc := fun s =>
        ModuleCat.ofHom
          (let eval : M → (s.pt : Type u) := fun x =>
            (s.ι.app ⟨1, fin1Lin x⟩).hom (fun _ => 1)
           have hcompat : ∀ (A : LazardObj R M) (v : Fin A.n → R),
               (s.ι.app A).hom v = eval (A.f v) := fun A v => by
             let B : LazardObj R M := ⟨1, fin1Lin (A.f v)⟩
             let φ : LazardHom B A :=
               ⟨{ toFun := fun c => c 0 • v
                  map_add' := fun a b => by simp [add_smul]
                  map_smul' := fun r a => by simp [mul_smul] },
                by
                  apply LinearMap.ext; intro c
                  simp [B, fin1Lin, map_smul]⟩
             have hnat := congrArg (fun k => k.hom (fun _ => 1)) (s.ι.naturality (φ : B ⟶ A))
             change (s.ι.app A).hom (φ.t (fun _ => 1)) = (s.ι.app B).hom (fun _ => 1) at hnat
             simpa [φ, eval, B] using hnat
           { toFun := eval
             map_add' := fun x y => by
               let A : LazardObj R M :=
                 ⟨2,
                   { toFun := fun v => v 0 • x + v 1 • y
                     map_add' := fun u v => by simp [add_smul]; abel
                     map_smul' := fun r v => by simp [mul_smul, smul_add] }⟩
               have h1 := hcompat A ![1, 0]
               have h2 := hcompat A ![0, 1]
               have h12 := hcompat A ![1, 1]
               have hsum : (![1, 1] : Fin 2 → R) = ![1, 0] + ![0, 1] := by
                 funext i; fin_cases i <;> simp
               have hAx : A.f ![1, 0] = x := by simp [A]
               have hAy : A.f ![0, 1] = y := by simp [A]
               have hAxy : A.f ![1, 1] = x + y := by simp [A]
               rw [hAxy] at h12; rw [hAx] at h1; rw [hAy] at h2
               calc eval (x + y) = (s.ι.app A).hom ![1, 1] := h12.symm
                 _ = (s.ι.app A).hom (![1, 0] + ![0, 1]) := by rw [hsum]
                 _ = (s.ι.app A).hom ![1, 0] + (s.ι.app A).hom ![0, 1] := map_add _ _ _
                 _ = eval x + eval y := by rw [h1, h2]
             map_smul' := fun r x => by
               let A : LazardObj R M := ⟨1, fin1Lin x⟩
               have h1 := hcompat A (fun _ => r)
               have h2 := hcompat A (fun _ => 1)
               have hAr : A.f (fun _ => r) = r • x := by simp [A, fin1Lin]
               have hA1 : A.f (fun _ => 1) = x := by simp [A, fin1Lin]
               rw [hAr] at h1; rw [hA1] at h2
               have hsm : (fun _ : Fin 1 => r) = r • (fun _ : Fin 1 => (1 : R)) := by
                 funext _; simp
               change eval (r • x) = r • eval x
               calc eval (r • x) = (s.ι.app A).hom (fun _ => r) := h1.symm
                 _ = (s.ι.app A).hom (r • (fun _ => (1 : R))) := by rw [hsm]
                 _ = r • (s.ι.app A).hom (fun _ => 1) := map_smul _ _ _
                 _ = r • eval x := by rw [h2] })
      fac := fun s A => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
        let B : LazardObj R M := ⟨1, fin1Lin (A.f v)⟩
        let φ : LazardHom B A :=
          ⟨{ toFun := fun c => c 0 • v
             map_add' := fun a b => by simp [add_smul]
             map_smul' := fun r a => by simp [mul_smul] },
           by
             apply LinearMap.ext; intro c
             simp [B, fin1Lin, map_smul]⟩
        have hnat := congrArg (fun k => k.hom (fun _ => 1)) (s.ι.naturality (φ : B ⟶ A))
        change (s.ι.app A).hom (φ.t (fun _ => 1)) = (s.ι.app B).hom (fun _ => 1) at hnat
        simpa [φ, B, c] using hnat.symm
      uniq := fun s m hm => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have hA := congrArg (fun k => k.hom (fun _ => 1))
          (hm ⟨1, fin1Lin x⟩)
        have hA' : m.hom (fin1Lin x (fun _ => (1 : R))) = (s.ι.app ⟨1, fin1Lin x⟩).hom (fun _ => (1 : R)) := hA
        have h1 : fin1Lin x (fun _ => (1 : R)) = x := by simp [fin1Lin]
        rwa [h1] at hA' }
  exact ⟨LazardObj R M, inferInstance, inferInstance, D, c,
    fun A => ⟨A.n, ⟨LinearEquiv.refl R (Fin A.n → R)⟩⟩,
    ⟨hcolim⟩, ⟨LinearEquiv.refl R M⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_435465.main := by
  intro R _ M _ _
  refine ⟨⟨fun hF => lazard_forward R M, ?_⟩, fun hF hFP =>
    Module.Flat.projective_of_finitePresentation⟩
  rintro ⟨J, _, _, D, c, hfree, ⟨hc⟩, ⟨e⟩⟩
  classical
  let eCol : ModuleCat.FilteredColimits.colimit D ≃ₗ[R] M :=
    (IsColimit.coconePointUniqueUpToIso
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit D) hc).toLinearEquiv.trans e
  suffices hflat_col : Module.Flat R (ModuleCat.FilteredColimits.colimit D) by
    exact Module.Flat.of_linearEquiv eCol.symm
  let ιD : ∀ j : J, D.obj j →ₗ[R] ModuleCat.FilteredColimits.colimit D :=
    fun j => (ModuleCat.FilteredColimits.coconeMorphism D j).hom
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hrel => ?_
  -- Lift each x i to some object j i : J
  choose js xs hxs using fun i : Fin l => ModuleCat.FilteredColimits.M.mk_surjective D (x i)
  -- Push all js i to a common object j : J
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image js)
  let φ : ∀ i : Fin l, js i ⟶ j := fun i => (hj (Finset.mem_image_of_mem js (Finset.mem_univ i))).some
  let ys : Fin l → D.obj j := fun i => (D.map (φ i)).hom (xs i)
  have hmk_y : ∀ i : Fin l, ιD j (ys i) = x i := fun i =>
    (ModuleCat.FilteredColimits.M.mk_map D (φ i) (xs i)).trans (hxs i)
  have hzero_mk : ((forget (ModuleCat R)).mapCocone (ModuleCat.FilteredColimits.colimitCocone D)).ι.app j (∑ i : Fin l, f i • ys i) =
      ((forget (ModuleCat R)).mapCocone (ModuleCat.FilteredColimits.colimitCocone D)).ι.app j 0 := by
    change ιD j (∑ i : Fin l, f i • ys i) = ιD j 0
    rw [map_sum, map_zero]
    calc ∑ i : Fin l, ιD j (f i • ys i)
        = ∑ i : Fin l, f i • ιD j (ys i) := by simp_rw [map_smul]
      _ = ∑ i : Fin l, f i • x i := by simp_rw [hmk_y]
      _ = 0 := hrel
  -- Extract k and map ψ : j ⟶ k killing ∑ i, f i • ys i
  obtain ⟨k, ψ, hψ_eq⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget (ModuleCat R))
        (ModuleCat.FilteredColimits.colimitCoconeIsColimit D)) _ _).1 hzero_mk
  have hψ_zero : ∑ i : Fin l, f i • (D.map ψ).hom (ys i) = 0 := by
    have h4 : (D.map ψ).hom (∑ i : Fin l, f i • ys i) = 0 := by
      simpa using hψ_eq
    simpa [map_sum, map_smul] using h4
  -- D.obj k is finite free hence flat, so the relation is trivial in D.obj k!
  obtain ⟨n, ⟨ek⟩⟩ := hfree k
  have : Module.Flat R (Fin n → R) := inferInstance
  have : Module.Flat R (D.obj k) := Module.Flat.of_linearEquiv ek
  obtain ⟨m, a, z, hzx, haz⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hψ_zero
  -- Push the trivial relation forward to colimit D along ιD k
  refine ⟨m, a, fun r => ιD k (z r), fun i => ?_, haz⟩
  have h1 : x i = ιD k ((D.map ψ).hom (ys i)) :=
    (hmk_y i).symm.trans (ModuleCat.FilteredColimits.M.mk_map D ψ (ys i)).symm
  dsimp only at hzx
  rw [h1, hzx i, map_sum]
  simp_rw [map_smul]
