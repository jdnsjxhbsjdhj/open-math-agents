import OMAStatements.S_mo_498370
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

private lemma projective_of_left_adjoint_exact {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] {L : B ⥤ A} {i : A ⥤ B} (adj : L ⊣ i)
    [PreservesFiniteLimits i] [PreservesFiniteColimits i]
    {Q : B} [Projective Q] : Projective (L.obj Q) :=
  { factors := fun {E F} f e _ => by
      haveI : Epi (i.map e) := i.map_epi e
      obtain ⟨g, hg⟩ := Projective.factors (adj.homEquiv Q F f) (i.map e)
      refine ⟨(adj.homEquiv Q E).symm g, ?_⟩
      apply (adj.homEquiv Q F).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact hg }

private lemma exists_splitting_of_shortExact_projective {A : Type*} [Category A] [Abelian A]
    {S : ShortComplex A} (hS : S.ShortExact) [Projective S.X₃] :
    ∃ r : S.X₃ ⟶ S.X₂, r ≫ S.g = 𝟙 S.X₃ :=
  haveI := hS.epi_g
  Projective.factors (𝟙 S.X₃) S.g

private lemma isSplit_shortExact_from_exact_complex {A : Type*} [Category A] [Abelian A]
    {P : A} [Projective P] (K : ChainComplex A ℕ)
    (hproj : ∀ n, Projective (K.X n))
    (ε : K.X 0 ⟶ P) (hε : Epi ε) (hd0 : K.d 1 0 ≫ ε = 0)
    (hex0 : (ShortComplex.mk (K.d 1 0) ε hd0).Exact)
    (hexS : ∀ k, (ShortComplex.mk (K.d (k + 2) (k + 1)) (K.d (k + 1) k) (K.d_comp_d _ _ _)).Exact) :
    ∀ (k : ℕ) {Y : A} (f : K.X (k + 1) ⟶ Y),
      K.d (k + 2) (k + 1) ≫ f = 0 →
      ∃ g : K.X k ⟶ Y, K.d (k + 1) k ≫ g = f := by
  -- Inductively prove: for every k, kernel (d_{k+1}) is projective and K_{k+1} → im(d_{k+1}) splits!
  -- Package as: kernel (K.d (k + 1) k) is projective (for k = 0, kernel ε is projective;
  -- for k+1, kernel (d_{k+1}) is a direct summand of K_{k+1} because im(d_{k+1}) ≅ K_{k+1}/ker(d_{k+1}) is projective!).
  have hker_proj : ∀ n : ℕ,
      match n with
      | 0 => Projective (kernel ε)
      | m + 1 => Projective (kernel (K.d (m + 1) m)) := by
    intro n
    induction n with
    | zero =>
      dsimp only
      haveI := hproj 0
      obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) ε
      have hsplit : ∃ r : K.X 0 ⟶ kernel ε, kernel.ι ε ≫ r = 𝟙 (kernel ε) := by
        refine ⟨kernel.lift ε (𝟙 (K.X 0) - ε ≫ s) (by simp [hs]), ?_⟩
        rw [← cancel_mono (kernel.ι ε)]
        simp [Category.assoc]
      obtain ⟨r, hr⟩ := hsplit
      refine { factors := fun {E F} f e _ => ?_ }
      obtain ⟨g, hg⟩ := Projective.factors (r ≫ f) e
      exact ⟨kernel.ι ε ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hr, Category.id_comp]⟩
    | succ m ih =>
      dsimp only
      haveI := hproj (m + 1)
      haveI hprev : Projective (match m with | 0 => kernel ε | m' + 1 => kernel (K.d (m' + 1) m')) := by
        cases m <;> exact ih
      -- Map d_{m+1} : K_{m+1} ⟶ K_m factors as an epimorphism q : K_{m+1} ⟶ Z followed by mono ι : Z ⟶ K_m
      -- where Z = kernel ε (if m = 0) or kernel (K.d m (m-1)) (if m = m'+1).
      -- Since Z is projective, q splits, so kernel q = kernel (d_{m+1}) is a direct summand of K_{m+1}!
      have split_of_epi : ∀ {Z : A} [Projective Z] (q : K.X (m + 1) ⟶ Z) [Epi q]
          (ι : Z ⟶ K.X m) [Mono ι] (hq : q ≫ ι = K.d (m + 1) m),
          Projective (kernel (K.d (m + 1) m)) := by
        intro Z _ q _ ι _ hq
        have hker_eq : kernel.ι (K.d (m + 1) m) ≫ q = 0 := by
          rw [← cancel_mono ι, Category.assoc, hq, kernel.condition, zero_comp]
        obtain ⟨s, hs⟩ := Projective.factors (𝟙 Z) q
        refine { factors := fun {E F} f e _ => ?_ }
        let r : K.X (m + 1) ⟶ kernel (K.d (m + 1) m) :=
          kernel.lift (K.d (m + 1) m) (𝟙 (K.X (m + 1)) - q ≫ s) (by
            rw [← hq, Preadditive.sub_comp, Category.id_comp, Category.assoc, ← Category.assoc s,
              hs, Category.id_comp, sub_self])
        have hr : kernel.ι (K.d (m + 1) m) ≫ r = 𝟙 (kernel (K.d (m + 1) m)) := by
          rw [← cancel_mono (kernel.ι (K.d (m + 1) m))]
          simp [r, Category.assoc, reassoc_of% hker_eq]
        obtain ⟨g, hg⟩ := Projective.factors (r ≫ f) e
        exact ⟨kernel.ι (K.d (m + 1) m) ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hr, Category.id_comp]⟩
      cases m with
      | zero =>
        let q : K.X 1 ⟶ kernel ε := kernel.lift ε (K.d 1 0) hd0
        haveI : Epi q := by
          haveI := hex0.epi_toCycles
          have hsc : ShortComplex.mk (K.d 1 0) ε hd0 = ShortComplex.mk (K.d 1 0) ε hd0 := rfl
          let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d 1 0) ε hd0)
          have hcomp : q = (ShortComplex.mk (K.d 1 0) ε hd0).toCycles ≫ e.hom := by
            rw [← cancel_mono (kernel.ι ε)]; simp [q, e]
          rw [hcomp]; infer_instance
        exact split_of_epi q (kernel.ι ε) (by simp [q])
      | succ m' =>
        let q : K.X (m' + 2) ⟶ kernel (K.d (m' + 1) m') :=
          kernel.lift (K.d (m' + 1) m') (K.d (m' + 2) (m' + 1)) (K.d_comp_d _ _ _)
        haveI : Epi q := by
          haveI := (hexS m').epi_toCycles
          let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d (m' + 2) (m' + 1)) (K.d (m' + 1) m') (K.d_comp_d _ _ _))
          have hcomp : q = (ShortComplex.mk (K.d (m' + 2) (m' + 1)) (K.d (m' + 1) m') (K.d_comp_d _ _ _)).toCycles ≫ e.hom := by
            rw [← cancel_mono (kernel.ι (K.d (m' + 1) m'))]; simp [q, e]
          rw [hcomp]; infer_instance
        exact split_of_epi q (kernel.ι (K.d (m' + 1) m')) (by simp [q])
  -- Now solve d_{k+1} ≫ g = f for any f killing d_{k+2}!
  intro k Y f hf
  -- Cleanly instantiate Z directly as kernel ε (k = 0) or kernel (K.d k (k-1)) (k = m+1)!
  cases k with
  | zero =>
    haveI : Projective (kernel ε) := hker_proj 0
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) ε
    let ρ : K.X 0 ⟶ kernel ε := kernel.lift ε (𝟙 (K.X 0) - ε ≫ s) (by simp [hs])
    have hρ : kernel.ι ε ≫ ρ = 𝟙 (kernel ε) := by
      rw [← cancel_mono (kernel.ι ε)]; simp [ρ, Category.assoc]
    let q : K.X 1 ⟶ kernel ε := kernel.lift ε (K.d 1 0) hd0
    haveI : Epi q := by
      haveI := hex0.epi_toCycles
      let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d 1 0) ε hd0)
      have hcomp : q = (ShortComplex.mk (K.d 1 0) ε hd0).toCycles ≫ e.hom := by
        rw [← cancel_mono (kernel.ι ε)]; simp [q, e]
      rw [hcomp]; infer_instance
    let S := ShortComplex.mk (K.d 2 1) (K.d 1 0) (K.d_comp_d _ _ _)
    let cokerMap : S.opcycles ⟶ kernel ε :=
      S.descOpcycles q (by rw [← cancel_mono (kernel.ι ε), Category.assoc]; simp [q, S])
    haveI : IsIso cokerMap := by
      haveI : Mono (cokerMap ≫ kernel.ι ε) := by
        have hcomp : cokerMap ≫ kernel.ι ε = S.fromOpcycles := by
          rw [← cancel_epi S.pOpcycles]; simp [cokerMap, q, S]
        rw [hcomp]; exact (hexS 0).mono_fromOpcycles
      haveI : Mono cokerMap := mono_of_mono cokerMap (kernel.ι ε)
      haveI : Epi (S.pOpcycles ≫ cokerMap) := by
        have hqeq : S.pOpcycles ≫ cokerMap = q := by simp [cokerMap]
        rw [hqeq]; infer_instance
      haveI : Epi cokerMap := epi_of_epi S.pOpcycles cokerMap
      exact isIso_of_mono_of_epi cokerMap
    let fbar : S.opcycles ⟶ Y := S.descOpcycles f hf
    refine ⟨ρ ≫ inv cokerMap ≫ fbar, ?_⟩
    have hq : q ≫ kernel.ι ε = K.d 1 0 := by simp [q]
    rw [← hq, Category.assoc, ← Category.assoc (kernel.ι ε), hρ, Category.id_comp]
    have h1 : q = S.pOpcycles ≫ cokerMap := by simp [cokerMap]
    rw [h1, Category.assoc, ← Category.assoc cokerMap, IsIso.hom_inv_id, Category.id_comp]
    simp [fbar]
  | succ m =>
    haveI : Projective (kernel (K.d (m + 1) m)) := hker_proj (m + 1)
    -- Retraction ρ : K.X (m+1) ⟶ kernel (K.d (m+1) m) from projectivity of Z_m!
    have hretract : ∃ ρ : K.X (m + 1) ⟶ kernel (K.d (m + 1) m),
        kernel.ι (K.d (m + 1) m) ≫ ρ = 𝟙 (kernel (K.d (m + 1) m)) := by
      have mk_ret : ∀ {W : A} [Projective W] (qW : K.X (m + 1) ⟶ W) [Epi qW]
          (ιW : W ⟶ K.X m) [Mono ιW] (hqW : qW ≫ ιW = K.d (m + 1) m),
          ∃ ρ : K.X (m + 1) ⟶ kernel (K.d (m + 1) m),
            kernel.ι (K.d (m + 1) m) ≫ ρ = 𝟙 (kernel (K.d (m + 1) m)) := by
        intro W _ qW _ ιW _ hqW
        obtain ⟨s, hs⟩ := Projective.factors (𝟙 W) qW
        refine ⟨kernel.lift (K.d (m + 1) m) (𝟙 (K.X (m + 1)) - qW ≫ s) (by
          rw [← hqW, Preadditive.sub_comp, Category.id_comp, Category.assoc, ← Category.assoc s,
            hs, Category.id_comp, sub_self]), ?_⟩
        rw [← cancel_mono (kernel.ι (K.d (m + 1) m))]
        have hker : kernel.ι (K.d (m + 1) m) ≫ qW = 0 := by
          rw [← cancel_mono ιW, Category.assoc, hqW, kernel.condition, zero_comp]
        simp [Category.assoc, reassoc_of% hker]
      cases m with
      | zero =>
        haveI : Projective (kernel ε) := hker_proj 0
        let qW : K.X 1 ⟶ kernel ε := kernel.lift ε (K.d 1 0) hd0
        haveI : Epi qW := by
          haveI := hex0.epi_toCycles
          let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d 1 0) ε hd0)
          have hcomp : qW = (ShortComplex.mk (K.d 1 0) ε hd0).toCycles ≫ e.hom := by
            rw [← cancel_mono (kernel.ι ε)]; simp [qW, e]
          rw [hcomp]; infer_instance
        exact mk_ret qW (kernel.ι ε) (by simp [qW])
      | succ m' =>
        haveI : Projective (kernel (K.d (m' + 1) m')) := hker_proj (m' + 1)
        let qW : K.X (m' + 2) ⟶ kernel (K.d (m' + 1) m') :=
          kernel.lift (K.d (m' + 1) m') (K.d (m' + 2) (m' + 1)) (K.d_comp_d _ _ _)
        haveI : Epi qW := by
          haveI := (hexS m').epi_toCycles
          let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d (m' + 2) (m' + 1)) (K.d (m' + 1) m') (K.d_comp_d _ _ _))
          have hcomp : qW = (ShortComplex.mk (K.d (m' + 2) (m' + 1)) (K.d (m' + 1) m') (K.d_comp_d _ _ _)).toCycles ≫ e.hom := by
            rw [← cancel_mono (kernel.ι (K.d (m' + 1) m'))]; simp [qW, e]
          rw [hcomp]; infer_instance
        exact mk_ret qW (kernel.ι (K.d (m' + 1) m')) (by simp [qW])
    obtain ⟨ρ, hρ⟩ := hretract
    let q : K.X (m + 2) ⟶ kernel (K.d (m + 1) m) :=
      kernel.lift (K.d (m + 1) m) (K.d (m + 2) (m + 1)) (K.d_comp_d _ _ _)
    haveI : Epi q := by
      haveI := (hexS m).epi_toCycles
      let e := ShortComplex.cyclesIsoKernel (ShortComplex.mk (K.d (m + 2) (m + 1)) (K.d (m + 1) m) (K.d_comp_d _ _ _))
      have hcomp : q = (ShortComplex.mk (K.d (m + 2) (m + 1)) (K.d (m + 1) m) (K.d_comp_d _ _ _)).toCycles ≫ e.hom := by
        rw [← cancel_mono (kernel.ι (K.d (m + 1) m))]; simp [q, e]
      rw [hcomp]; infer_instance
    let S := ShortComplex.mk (K.d (m + 3) (m + 2)) (K.d (m + 2) (m + 1)) (K.d_comp_d _ _ _)
    let cokerMap : S.opcycles ⟶ kernel (K.d (m + 1) m) :=
      S.descOpcycles q (by rw [← cancel_mono (kernel.ι (K.d (m + 1) m)), Category.assoc]; simp [q, S])
    haveI : IsIso cokerMap := by
      haveI : Mono (cokerMap ≫ kernel.ι (K.d (m + 1) m)) := by
        have hcomp : cokerMap ≫ kernel.ι (K.d (m + 1) m) = S.fromOpcycles := by
          rw [← cancel_epi S.pOpcycles]; simp [cokerMap, q, S]
        rw [hcomp]; exact (hexS (m + 1)).mono_fromOpcycles
      haveI : Mono cokerMap := mono_of_mono cokerMap (kernel.ι (K.d (m + 1) m))
      haveI : Epi (S.pOpcycles ≫ cokerMap) := by
        have hqeq : S.pOpcycles ≫ cokerMap = q := by simp [cokerMap]
        rw [hqeq]; infer_instance
      haveI : Epi cokerMap := epi_of_epi S.pOpcycles cokerMap
      exact isIso_of_mono_of_epi cokerMap
    let fbar : S.opcycles ⟶ Y := S.descOpcycles f hf
    refine ⟨ρ ≫ inv cokerMap ≫ fbar, ?_⟩
    have hq : q ≫ kernel.ι (K.d (m + 1) m) = K.d (m + 2) (m + 1) := by simp [q]
    rw [← hq, Category.assoc, ← Category.assoc (kernel.ι (K.d (m + 1) m)), hρ, Category.id_comp]
    have h1 : q = S.pOpcycles ≫ cokerMap := by simp [cokerMap]
    rw [h1, Category.assoc, ← Category.assoc cokerMap, IsIso.hom_inv_id, Category.id_comp]
    simp [fbar]

theorem OMA.solution : type_of% @OMA.S_mo_498370.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ B _ _ _ _ i _ _ _ _ _ L _ adj
    haveI : PreservesColimits L := adj.leftAdjoint_preservesColimits
    haveI : PreservesFiniteColimits L := inferInstance
    have h_ab : (∀ (X Y : A) (n : ℕ), Function.Bijective (i.mapExtAddHom X Y n)) ↔
        (∀ (P : A) [Projective P] (Y : A) (k : ℕ), Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1))) := by
      constructor
      · intro hbij P _ Y k
        have hsubP : Subsingleton (Ext P Y (k + 1)) := Ext.subsingleton_of_projective P Y k
        exact @Equiv.subsingleton _ _ (Equiv.ofBijective _ (hbij P Y (k + 1))).symm hsubP
      · intro hsub X Y n
        induction n generalizing X with
        | zero =>
          simpa [Ext.mapExactFunctor₀] using ⟨i.map_injective, i.map_surjective⟩
        | succ n hn =>
          let P : ProjectivePresentation X := Classical.arbitrary _
          let S := ShortComplex.mk _ _ (kernel.condition P.f)
          haveI : Projective S.X₂ := P.projective
          have hsubX2 : Subsingleton (Ext S.X₂ Y (n + 1)) := Ext.subsingleton_of_projective S.X₂ Y n
          have hsubiX2 : Subsingleton (Ext (i.obj S.X₂) (i.obj Y) (n + 1)) := hsub S.X₂ Y n
          have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
          exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
            (i.mapExtAddHom S.X₂ Y n) (i.mapExtAddHom S.X₁ Y n) (i.mapExtAddHom S.X₃ Y (n + 1))
            (by
              ext e
              change (Ext.mk₀ (i.map S.f)).comp (Ext.mapExactFunctor i e) (zero_add n) =
                Ext.mapExactFunctor i ((Ext.mk₀ S.f).comp e (zero_add n))
              rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀])
            (by
              ext e
              change (hS.map i).extClass.comp (Ext.mapExactFunctor i e) (add_comm 1 n) =
                Ext.mapExactFunctor i (hS.extClass.comp e (add_comm 1 n))
              rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
              rfl)
            ((ShortComplex.ab_exact_iff_function_exact _).1
              (Ext.contravariant_sequence_exact₁' hS Y n (n + 1) (add_comm 1 n)))
            ((ShortComplex.ab_exact_iff_function_exact _).1
              (Ext.contravariant_sequence_exact₁' (hS.map i) (i.obj Y) n (n + 1) (add_comm 1 n)))
            (hn _).surjective (hn _)
            (fun x₃ => Ext.contravariant_sequence_exact₃ hS _ x₃ (hsubX2.elim _ _) (add_comm 1 n))
            (fun y₃ => Ext.contravariant_sequence_exact₃ (hS.map i) _ y₃ (hsubiX2.elim _ _) (add_comm 1 n))
    have h_bc : (∀ (P : A) [Projective P] (Y : A) (k : ℕ), Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1))) ↔
        (∀ (P : A) [Projective P] (Q : ProjectiveResolution (i.obj P)) (k : ℕ),
          IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology (k + 1))) := by
      constructor
      · -- (b) → (c): test object Y := cokernel (L.map (Q.d (k+2) (k+1)))
        intro hsub P _ Q k
        let K := (L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
        let S := K.sc' (k + 2) (k + 1) k
        let Y : A := cokernel S.f
        let π : K.X (k + 1) ⟶ Y := cokernel.π S.f
        have hπ_zero : S.f ≫ π = 0 := cokernel.condition S.f
        let f : Q.complex.X (k + 1) ⟶ i.obj Y := adj.homEquiv (Q.complex.X (k + 1)) Y π
        have hhom_zero : ∀ X : B, adj.homEquiv X Y 0 = 0 := fun X => by
          simp [Adjunction.homEquiv_unit]
        have hf : Q.complex.d (k + 2) (k + 1) ≫ f = 0 := by
          have h1 : Q.complex.d (k + 2) (k + 1) ≫ adj.homEquiv (Q.complex.X (k + 1)) Y π =
              adj.homEquiv (Q.complex.X (k + 2)) Y (L.map (Q.complex.d (k + 2) (k + 1)) ≫ π) :=
            (adj.homEquiv_naturality_left (Q.complex.d (k + 2) (k + 1)) π).symm
          have h2 : L.map (Q.complex.d (k + 2) (k + 1)) ≫ π = 0 := hπ_zero
          exact h1.trans (by rw [h2, hhom_zero])
        have hsubPY : Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1)) := hsub P Y k
        have hext0 : Q.extMk f (k + 2) rfl hf = 0 := hsubPY.elim _ _
        obtain ⟨g, hg⟩ := (Q.extMk_eq_zero_iff f (k + 2) rfl hf k rfl).1 hext0
        let g' : S.X₃ ⟶ Y := (adj.homEquiv (Q.complex.X k) Y).symm g
        have hg' : S.g ≫ g' = π := by
          apply (adj.homEquiv (Q.complex.X (k + 1)) Y).injective
          change (adj.homEquiv (Q.complex.X (k + 1)) Y) (L.map (Q.complex.d (k + 1) k) ≫ g') = _
          rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
          exact hg
        have hSc_ex : S.Exact := by
          let eOp : S.opcycles ≅ cokernel S.f :=
            S.opcyclesIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)
          have hret : S.fromOpcycles ≫ g' ≫ eOp.inv = 𝟙 S.opcycles := by
            rw [← cancel_epi S.pOpcycles, ← Category.assoc, S.p_fromOpcycles,
              ← Category.assoc S.g, hg', Category.comp_id]
            have hpe : S.pOpcycles ≫ eOp.hom = π :=
              S.opcyclesIsCokernel.comp_coconePointUniqueUpToIso_hom
                (colimit.isColimit (parallelPair S.f 0)) WalkingParallelPair.one
            rw [← hpe, Category.assoc, eOp.hom_inv_id, Category.comp_id]
          exact S.exact_iff_mono_fromOpcycles.2 (mono_of_mono_fac hret)
        have hzeroS : IsZero S.homology := (ShortComplex.exact_iff_isZero_homology S).1 hSc_ex
        exact hzeroS.of_iso (K.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp))
      · -- (c) → (b): L(Q) is a projective resolution of L(i(P)) ≅ P, hence splits!
        intro hzero P _ Y k
        let Q : ProjectiveResolution (i.obj P) := ProjectiveResolution.of (i.obj P)
        let K := (L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
        have hprojK : ∀ n, Projective (K.X n) := fun n =>
          haveI := Q.projective n
          projective_of_left_adjoint_exact adj
        haveI : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
        have hhom_zero : ∀ X : B, adj.homEquiv X Y 0 = 0 := fun X => by
          simp [Adjunction.homEquiv_unit]
        let πPair := ChainComplex.toSingle₀Equiv Q.complex (i.obj P) Q.π
        let π0 : Q.complex.X 0 ⟶ i.obj P := πPair.1
        have hq0 : Q.complex.d 1 0 ≫ π0 = 0 := πPair.2
        let ε : K.X 0 ⟶ P := L.map π0 ≫ adj.counit.app P
        have hQepi : Epi π0 := by
          have : Epi (Q.π.f 0) := inferInstance
          simpa [π0, πPair, ChainComplex.toSingle₀Equiv] using this
        have hEpiL : Epi (L.map π0) := ⟨fun g₁ g₂ h => by
          apply (adj.homEquiv _ _).injective
          rw [← cancel_epi π0, ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, h]⟩
        haveI : Epi (L.map π0) := hEpiL
        haveI : Epi (adj.counit.app P) := inferInstance
        haveI : Epi ε := epi_comp (L.map π0) (adj.counit.app P)
        have hL0 : L.map (Q.complex.d 1 0) ≫ L.map π0 = 0 := by
          rw [← L.map_comp, hq0, L.map_zero]
        have hd0 : K.d 1 0 ≫ ε = 0 := by
          change L.map (Q.complex.d 1 0) ≫ L.map π0 ≫ adj.counit.app P = 0
          rw [← Category.assoc, hL0, zero_comp]
        have hex0 : (ShortComplex.mk (K.d 1 0) ε hd0).Exact := by
          let SQ : ShortComplex B := ShortComplex.mk (Q.complex.d 1 0) π0 hq0
          have hqex : SQ.Exact := Q.exact₀
          haveI : Epi SQ.g := hQepi
          have hcok : IsColimit (CokernelCofork.ofπ SQ.g SQ.zero) := hqex.gIsCokernel
          let cfL : CokernelCofork (L.map (Q.complex.d 1 0)) := CokernelCofork.ofπ (L.map π0) hL0
          have hcokL : IsColimit cfL := CokernelCofork.IsColimit.ofπ (L.map π0) hL0
            (fun {T} t ht => (adj.homEquiv (i.obj P) T).symm
              (hcok.desc (CokernelCofork.ofπ (adj.homEquiv (Q.complex.X 0) T t) (by
                have h := (adj.homEquiv_naturality_left (Q.complex.d 1 0) t).symm
                exact h.trans (by rw [ht]; simp [Adjunction.homEquiv_unit])))))
            (fun {T} t ht => by
              apply (adj.homEquiv (Q.complex.X 0) T).injective
              rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
              exact hcok.fac (CokernelCofork.ofπ (adj.homEquiv (Q.complex.X 0) T t) _) WalkingParallelPair.one)
            (fun {T} t ht m hm => by
              apply (adj.homEquiv (i.obj P) T).injective
              rw [Equiv.apply_symm_apply]
              apply Cofork.IsColimit.hom_ext hcok
              change π0 ≫ adj.homEquiv (i.obj P) T m = _
              rw [← adj.homEquiv_naturality_left, hm]
              exact (hcok.fac (CokernelCofork.ofπ (adj.homEquiv (Q.complex.X 0) T t) _) WalkingParallelPair.one).symm)
          have hmap : (ShortComplex.mk (K.d 1 0) (L.map π0) hL0).Exact :=
            ShortComplex.exact_of_g_is_cokernel _ hcokL
          let eSC : ShortComplex.mk (K.d 1 0) (L.map π0) hL0 ≅ ShortComplex.mk (K.d 1 0) ε hd0 :=
            ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (adj.counit.app P))
              (by simp) (by simp [ε])
          exact (ShortComplex.exact_iff_of_iso eSC).1 hmap
        have hexS : ∀ j, (ShortComplex.mk (K.d (j + 2) (j + 1)) (K.d (j + 1) j) (K.d_comp_d _ _ _)).Exact := fun j =>
          (ShortComplex.exact_iff_isZero_homology _).2
            ((hzero P Q j).of_iso (K.homologyIsoSc' (j + 2) (j + 1) j (by simp) (by simp)).symm)
        refine ⟨fun α β => eq_of_sub_eq_zero ?_⟩
        obtain ⟨f, hf, hmk⟩ := Q.extMk_surjective (α - β) (k + 2) rfl
        rw [← hmk, Q.extMk_eq_zero_iff f (k + 2) rfl hf k rfl]
        let f' : L.obj (Q.complex.X (k + 1)) ⟶ Y := (adj.homEquiv (Q.complex.X (k + 1)) Y).symm f
        have hf' : K.d (k + 2) (k + 1) ≫ f' = 0 := by
          apply (adj.homEquiv (Q.complex.X (k + 2)) Y).injective
          change (adj.homEquiv (Q.complex.X (k + 2)) Y) (L.map (Q.complex.d (k + 2) (k + 1)) ≫ f') = _
          rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
          exact hf.trans (hhom_zero (Q.complex.X (k + 2))).symm
        obtain ⟨g', hg'⟩ := isSplit_shortExact_from_exact_complex K hprojK ε inferInstance hd0 hex0 hexS k f' hf'
        refine ⟨adj.homEquiv (Q.complex.X k) Y g', ?_⟩
        exact (adj.homEquiv_naturality_left (Q.complex.d (k + 1) k) g').symm.trans (by
          have hg'' : L.map (Q.complex.d (k + 1) k) ≫ g' = f' := hg'
          rw [hg'']
          exact (adj.homEquiv (Q.complex.X (k + 1)) Y).apply_symm_apply f)
    exact ⟨h_ab, h_bc⟩
  · -- Part 2: Mod_{ZMod 2} ↪ Ab counterexample (Tor₁^ℤ(ZMod 2, ZMod 2) ≠ 0)
    dsimp only
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
    let L := ModuleCat.extendScalars (Int.castRingHom (ZMod 2))
    let twoHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
      ModuleCat.ofHom (2 • LinearMap.id)
    let projHom : ModuleCat.of ℤ ℤ ⟶ M :=
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
    let Kobj : ℕ → ModuleCat.{0} ℤ
      | 0 => ModuleCat.of ℤ ℤ
      | 1 => ModuleCat.of ℤ ℤ
      | _ + 2 => ModuleCat.of ℤ PUnit.{1}
    let Kd : ∀ n : ℕ, Kobj (n + 1) ⟶ Kobj n
      | 0 => twoHom
      | _ + 1 => 0
    let K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
      ChainComplex.of Kobj Kd (fun n => by cases n <;> simp [Kd])
    have hprojK : ∀ n, Projective (K.X n) := fun n => by
      cases n with
      | zero => exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
      | succ n' =>
        cases n' with
        | zero => exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
        | succ _ =>
          exact { factors := fun f e _ => ⟨0, by
            apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨⟩
            have h0 : (PUnit.unit : PUnit.{1}) = 0 := rfl
            rw [h0, map_zero, map_zero]⟩ }
    have hεd : Kd 0 ≫ projHom = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℤ)
      change (((2 : ℤ) * x : ℤ) : ZMod 2) = 0
      push_cast; exact mul_eq_zero_of_left (by decide) _
    let πK : K ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj M :=
      (ChainComplex.toSingle₀Equiv K M).symm ⟨projHom, hεd⟩
    have hEpi0 : Epi projHom :=
      (ModuleCat.epi_iff_surjective _).2 fun (z : ZMod 2) => ⟨(z.val : ℤ), by
        change ((z.val : ℤ) : ZMod 2) = z; simp⟩
    have hEx0 : (ShortComplex.mk (K.d 1 0) projHom hεd).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hdvd : (2 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      obtain ⟨y, rfl⟩ := hdvd
      exact ⟨y, by change (2 : ℤ) * y = 2 * y; rfl⟩
    have hExS : ∀ k : ℕ, (ShortComplex.mk (K.d (k + 2) (k + 1)) (K.d (k + 1) k) (K.d_comp_d _ _ _)).Exact := fun k => by
      rw [ShortComplex.moduleCat_exact_iff]
      cases k with
      | zero =>
        intro x hx
        refine ⟨0, ?_⟩
        change (0 : ℤ) = x
        change (2 : ℤ) * x = 0 at hx
        omega
      | succ k' =>
        intro x _
        exact ⟨0, Subsingleton.elim _ _⟩
    let R : ProjectiveResolution M :=
      { complex := K
        projective := hprojK
        π := πK
        quasiIso := ⟨fun n => by
          cases n with
          | zero =>
            rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
            · exact (ShortComplex.exact_and_epi_g_iff_of_iso
                (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
                  ((Category.id_comp _).trans (Category.comp_id _).symm)
                  ((Category.id_comp _).trans (Category.comp_id _).symm))).2
                ⟨hEx0, hEpi0⟩
            all_goals rfl
          | succ k =>
            rw [quasiIsoAt_iff_exactAt']
            · exact (HomologicalComplex.exactAt_iff_isZero_homology K (k + 1)).2
                (((ShortComplex.exact_iff_isZero_homology _).1 (hExS k)).of_iso
                  (K.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)))
            · exact ChainComplex.exactAt_succ_single_obj M k⟩ }
    haveI : L.Additive :=
      { map_add := fun {X Y} f g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
          change (L.map (f + g)).hom z = ((L.map f).hom + (L.map g).hom) z
          induction z using TensorProduct.induction_on with
          | zero => exact (map_zero _).trans (map_zero _).symm
          | tmul a b =>
            change a ⊗ₜ[ℤ] (f.hom b + g.hom b) = a ⊗ₜ[ℤ] f.hom b + a ⊗ₜ[ℤ] g.hom b
            exact TensorProduct.tmul_add _ _ _
          | add x y hx hy =>
            exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm) }
    intro Q hzeroQ
    let hE := L.mapHomotopyEquiv (ProjectiveResolution.homotopyEquiv R Q)
    have hzeroR : IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj R.complex).homology 1) :=
      hzeroQ.of_iso (hE.toHomologyIso 1)
    let LR := (L.mapHomologicalComplex (ComplexShape.down ℕ)).obj R.complex
    have hzeroS : IsZero (LR.sc' 2 1 0).homology :=
      hzeroR.of_iso (LR.homologyIsoSc' 2 1 0 (by simp) (by simp)).symm
    have hExLR : (LR.sc' 2 1 0).Exact := (ShortComplex.exact_iff_isZero_homology _).2 hzeroS
    have hmap_zero : (LR.sc' 2 1 0).g = 0 := by
      change L.map twoHom = 0
      have h2 : twoHom = 𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℤ)
        change (2 : ℤ) * x = x + x; omega
      rw [h2, L.map_add, L.map_id]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      change z + z = 0
      induction z using TensorProduct.induction_on with
      | zero => exact add_zero 0
      | tmul a b =>
        have h2a : ∀ v : ZMod 2, v + v = 0 := by decide
        have hab := TensorProduct.add_tmul (R := ℤ) a a b
        have ha0 : a + a = 0 := h2a a
        rw [ha0, TensorProduct.zero_tmul] at hab
        exact hab.symm
      | add x y hx hy =>
        calc (x + y) + (x + y) = (x + x) + (y + y) := by abel
          _ = 0 + 0 := congrArg₂ (· + ·) hx hy
          _ = 0 := add_zero 0
    have hf_zero : (LR.sc' 2 1 0).f = 0 := by
      change L.map (0 : ModuleCat.of ℤ PUnit.{1} ⟶ ModuleCat.of ℤ ℤ) = 0
      exact L.map_zero _ _
    let adj2 := ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod 2))
    let w0 : ↑(LR.sc' 2 1 0).X₂ := adj2.unit.app (ModuleCat.of ℤ ℤ) (1 : ℤ)
    rw [ShortComplex.moduleCat_exact_iff] at hExLR
    obtain ⟨w, hw⟩ := hExLR w0 (by rw [hmap_zero]; rfl)
    rw [hf_zero] at hw
    have hw' : (0 : ↑(LR.sc' 2 1 0).X₂) = w0 := by simpa using hw
    let p0 : ModuleCat.of ℤ ℤ ⟶
        (ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
      ModuleCat.homMk (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))) (fun r => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro (x : ℤ)
        change (r : ZMod 2) * (x : ZMod 2) = ((r * x : ℤ) : ZMod 2)
        exact (Int.cast_mul r x).symm)
    let g0 : (LR.sc' 2 1 0).X₂ ⟶ ModuleCat.of (ZMod 2) (ZMod 2) :=
      (adj2.homEquiv (ModuleCat.of ℤ ℤ) (ModuleCat.of (ZMod 2) (ZMod 2))).symm p0
    have hg1 : g0 w0 = (1 : ZMod 2) := by
      have h1 : (adj2.homEquiv (ModuleCat.of ℤ ℤ) (ModuleCat.of (ZMod 2) (ZMod 2)) g0) (1 : ℤ) = g0 w0 := rfl
      rw [← h1, Equiv.apply_symm_apply]
      change ((1 : ℤ) : ZMod 2) = (1 : ZMod 2)
      simp
    have h1_eq_0 : (0 : ZMod 2) = 1 := by
      have h := congrArg g0 hw'
      rw [map_zero] at h
      exact h.trans hg1
    exact one_ne_zero h1_eq_0.symm
