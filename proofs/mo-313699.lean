import OMAStatements.S_mo_313699

namespace OMA.P_mo_313699
open OMA.S_mo_313699
open CategoryTheory CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Type}

/-- The structure sheaf of the point z. -/
noncomputable def dl (z : Y) : QC k Y := fun y => ModuleCat.of k (PLift (y = z) →₀ k)

/-- Its generator. -/
noncomputable def ez (z : Y) : (dl (k := k) z z : ModuleCat.{0} k) :=
  (Finsupp.single ⟨rfl⟩ 1 : PLift (z = z) →₀ k)

theorem ez_ne (z : Y) : ez (k := k) z ≠ 0 := by
  intro h
  exact one_ne_zero (Finsupp.single_eq_zero.1 (show (Finsupp.single ⟨rfl⟩ 1 : PLift (z = z) →₀ k) = 0
    from h))

/-- Transport between fibres. -/
def trL (M : QC k Y) {y z : Y} (h : y = z) : M z →ₗ[k] M y := by
  subst h
  exact LinearMap.id

theorem trL_rfl (M : QC k Y) (z : Y) (m : M z) : trL M rfl m = m := rfl

/-- The map from the point sheaf given by an element of the fibre. -/
noncomputable def hat (M : QC k Y) (z : Y) (m : M z) : dl z ⟶ M := fun y =>
  ModuleCat.ofHom (Finsupp.linearCombination k (fun h : PLift (y = z) => trL M h.down m))

theorem hat_ez (M : QC k Y) (z : Y) (m : M z) : (hat M z m z).hom (ez z) = m := by
  change Finsupp.linearCombination k (fun h : PLift (z = z) => trL M h.down m)
    (Finsupp.single ⟨rfl⟩ 1) = m
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem dl_ext {z : Y} {N : QC k Y} (g h : dl z ⟶ N)
    (e : (g z).hom (ez z) = (h z).hom (ez z)) : g = h := by
  funext y
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  rintro ⟨hy⟩ c
  subst hy
  have h1 : (Finsupp.single ⟨rfl⟩ c : PLift (y = y) →₀ k) = c • Finsupp.single ⟨rfl⟩ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1]
  refine ((g y).hom.map_smul c _).trans (Eq.trans ?_ ((h y).hom.map_smul c _).symm)
  exact congrArg (fun t => c • t) e

theorem dl_zero {y z : Y} (h : y ≠ z) (w : (dl (k := k) z y : ModuleCat.{0} k)) : w = 0 := by
  have : ∀ w : PLift (y = z) →₀ k, w = 0 := fun w => Finsupp.ext fun a => absurd a.down h
  exact this w

/-! ### Every sheaf is a coproduct of point sheaves -/

noncomputable def cof (M : QC k Y) {ι : Y → Type} (b : ∀ y, Module.Basis (ι y) k (M y)) :
    Cofan (fun j : Σ y, ι y => dl (k := k) j.1) :=
  Cofan.mk M (fun j => hat M j.1 (b j.1 j.2))

noncomputable def isCol (M : QC k Y) {ι : Y → Type} (b : ∀ y, Module.Basis (ι y) k (M y)) :
    IsColimit (cof M b) :=
  Cofan.IsColimit.mk _
    (fun t y => ModuleCat.ofHom ((b y).constr k (fun i => (t.inj ⟨y, i⟩ y).hom (ez y))))
    (by
      rintro t ⟨y, i⟩
      apply dl_ext
      change (b y).constr k _ ((hat M y (b y i) y).hom (ez y)) = _
      rw [hat_ez, Module.Basis.constr_basis])
    (by
      intro t m hm
      funext y
      apply ModuleCat.hom_ext
      apply (b y).ext
      intro i
      have h1 := congrArg (fun g => (g y).hom (ez y)) (hm ⟨y, i⟩)
      have h2 : (m y).hom ((hat M y (b y i) y).hom (ez y)) = (t.inj ⟨y, i⟩ y).hom (ez y) := h1
      rw [hat_ez] at h2
      refine h2.trans ?_
      change _ = (b y).constr k _ (b y i)
      rw [Module.Basis.constr_basis])

section functor
variable (F : QC k Y ⥤ QC k X)

theorem jointly_epi [PreservesColimitsOfSize.{0, 0} F] (M : QC k Y) {ι : Y → Type}
    (b : ∀ y, Module.Basis (ι y) k (M y)) {W : QC k X} (g h : F.obj M ⟶ W)
    (e : ∀ y i, F.map (hat M y (b y i)) ≫ g = F.map (hat M y (b y i)) ≫ h) : g = h :=
  (isColimitOfPreserves F (isCol M b)).hom_ext (fun ⟨⟨y, i⟩⟩ => e y i)

theorem mem_span [PreservesColimitsOfSize.{0, 0} F] (M : QC k Y) {ι : Y → Type}
    (b : ∀ y, Module.Basis (ι y) k (M y)) (x : X) (w : (F.obj M x : ModuleCat.{0} k)) :
    w ∈ ⨆ j : Σ y, ι y, LinearMap.range (F.map (hat M j.1 (b j.1 j.2)) x).hom := by
  let S : ∀ x, Submodule k (F.obj M x) := fun x =>
    ⨆ j : Σ y, ι y, LinearMap.range (F.map (hat M j.1 (b j.1 j.2)) x).hom
  let W : QC k X := fun x => ModuleCat.of k (F.obj M x ⧸ S x)
  let g : F.obj M ⟶ W := fun x => ModuleCat.ofHom (S x).mkQ
  let h : F.obj M ⟶ W := fun x => ModuleCat.ofHom 0
  have e : g = h := by
    apply jointly_epi F M b
    intro y i
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (S x).mkQ ((F.map (hat M y (b y i)) x).hom v) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_iSup_of_mem (⟨y, i⟩ : Σ y, ι y) ⟨v, rfl⟩
  have h1 := congrArg (fun t => (t x).hom w) e
  exact (Submodule.Quotient.mk_eq_zero (S x)).1 h1

variable {F} (hF : IsLin F)
include hF

theorem map_smul_hom {M N : QC k Y} (c : k) (g h : M ⟶ N) (e : h = fun y => c • g y) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) : (F.map h x).hom w = c • (F.map g x).hom w := by
  subst e
  rw [hF.2 M N c g x]
  rfl

theorem map_add_hom {M N : QC k Y} (g g' h : M ⟶ N) (e : h = fun y => g y + g' y) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) :
    (F.map h x).hom w = (F.map g x).hom w + (F.map g' x).hom w := by
  subst e
  rw [hF.1 M N g g' x]
  rfl

omit hF in
theorem map_comp_hom {M N K : QC k Y} (g : M ⟶ N) (g' : N ⟶ K) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) :
    (F.map (g ≫ g') x).hom w = (F.map g' x).hom ((F.map g x).hom w) := by
  rw [F.map_comp]; rfl

omit hF in
theorem map_id_hom {M : QC k Y} (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) : (F.map (𝟙 M) x).hom w = w := by
  rw [F.map_id]; rfl

/-! ### The point attached to x -/

/-- The structure sheaf. -/
noncomputable abbrev US (k : Type) [Field k] (Y : Type) : QC k Y := fun _ => ModuleCat.of k k

open Classical in
/-- The projection of the structure sheaf to the point z. -/
noncomputable def rt (z : Y) : US k Y ⟶ dl z := fun y =>
  ModuleCat.ofHom (if h : y = z then (Finsupp.lsingle ⟨h⟩ : k →ₗ[k] (PLift (y = z) →₀ k)) else 0)

open Classical in
omit hF in
theorem rt_one (z : Y) : (rt (k := k) z z).hom (1 : k) = ez z := by
  change (dite _ _ _ : k →ₗ[k] (PLift (z = z) →₀ k)) 1 = _
  rw [dif_pos rfl]
  rfl

theorem pointx [PreservesColimitsOfSize.{0, 0} F] (e : F.obj (US k Y) ≅ US k X) (x : X) :
    ∃ (z : Y) (v : (F.obj (dl z) x : ModuleCat.{0} k)), v ≠ 0 ∧ (∀ w, ∃ c : k, w = c • v) ∧
      ∀ z', z' ≠ z → ∀ w : (F.obj (dl z') x : ModuleCat.{0} k), w = 0 := by
  let L : (F.obj (US k Y) x : ModuleCat.{0} k) →ₗ[k] k := (e.hom x).hom
  let L' : k →ₗ[k] (F.obj (US k Y) x : ModuleCat.{0} k) := (e.inv x).hom
  have hL : ∀ w, L' (L w) = w := fun w => congrArg (fun t => (t x).hom w) e.hom_inv_id
  have hL' : ∀ c, L (L' c) = c := fun c => congrArg (fun t => (t x).hom c) e.inv_hom_id
  have Linj : Function.Injective L := Function.LeftInverse.injective hL
  let u : ∀ z : Y, dl z ⟶ US k Y := fun z => hat (US k Y) z (1 : k)
  have hur : ∀ z, u z ≫ rt z = 𝟙 _ := by
    intro z
    apply dl_ext
    change (rt z z).hom ((hat (US k Y) z (1 : k) z).hom (ez z)) = ez z
    rw [hat_ez, rt_one]
  have hur' : ∀ z z', z ≠ z' → u z ≫ rt z' = fun y => (0 : k) • (u z ≫ rt z') y := by
    intro z z' h
    apply dl_ext
    exact (dl_zero h _).trans (dl_zero h _).symm
  have uinj : ∀ z (w : (F.obj (dl z) x : ModuleCat.{0} k)),
      (F.map (rt z) x).hom ((F.map (u z) x).hom w) = w := by
    intro z w
    rw [← map_comp_hom, hur, map_id_hom]
  have uzero : ∀ z z', z ≠ z' → ∀ (w : (F.obj (dl z) x : ModuleCat.{0} k)),
      (F.map (rt z') x).hom ((F.map (u z) x).hom w) = 0 := by
    intro z z' h w
    rw [← map_comp_hom, map_smul_hom hF 0 _ _ (hur' z z' h), zero_smul]
  have line : ∀ p q : (F.obj (US k Y) x : ModuleCat.{0} k), p ≠ 0 → ∃ c : k, q = c • p := by
    intro p q hp
    have hp' : L p ≠ 0 := fun h => hp (Linj (by rw [h, map_zero]))
    refine ⟨L q / L p, Linj ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp']
  obtain ⟨z, v, hv⟩ : ∃ (z : Y) (v : (F.obj (dl z) x : ModuleCat.{0} k)), v ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := mem_span F (US k Y) (fun _ => Module.Basis.singleton Unit k) x (L' 1)
    have h2 : (⨆ j : Σ _ : Y, Unit, LinearMap.range (F.map (hat (US k Y) j.1
        ((Module.Basis.singleton Unit k) j.2)) x).hom) ≤ ⊥ := by
      refine iSup_le ?_
      rintro ⟨y, i⟩ _ ⟨w, rfl⟩
      rw [hc y w, map_zero]
      exact Submodule.zero_mem _
    have h3 : L' 1 = 0 := (Submodule.mem_bot k).1 (h2 h1)
    have h4 := hL' 1
    rw [h3, map_zero] at h4
    exact zero_ne_one h4
  have hav : (F.map (u z) x).hom v ≠ 0 := by
    intro h
    apply hv
    rw [← uinj z v, h, map_zero]
  refine ⟨z, v, hv, ?_, ?_⟩
  · intro w
    obtain ⟨c, hc⟩ := line _ ((F.map (u z) x).hom w) hav
    refine ⟨c, ?_⟩
    rw [← uinj z w, hc, map_smul, uinj]
  · intro z' hz w
    obtain ⟨c, hc⟩ := line _ ((F.map (u z') x).hom w) hav
    rw [← uinj z' w, hc, map_smul, uzero z z' hz.symm, smul_zero]

/-! ### The comparison isomorphism -/

omit hF in
theorem hat_nat {M N : QC k Y} (g : M ⟶ N) (z : Y) (m : M z) :
    hat M z m ≫ g = hat N z ((g z).hom m) := by
  apply dl_ext
  change (g z).hom ((hat M z m z).hom (ez z)) = _
  rw [hat_ez, hat_ez]

variable {f : X → Y} (v : ∀ x, (F.obj (dl (f x)) x : ModuleCat.{0} k))

noncomputable def rhoL (M : QC k Y) (x : X) : M (f x) →ₗ[k] (F.obj M x : ModuleCat.{0} k) where
  toFun m := (F.map (hat M (f x) m) x).hom (v x)
  map_add' m n := by
    apply map_add_hom hF
    apply dl_ext
    rw [hat_ez]
    change _ = (hat M (f x) m (f x)).hom (ez _) + (hat M (f x) n (f x)).hom (ez _)
    rw [hat_ez, hat_ez]
  map_smul' c m := by
    apply map_smul_hom hF
    apply dl_ext
    rw [hat_ez]
    change _ = c • (hat M (f x) m (f x)).hom (ez _)
    rw [hat_ez]

theorem rhoL_apply (M : QC k Y) (x : X) (m : M (f x)) :
    rhoL hF v M x m = (F.map (hat M (f x) m) x).hom (v x) := rfl

open Classical in
/-- The map from M to a point sheaf given by a functional on the fibre. -/
noncomputable def dualMap (M : QC k Y) (z : Y) (l : M z →ₗ[k] k) : M ⟶ dl z := fun y =>
  ModuleCat.ofHom (if h : y = z then
    (Finsupp.lsingle ⟨h⟩ : k →ₗ[k] (PLift (y = z) →₀ k)) ∘ₗ l ∘ₗ trL M h.symm else 0)

open Classical in
omit hF in
theorem dualMap_apply (M : QC k Y) (z : Y) (l : M z →ₗ[k] k) (m : M z) :
    (dualMap M z l z).hom m = l m • ez z := by
  have h1 : (dualMap M z l z).hom m = (Finsupp.single ⟨rfl⟩ (l m) : PLift (z = z) →₀ k) := by
    change (dite _ _ _ : M z →ₗ[k] (PLift (z = z) →₀ k)) m = _
    rw [dif_pos rfl]
    rfl
  refine h1.trans ?_
  change _ = l m • (Finsupp.single ⟨rfl⟩ 1 : PLift (z = z) →₀ k)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem rho_inj (hv : ∀ x, v x ≠ 0) (M : QC k Y) (x : X) :
    Function.Injective (rhoL hF v M x) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  rw [← Module.forall_dual_apply_eq_zero_iff k m]
  intro l
  have h1 : hat M (f x) m ≫ dualMap M (f x) l = fun y => l m • (𝟙 (dl (f x)) : dl (f x) ⟶ _) y := by
    apply dl_ext
    change (dualMap M (f x) l (f x)).hom ((hat M (f x) m (f x)).hom (ez _)) = l m • ez _
    rw [hat_ez, dualMap_apply]
  have h2 := map_smul_hom hF (l m) _ _ h1 x (v x)
  rw [map_comp_hom, map_id_hom, ← rhoL_apply hF v, hm, map_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right (hv x)

theorem rho_surj [PreservesColimitsOfSize.{0, 0} F]
    (h1 : ∀ x (w : (F.obj (dl (f x)) x : ModuleCat.{0} k)), ∃ c : k, w = c • v x)
    (h0 : ∀ x z', z' ≠ f x → ∀ w : (F.obj (dl z') x : ModuleCat.{0} k), w = 0)
    (M : QC k Y) (x : X) : Function.Surjective (rhoL hF v M x) := by
  intro w
  have hw := mem_span F M (fun y => Module.Basis.ofVectorSpace k (M y)) x w
  have hle : (⨆ j : Σ y, Module.Basis.ofVectorSpaceIndex k (M y), LinearMap.range
      (F.map (hat M j.1 (Module.Basis.ofVectorSpace k (M j.1) j.2)) x).hom) ≤
      LinearMap.range (rhoL hF v M x) := by
    refine iSup_le ?_
    rintro ⟨y, i⟩ _ ⟨w, rfl⟩
    by_cases hy : y = f x
    · subst hy
      obtain ⟨c, rfl⟩ := h1 x w
      rw [map_smul]
      exact Submodule.smul_mem _ _ ⟨Module.Basis.ofVectorSpace k (M (f x)) i, rfl⟩
    · rw [h0 x y hy w, map_zero]
      exact Submodule.zero_mem _
  exact hle hw

theorem exists_iso [PreservesColimitsOfSize.{0, 0} F] (e : F.obj (US k Y) ≅ US k X) :
    ∃ f : X → Y, Nonempty (F ≅ pull k f) := by
  choose f v hv h1 h0 using pointx hF e
  refine ⟨f, ⟨(NatIso.ofComponents (F := pull k f) (G := F) (fun M => Pi.isoMk (fun x =>
    (LinearEquiv.ofBijective (rhoL hF v M x)
      ⟨rho_inj hF v hv M x, rho_surj hF v h1 h0 M x⟩).toModuleIso)) ?_).symm⟩⟩
  intro M N g
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (F.map (hat N (f x) ((g (f x)).hom m)) x).hom (v x) =
    (F.map g x).hom ((F.map (hat M (f x) m) x).hom (v x))
  exact (congrArg (fun t => (F.map t x).hom (v x)) (hat_nat g (f x) m)).symm.trans
    (map_comp_hom _ _ x (v x))

end functor

theorem pull_inj {f g : X → Y} (t : pull k f ≅ pull k g) : f = g := by
  funext x
  by_contra h
  apply ez_ne (k := k) (f x)
  have h1 : (t.inv.app (dl (f x)) x).hom ((t.hom.app (dl (f x)) x).hom (ez (f x))) = ez (f x) := by
    have := congrArg (fun s => (s.app (dl (f x)) x).hom (ez (f x))) t.hom_inv_id
    exact this
  rw [← h1]
  have h2 : (t.hom.app (dl (f x)) x).hom (ez (f x)) = 0 :=
    dl_zero (k := k) (y := g x) (z := f x) (fun h' => h h'.symm) _
  rw [h2, map_zero]
  rfl

open Classical in
theorem aut_trivial (f : X → Y) (a : pull k f ≅ pull k f) (h : a.hom.app (US k Y) = 𝟙 _) :
    a = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let t : US k Y ⟶ M := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton k _
    (if h : y = f x then trL M h m else 0))
  have ht : (t (f x)).hom (1 : k) = m := by
    change (1 : k) • (dite _ _ _ : M (f x)) = m
    rw [one_smul, dif_pos rfl]
    rfl
  have h1 := congrArg (fun s => (s x).hom (1 : k)) (a.hom.naturality t)
  have h2 : (a.hom.app M x).hom ((t (f x)).hom (1 : k)) =
      (t (f x)).hom ((a.hom.app (US k Y) x).hom (1 : k)) := h1
  rw [h, ht] at h2
  exact h2.trans ht

theorem pull_lin (f : X → Y) : IsLin (pull k f) := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem pull_colim (f : X → Y) : PreservesColimitsOfSize.{0, 0} (pull k f) := by
  refine ⟨fun {J} _ => ⟨fun {K} => ?_⟩⟩
  let c : ∀ y : Y, Cocone (K ⋙ Pi.eval (fun _ : Y => ModuleCat.{0} k) y) := fun y => colimit.cocone _
  have hc : IsColimit (pi.coconeOfCoconeCompEval c) :=
    pi.coconeOfCoconeEvalIsColimit fun y => colimit.isColimit _
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  exact
    { desc := fun s x => (colimit.isColimit (K ⋙ Pi.eval (fun _ : Y => ModuleCat.{0} k) (f x))).desc
        ⟨s.pt x, { app := fun j => s.ι.app j x
                   naturality := fun i j g => congrFun (s.ι.naturality g) x }⟩
      fac := fun s j => by
        funext x
        exact (colimit.isColimit (K ⋙ Pi.eval (fun _ : Y => ModuleCat.{0} k) (f x))).fac _ j
      uniq := fun s m w => by
        funext x
        exact (colimit.isColimit (K ⋙ Pi.eval (fun _ : Y => ModuleCat.{0} k) (f x))).uniq
          ⟨s.pt x, { app := fun j => s.ι.app j x
                     naturality := fun i j g => congrFun (s.ι.naturality g) x }⟩ (m x)
          (fun j => congrFun (w j) x) }

end OMA.P_mo_313699

theorem OMA.solution : type_of% @OMA.S_mo_313699.main := by
  intro k _ X Y
  refine ⟨?_, ?_, ?_⟩
  · rintro F hF hc ⟨e⟩
    obtain ⟨f, ⟨i⟩⟩ := OMA.P_mo_313699.exists_iso hF e
    refine ⟨f, ⟨i⟩, ?_⟩
    rintro g ⟨j⟩
    exact OMA.P_mo_313699.pull_inj (j.symm.trans i)
  · intro f a h
    exact OMA.P_mo_313699.aut_trivial f a h
  · intro f
    exact ⟨OMA.P_mo_313699.pull_lin f, OMA.P_mo_313699.pull_colim f, ⟨CategoryTheory.Iso.refl _⟩⟩
