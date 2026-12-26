import Mathlib

/-!
# Equivariant Singular Chains and Group Cochain Double Complex

Source: https://mathoverflow.net/questions/310963

MathOverflow question 310963 sets up a spectral sequence for the equivariant
cohomology of a `G`-manifold `X` with coefficients in an abelian group `A`:
- Let `𝒞_n(X, A)` be the group of singular `n`-chains on `X` with coefficients
  in `A`, equipped with the `G`-module structure induced by the action of `G` on `X`.
- For any `G`-module `B`, the group cochains are defined by
  `𝒞^m(G, B) = Hom_G(F_m, B)`, where `⋯ → F_n → F_{n-1} → ⋯ → F_0 → ℤ → 0`
  is a projective `ℤ[G]`-resolution of the trivial `ℤ[G]`-module `ℤ`.

This statement formalizes the algebraic core of this construction for any
group `G`, any topological space `X` with a continuous `G`-action, any abelian
group `A`, and any complex `F` of projective `ℤ[G]`-modules (`MonoidAlgebra ℤ G`):
1. Singular `n`-chains `SingChain G X A n := C(stdSimplex ℝ (Fin (n + 1)), X) →₀ A`
   carry a canonical `ℤ[G]`-module structure induced by postcomposition with the
   `G`-action on `X`, and the alternating-face boundary map
   `singDiff n : SingChain G X A (n + 1) →ₗ[ℤ[G]] SingChain G X A n`
   is `ℤ[G]`-linear and satisfies `singDiff n ∘ singDiff (n + 1) = 0`.
2. For any chain complex `F` of `ℤ[G]`-modules (`d : F_{p+1} →ₗ[ℤ[G]] F_p`,
   `d² = 0`) and any `ℤ[G]`-module `B`, the group cochain complex
   `GrpCochain F B p := F_p →ₗ[ℤ[G]] B` with coboundary `δ φ = φ ∘ d` satisfies
   `δ ∘ δ = 0`. Moreover, when each `F_p` is projective over `ℤ[G]`, the functor
   `Hom_G(F_p, -)` is exact (maps any short exact sequence `0 → M₁ → M₂ → M₃ → 0`
   of `ℤ[G]`-modules to a short exact sequence of abelian groups).
3. Combining (1) and (2), `K^{p, q} := F_p →ₗ[ℤ[G]] SingChain G X A q` carries
   horizontal differential `d_h φ = φ ∘ d_F p` and vertical differential
   `d_v φ = singDiff q ∘ φ` satisfying `d_h² = 0`, `d_v² = 0`, and
   `d_h ∘ d_v = d_v ∘ d_h` (hence the sign-twisted `(-1)^p d_v` anticommutes with
   `d_h`), and preserves exactness for every short exact sequence
   `0 → A₁ → A₂ → A₃ → 0` of coefficient abelian groups.

What is not stated: the manifold hypothesis on `X`, Poincaré duality, the
convergence of the resulting spectral sequence, or its extension to generalized
cohomology theories.

Credit: @yhay81
-/

namespace OMA.S_mo_310963

open BigOperators

universe u

/-- Ring-group algebra `ℤ[G]`. -/
abbrev ZG (G : Type u) [Group G] := MonoidAlgebra ℤ G

/-- Standard topological `n`-simplex embedded in `Fin (n + 1) → ℝ`. -/
abbrev StdSimp (n : ℕ) := ↥(stdSimplex ℝ (Fin (n + 1)))

/-- The `i`-th face inclusion `Δ^n → Δ^{n+1}` inserting coordinate `0` at position `i`. -/
def faceMap (n : ℕ) (i : Fin (n + 2)) : C(StdSimp n, StdSimp (n + 1)) where
  toFun t :=
    ⟨Fin.insertNth i 0 t.1, by
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.succAboveCases i ?_ ?_ j
        · simp [Fin.insertNth_apply_same]
        · intro k; rw [Fin.insertNth_apply_succAbove]; exact t.2.1 k
      · rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_add]
        simp_rw [Fin.insertNth_apply_succAbove]
        exact t.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    refine Fin.succAboveCases i ?_ ?_ j
    · simpa [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ : StdSimp n => (0 : ℝ))
    · intro k
      have hk : Continuous (fun a : StdSimp n => a.val k) := (continuous_apply k).comp continuous_subtype_val
      simpa [Fin.insertNth_apply_succAbove] using hk

/-- Singular `n`-simplex in `X`. -/
abbrev SingSimp (X : Type u) [TopologicalSpace X] (n : ℕ) := C(StdSimp n, X)

/-- Left action of `G` on singular `n`-simplices by postcomposition. -/
def actSimp {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (n : ℕ) (g : G) (σ : SingSimp X n) : SingSimp X n :=
  ⟨fun t => g • σ t, (continuous_const_smul g).comp σ.continuous⟩

/-- Singular `n`-chains on `X` with coefficients in an abelian group `A`. -/
abbrev SingChain (X A : Type u) [TopologicalSpace X] [AddCommGroup A] (n : ℕ) :=
  SingSimp X n →₀ A

/-- Canonical `ℤ[G]`-module structure on `SingChain X A n` induced by the `G`-action on `X`. -/
noncomputable def singChainZGModule (G X A : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [AddCommGroup A] (n : ℕ) :
    Module (ZG G) (SingChain X A n) where
  smul r c := r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp n g) c
  one_smul c := by
    change (Finsupp.single (1 : G) (1 : ℤ)).sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) = c
    rw [Finsupp.sum_single_index (by simp)]
    simp only [one_smul]
    have hid : actSimp (G := G) (X := X) n (1 : G) = id := by
      funext σ; ext t; change (1 : G) • σ t = σ t; exact one_smul G (σ t)
    rw [hid]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, ha, hb]
    | single σ a => simp [Finsupp.mapDomain_single]
  mul_smul r s c := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      change (0 * s).coeff.sum _ = (0 : ZG G).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) _)
      rw [zero_mul]; change (0 : G →₀ ℤ).sum _ = (0 : G →₀ ℤ).sum _
      rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index]
    | add r₁ r₂ h₁ h₂ =>
      change ((r₁ + r₂) * s).coeff.sum _ = (r₁ + r₂).coeff.sum _
      rw [add_mul]
      have hadd1 : (r₁ * s + r₂ * s).coeff = (r₁ * s).coeff + (r₂ * s).coeff := rfl
      have hadd2 : (r₁ + r₂).coeff = r₁.coeff + r₂.coeff := rfl
      rw [hadd1, hadd2,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
      exact congrArg₂ (· + ·) h₁ h₂
    | single g₁ z₁ =>
      induction s using MonoidAlgebra.induction_linear with
      | zero =>
        change (MonoidAlgebra.single g₁ z₁ * 0).coeff.sum _ =
          (MonoidAlgebra.single g₁ z₁).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) ((0 : ZG G).coeff.sum _))
        rw [mul_zero]
        change (0 : G →₀ ℤ).sum _ = (Finsupp.single g₁ z₁).sum (fun g z => z • Finsupp.mapDomain (actSimp n g) ((0 : G →₀ ℤ).sum _))
        rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp)]
        simp
      | add s₁ s₂ h₁ h₂ =>
        change (MonoidAlgebra.single g₁ z₁ * (s₁ + s₂)).coeff.sum _ =
          (MonoidAlgebra.single g₁ z₁).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) ((s₁ + s₂).coeff.sum _))
        rw [mul_add]
        have hadd1 : (MonoidAlgebra.single g₁ z₁ * s₁ + MonoidAlgebra.single g₁ z₁ * s₂).coeff =
            (MonoidAlgebra.single g₁ z₁ * s₁).coeff + (MonoidAlgebra.single g₁ z₁ * s₂).coeff := rfl
        have hadd2 : (s₁ + s₂).coeff = s₁.coeff + s₂.coeff := rfl
        rw [hadd1, hadd2,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
        change _ = (Finsupp.single g₁ z₁).sum _
        rw [Finsupp.sum_single_index (by simp), Finsupp.mapDomain_add, smul_add]
        have h₁' : (MonoidAlgebra.single g₁ z₁ * s₁).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) =
            z₁ • Finsupp.mapDomain (actSimp n g₁) (s₁.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c)) := by
          change _ = (Finsupp.single g₁ z₁).sum _ at h₁
          rwa [Finsupp.sum_single_index (by simp)] at h₁
        have h₂' : (MonoidAlgebra.single g₁ z₁ * s₂).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) =
            z₁ • Finsupp.mapDomain (actSimp n g₁) (s₂.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c)) := by
          change _ = (Finsupp.single g₁ z₁).sum _ at h₂
          rwa [Finsupp.sum_single_index (by simp)] at h₂
        exact congrArg₂ (· + ·) h₁' h₂'
      | single g₂ z₂ =>
        have hmul : MonoidAlgebra.single g₁ z₁ * MonoidAlgebra.single g₂ z₂ =
            MonoidAlgebra.single (g₁ * g₂) (z₁ * z₂) := MonoidAlgebra.single_mul_single g₁ g₂ z₁ z₂
        change (MonoidAlgebra.single g₁ z₁ * MonoidAlgebra.single g₂ z₂).coeff.sum _ =
          (Finsupp.single g₁ z₁).sum (fun g z => z • Finsupp.mapDomain (actSimp n g) ((Finsupp.single g₂ z₂).sum _))
        rw [hmul]
        change (Finsupp.single (g₁ * g₂) (z₁ * z₂)).sum _ = _
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        have hmap : ∀ (g : G) (z : ℤ) (a : SingChain X A n),
            Finsupp.mapDomain (actSimp n g) (z • a) = z • Finsupp.mapDomain (actSimp n g) a := by
          intro g z a
          induction a using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ ha₁ ha₂ => simp [smul_add, Finsupp.mapDomain_add, ha₁, ha₂]
          | single σ x => simp [Finsupp.smul_single, Finsupp.mapDomain_single]
        rw [hmap, smul_smul, ← Finsupp.mapDomain_comp]
        have hcomp : (actSimp (G := G) (X := X) n g₁) ∘ (actSimp (G := G) (X := X) n g₂) =
            actSimp (G := G) (X := X) n (g₁ * g₂) := by
          funext σ; ext t; change g₁ • (g₂ • σ t) = (g₁ * g₂) • σ t; exact (mul_smul g₁ g₂ (σ t)).symm
        rw [hcomp]
  smul_zero r := by
    change r.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) (0 : SingChain X A n)) = 0
    simp
  smul_add r c₁ c₂ := by
    change r.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) (c₁ + c₂)) =
      r.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c₁) +
      r.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c₂)
    simp_rw [Finsupp.mapDomain_add, smul_add]
    exact Finsupp.sum_add
  add_smul r s c := by
    change (r + s).coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) =
      r.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) +
      s.coeff.sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c)
    have hadd : (r + s).coeff = r.coeff + s.coeff := rfl
    rw [hadd]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)
  zero_smul c := by
    change (0 : G →₀ ℤ).sum (fun g z => z • Finsupp.mapDomain (actSimp n g) c) = 0
    exact Finsupp.sum_zero_index

/-- Alternating-face boundary map `∂_n : C_{n+1}(X, A) →ₗ[ℤ[G]] C_n(X, A)`. -/
noncomputable def singDiff (G X A : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [AddCommGroup A] (n : ℕ) :
    @LinearMap (ZG G) (ZG G) _ _ (RingHom.id (ZG G))
      (SingChain X A (n + 1)) (SingChain X A n) _ _
      (singChainZGModule G X A (n + 1)) (singChainZGModule G X A n) := by
  letI := singChainZGModule G X A (n + 1)
  letI := singChainZGModule G X A n
  let bd : SingChain X A (n + 1) →+ SingChain X A n :=
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (Finsupp.mapDomain.addMonoidHom fun σ : SingSimp X (n + 1) => σ.comp (faceMap n i))
  exact
    { toAddHom := bd.toAddHom
      map_smul' := fun r c => by
        dsimp only [RingHom.id_apply]
        change bd (r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp (n + 1) g) c) =
          r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp n g) (bd c)
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun g _ => ?_
        rw [map_zsmul]; congr 1
        dsimp only [bd]
        have hsum : ∀ (s : Finset (Fin (n + 2))) (g : Fin (n + 2) → SingChain X A (n + 1) →+ SingChain X A n)
            (x : SingChain X A (n + 1)), (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
          intro s g x; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]
        rw [hsum, hsum]
        have hmap : ∀ (x : SingChain X A n),
            Finsupp.mapDomain (actSimp n g) x = (Finsupp.mapDomain.addMonoidHom (actSimp n g)) x := fun _ => rfl
        rw [hmap, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [AddMonoidHom.smul_apply, map_zsmul]; congr 1
        change Finsupp.mapDomain (fun σ : SingSimp X (n + 1) => σ.comp (faceMap n i)) (Finsupp.mapDomain (actSimp (n + 1) g) c) =
          Finsupp.mapDomain (actSimp n g) (Finsupp.mapDomain (fun σ : SingSimp X (n + 1) => σ.comp (faceMap n i)) c)
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl }

/-- A non-negatively graded chain complex of `ℤ[G]`-modules. -/
structure ZGChain (G : Type u) [Group G] where
  obj : ℕ → Type u
  instAdd : ∀ n, AddCommGroup (obj n)
  instMod : ∀ n, @Module (ZG G) (obj n) _ (instAdd n).toAddCommMonoid
  d : ∀ n : ℕ, @LinearMap (ZG G) (ZG G) _ _ (RingHom.id (ZG G)) (obj (n + 1)) (obj n) (instAdd (n + 1)).toAddCommMonoid (instAdd n).toAddCommMonoid (instMod (n + 1)) (instMod n)
  d_sq : ∀ (n : ℕ) (x : obj (n + 2)), d n (d (n + 1) x) = 0

/-- Group cochains `C^p(G, B) := Hom_{ℤ[G]}(F_p, B)`. -/
abbrev GrpCochain (G : Type u) [Group G] (F : ZGChain G) (B : Type u) [AddCommGroup B] [Module (ZG G) B] (p : ℕ) :=
  @LinearMap (ZG G) (ZG G) _ _ (RingHom.id (ZG G)) (F.obj p) B (F.instAdd p).toAddCommMonoid _ (F.instMod p) _

/-- Horizontal coboundary `d_h : Hom_G(F_p, B) →+ Hom_G(F_{p+1}, B)` given by precomposition with `F.d p`. -/
noncomputable def cochainDiff (G : Type u) [Group G] (F : ZGChain G) (B : Type u) [AddCommGroup B] [Module (ZG G) B] (p : ℕ) :
    GrpCochain G F B p →+ GrpCochain G F B (p + 1) where
  toFun φ := by
    letI := F.instAdd p; letI := F.instMod p
    letI := F.instAdd (p + 1); letI := F.instMod (p + 1)
    exact φ.comp (F.d p)
  map_zero' := by
    letI := F.instAdd p; letI := F.instMod p
    letI := F.instAdd (p + 1); letI := F.instMod (p + 1)
    ext x; simp
  map_add' φ ψ := by
    letI := F.instAdd p; letI := F.instMod p
    letI := F.instAdd (p + 1); letI := F.instMod (p + 1)
    ext x; simp

/-- Vertical differential `d_v : Hom_G(F_p, C_{q+1}(X, A)) →+ Hom_G(F_p, C_q(X, A))` given by postcomposition with `singDiff`. -/
noncomputable def vertDiff (G X A : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [AddCommGroup A] (F : ZGChain G) (p q : ℕ) :
    @GrpCochain G _ F (SingChain X A (q + 1)) _ (singChainZGModule G X A (q + 1)) p →+
    @GrpCochain G _ F (SingChain X A q) _ (singChainZGModule G X A q) p := by
  letI := F.instAdd p; letI := F.instMod p
  letI := singChainZGModule G X A (q + 1); letI := singChainZGModule G X A q
  exact
    { toFun := fun φ => (singDiff G X A q).comp φ
      map_zero' := by ext x; simp
      map_add' := fun φ ψ => by ext x; simp }

/-- Coefficient-induced `ℤ[G]`-linear map on singular chains. -/
noncomputable def mapCoeff (G X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (q : ℕ) :
    @LinearMap (ZG G) (ZG G) _ _ (RingHom.id (ZG G))
      (SingChain X A q) (SingChain X B q) _ _
      (singChainZGModule G X A q) (singChainZGModule G X B q) := by
  letI := singChainZGModule G X A q; letI := singChainZGModule G X B q
  exact
    { toAddHom := (Finsupp.mapRange.addMonoidHom f).toAddHom
      map_smul' := fun r c => by
        dsimp only [RingHom.id_apply]
        change Finsupp.mapRange f f.map_zero (r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp q g) c) =
          r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp q g) (Finsupp.mapRange f f.map_zero c)
        have hmr : (Finsupp.mapRange.addMonoidHom f) (r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp q g) c) =
            r.coeff.sum fun g z => (Finsupp.mapRange.addMonoidHom f) (z • Finsupp.mapDomain (actSimp q g) c) :=
          map_finsuppSum (Finsupp.mapRange.addMonoidHom f) r.coeff _
        change (Finsupp.mapRange.addMonoidHom f) (r.coeff.sum fun g z => z • Finsupp.mapDomain (actSimp q g) c) = _
        rw [hmr]; clear hmr
        refine Finsupp.sum_congr fun g _ => ?_
        rw [map_zsmul]; congr 1
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ =>
          change Finsupp.mapRange f f.map_zero (Finsupp.mapDomain (actSimp q g) (c₁ + c₂)) =
            Finsupp.mapDomain (actSimp q g) (Finsupp.mapRange f f.map_zero (c₁ + c₂))
          rw [Finsupp.mapDomain_add, Finsupp.mapRange_add f.map_add,
            Finsupp.mapRange_add f.map_add, Finsupp.mapDomain_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single σ a =>
          simp [Finsupp.mapDomain_single, Finsupp.mapRange_single] }

theorem main : ∀ (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (F : ZGChain G), (∀ (A : Type u) [AddCommGroup A] (n : ℕ) (c : SingChain X A (n + 2)), singDiff G X A n (singDiff G X A (n + 1) c) = 0) ∧ (∀ (B : Type u) [AddCommGroup B] [Module (ZG G) B] (p : ℕ) (φ : GrpCochain G F B p), cochainDiff G F B (p + 1) (cochainDiff G F B p φ) = 0) ∧ (∀ (A : Type u) [AddCommGroup A] (p q : ℕ) (φ : @GrpCochain G _ F (SingChain X A (q + 1)) _ (singChainZGModule G X A (q + 1)) p), @cochainDiff G _ F (SingChain X A q) _ (singChainZGModule G X A q) p (vertDiff G X A F p q φ) = vertDiff G X A F (p + 1) q (@cochainDiff G _ F (SingChain X A (q + 1)) _ (singChainZGModule G X A (q + 1)) p φ)) ∧ (∀ (p q : ℕ), letI := F.instAdd p; letI := F.instMod p; ∀ (_hP : Module.Projective (ZG G) (F.obj p)) (A₁ A₂ A₃ : Type u) [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] (i : A₁ →+ A₂) (π : A₂ →+ A₃), Function.Injective i → Function.Surjective π → i.range = π.ker → letI := singChainZGModule G X A₁ q; letI := singChainZGModule G X A₂ q; letI := singChainZGModule G X A₃ q; let postI : GrpCochain G F (SingChain X A₁ q) p →+ GrpCochain G F (SingChain X A₂ q) p := { toFun := fun φ => (mapCoeff G X i q).comp φ, map_zero' := by ext x; simp, map_add' := fun _ _ => by ext x; simp }; let postP : GrpCochain G F (SingChain X A₂ q) p →+ GrpCochain G F (SingChain X A₃ q) p := { toFun := fun φ => (mapCoeff G X π q).comp φ, map_zero' := by ext x; simp, map_add' := fun _ _ => by ext x; simp }; Function.Injective postI ∧ Function.Surjective postP ∧ postI.range = postP.ker) := by sorry

end OMA.S_mo_310963
