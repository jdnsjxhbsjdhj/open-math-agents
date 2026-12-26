import OMAStatements.S_mo_271521
import Mathlib

open CategoryTheory OMA.S_mo_271521

private lemma negId_iff (C : Type u) [Category.{v} C] [Preadditive C] :
    NegIdIsFunctor C ↔ ∀ {X Y : C} (f : X ⟶ Y), f + f = 0 := by
  constructor
  · rintro ⟨hid, _⟩ X Y f
    have h : f = -f := by
      calc f = 𝟙 X ≫ f := (Category.id_comp f).symm
        _ = (-(𝟙 X)) ≫ f := by rw [hid X]
        _ = -f := by simp
    calc f + f = f + (-f) := by rw [← h]
      _ = 0 := add_neg_cancel f
  · intro h2
    have hneg : ∀ {X Y : C} (f : X ⟶ Y), -f = f := fun f =>
      neg_eq_iff_add_eq_zero.mpr (h2 f)
    refine ⟨fun X => hneg (𝟙 X), fun f g => ?_⟩
    simp [hneg]

private lemma linEndo_nat {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (eta F e N).comp f = (F.map f).comp (eta F e M) := by
  ext m
  change F.map (LinearMap.toSpanSingleton R N (f m)) (e 1) =
    F.map f (F.map (LinearMap.toSpanSingleton R M m) (e 1))
  have h : LinearMap.toSpanSingleton R N (f m) = f.comp (LinearMap.toSpanSingleton R M m) := by
    ext; simp
  rw [h, F.map_comp, LinearMap.comp_apply]

private lemma eta_R_bij {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R) :
    Function.Bijective (eta F e R) := by
  have heq : ∀ r : R, eta F e R r = e r := by
    intro r
    change F.map (LinearMap.toSpanSingleton R R r) (e 1) = e r
    have h : LinearMap.toSpanSingleton R R r = r • (LinearMap.id : R →ₗ[R] R) := by
      ext; simp
    rw [h, F.map_smul, F.map_id, LinearMap.smul_apply, LinearMap.id_apply, ← map_smul, smul_eq_mul, mul_one]
  have hfun : (eta F e R : R → F.obj R) = (e : R → F.obj R) := funext heq
  rw [hfun]
  exact e.bijective

private lemma eta_free_bij {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R)
    (hprod : ∀ n : ℕ, Function.Bijective
      (fun x : F.obj (Fin n → R) => fun i : Fin n => F.map (LinearMap.proj i) x))
    (n : ℕ) :
    Function.Bijective (eta F e (Fin n → R)) := by
  let π : F.obj (Fin n → R) → (Fin n → F.obj R) :=
    fun x i => F.map (LinearMap.proj i) x
  have hcomp : ∀ v : Fin n → R, π (eta F e (Fin n → R) v) = fun i => eta F e R (v i) := by
    intro v; funext i
    have := congrArg (fun k : (Fin n → R) →ₗ[R] F.obj R => k v)
      (linEndo_nat F e (LinearMap.proj i : (Fin n → R) →ₗ[R] R))
    exact this.symm
  have hR := eta_R_bij F e
  have hcomp_bij : Function.Bijective (π ∘ eta F e (Fin n → R)) := by
    constructor
    · intro v₁ v₂ h
      funext i
      apply hR.1
      have := congrFun h i
      simpa [Function.comp, hcomp] using this
    · intro w
      refine ⟨fun i => Function.surjInv hR.2 (w i), ?_⟩
      funext i
      change π (eta F e (Fin n → R) _) i = w i
      rw [hcomp]
      exact Function.surjInv_eq hR.2 (w i)
  constructor
  · intro v₁ v₂ h
    exact hcomp_bij.1 (congrArg π h)
  · intro x
    rcases hcomp_bij.2 (π x) with ⟨v, hv⟩
    exact ⟨v, (hprod n).1 hv⟩

private lemma linEndo_rigid {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R) :
    (∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (f : M →ₗ[R] N), (eta F e N).comp f = (F.map f).comp (eta F e M)) ∧
    Function.Bijective (eta F e R) ∧
    ((∀ n : ℕ, Function.Bijective
        (fun x : F.obj (Fin n → R) => fun i : Fin n => F.map (LinearMap.proj i) x)) →
      (∀ {m n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
        (g : (Fin m → R) →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M),
        Function.Surjective p → LinearMap.ker p = LinearMap.range g →
        Function.Surjective (F.map p) ∧ LinearMap.ker (F.map p) = LinearMap.range (F.map g)) →
      ∀ {M : Type u} [AddCommGroup M] [Module R M],
        (∃ (m n : ℕ) (g : (Fin m → R) →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M),
          Function.Surjective p ∧ LinearMap.ker p = LinearMap.range g) →
        Function.Bijective (eta F e M)) := by
  refine ⟨fun f => linEndo_nat F e f, eta_R_bij F e, ?_⟩
  rintro hprod hrex M _ _ ⟨m, n, g, p, hp_surj, hker⟩
  rcases hrex g p hp_surj hker with ⟨hFp_surj, hFker⟩
  have hηm := eta_free_bij F e hprod m
  have hηn := eta_free_bij F e hprod n
  have hnat_p : ∀ x, eta F e M (p x) = F.map p (eta F e (Fin n → R) x) := fun x =>
    congrArg (fun k : (Fin n → R) →ₗ[R] F.obj M => k x) (linEndo_nat F e p)
  have hnat_g : ∀ w, eta F e (Fin n → R) (g w) = F.map g (eta F e (Fin m → R) w) := fun w =>
    congrArg (fun k : (Fin m → R) →ₗ[R] F.obj (Fin n → R) => k w) (linEndo_nat F e g)
  constructor
  · intro x₁ x₂ hx
    have hsub : eta F e M (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    rcases hp_surj (x₁ - x₂) with ⟨v, hv⟩
    rw [← hv, hnat_p] at hsub
    have hmem : eta F e (Fin n → R) v ∈ LinearMap.ker (F.map p) := hsub
    rw [hFker] at hmem
    rcases hmem with ⟨z, hz⟩
    rcases hηm.2 z with ⟨w, rfl⟩
    rw [← hnat_g w] at hz
    have hvg : v = g w := hηn.1 hz.symm
    have h0 : x₁ - x₂ = 0 := by
      rw [← hv, hvg]
      have : g w ∈ LinearMap.ker p := by rw [hker]; exact ⟨w, rfl⟩
      exact this
    exact sub_eq_zero.mp h0
  · intro y
    rcases hFp_surj y with ⟨z, hz⟩
    rcases hηn.2 z with ⟨v, rfl⟩
    exact ⟨p v, (hnat_p v).trans hz⟩

private lemma conj_counterexample :
    Nonempty (ℂ ≃ₗ[ℂ] ConjVec ℂ) ∧
    ¬ ∃ (α : ∀ (V : Type 0) [AddCommGroup V] [Module ℂ V], V ≃ₗ[ℂ] ConjVec V),
      ∀ {V W : Type 0} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (f : V →ₗ[ℂ] W) (v : V), α W (f v) = conjEndo f (α V v) := by
  refine ⟨⟨
    { toFun := fun z => ConjVec.ofV (starRingEnd ℂ z)
      invFun := fun z => starRingEnd ℂ (ConjVec.toV z)
      left_inv := fun z => Complex.conj_conj z
      right_inv := fun z => Complex.conj_conj (ConjVec.toV z)
      map_add' := fun z₁ z₂ => map_add (starRingEnd ℂ) z₁ z₂
      map_smul' := fun c z => by
        show ConjVec.ofV (starRingEnd ℂ (c * z)) =
          ConjVec.ofV (starRingEnd ℂ c • starRingEnd ℂ z)
        rw [map_mul, smul_eq_mul] }⟩, ?_⟩
  rintro ⟨α, hnat⟩
  let f : ℂ →ₗ[ℂ] ℂ := Complex.I • LinearMap.id
  have h := hnat f (1 : ℂ)
  have hL : ConjVec.toV (α ℂ (f 1)) = (starRingEnd ℂ Complex.I) * ConjVec.toV (α ℂ 1) := by
    have hs : α ℂ (Complex.I • (1 : ℂ)) = Complex.I • α ℂ 1 := (α ℂ).map_smul Complex.I 1
    exact (congrArg ConjVec.toV hs)
  have hR : ConjVec.toV (conjEndo f (α ℂ 1)) = Complex.I * ConjVec.toV (α ℂ 1) := rfl
  have h' : (starRingEnd ℂ Complex.I) * ConjVec.toV (α ℂ 1) =
      Complex.I * ConjVec.toV (α ℂ 1) := by
    rw [← hL, ← hR, h]
  rw [Complex.conj_I] at h'
  have h0 : ConjVec.toV (α ℂ 1) = 0 := by
    have : (2 * Complex.I) * ConjVec.toV (α ℂ 1) = 0 := by linear_combination -h'
    rcases mul_eq_zero.mp this with h2I | ha
    · exfalso
      have : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      exact this h2I
    · exact ha
  have h10 : (1 : ℂ) = 0 := (α ℂ).injective (by
    change ConjVec.toV (α ℂ 1) = ConjVec.toV (α ℂ 0)
    rw [h0, map_zero]; rfl)
  exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_271521.main :=
  ⟨negId_iff, linEndo_rigid, conj_counterexample⟩
