import OMAStatements.S_mo_376527
import Mathlib

open CategoryTheory TensorProduct OMA.S_mo_376527

namespace OMA_Helpers

lemma smul_id_inj {R : Type} [CommRing R] {r s : R}
    (h : ∀ X : ModuleCat.{0} R, r • 𝟙 X = s • 𝟙 X) : r = s := by
  have h1 := congrArg (fun f => f.hom (1 : R)) (h (ModuleCat.of R R))
  simpa using h1

lemma exists_scalar {R S : Type} [CommRing R] [CommRing S]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [F.Full] [F.Faithful] (s : S) :
    ∃ r : R, ∀ X, F.map (r • 𝟙 X) = s • 𝟙 (F.obj X) := by
  let z : ∀ X, X ⟶ X := fun X => F.preimage (s • 𝟙 (F.obj X))
  have hz : ∀ X, F.map (z X) = s • 𝟙 (F.obj X) := fun X => F.map_preimage _
  have nat : ∀ {X Y : ModuleCat.{0} R} (f : X ⟶ Y), z X ≫ f = f ≫ z Y := by
    intro X Y f
    apply F.map_injective
    rw [F.map_comp, F.map_comp, hz, hz]
    simp
  refine ⟨(z (ModuleCat.of R R)).hom (1 : R), fun X => ?_⟩
  rw [← hz]
  congr 1
  ext m
  have := congrArg (fun f => f.hom (1 : R))
    (nat (X := ModuleCat.of R R) (Y := X) (ModuleCat.ofHom (LinearMap.toSpanSingleton R X m)))
  simpa using this

lemma ring_of_equiv {R S : Type} [CommRing R] [CommRing S]
    (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : Nonempty (R ≃+* S) := by
  have hadd : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  choose g hg using exists_scalar e.functor
  have huniq : ∀ (r : R) (s : S), (∀ X, e.functor.map (r • 𝟙 X) = s • 𝟙 (e.functor.obj X)) →
      g s = r := by
    intro r s h
    apply smul_id_inj
    intro X
    apply e.functor.map_injective
    rw [hg, h]
  let G : S →+* R :=
    { toFun := g
      map_one' := huniq _ _ (by simp)
      map_zero' := huniq _ _ (by simp)
      map_add' := fun a b => huniq _ _ (fun X => by
        rw [add_smul, e.functor.map_add, hg, hg, add_smul])
      map_mul' := fun a b => huniq _ _ (fun X => by
        have : (g a * g b) • 𝟙 X = (g a • 𝟙 X) ≫ (g b • 𝟙 X) := by
          simp [smul_smul, mul_comm]
        rw [this, e.functor.map_comp, hg, hg]
        simp [smul_smul, mul_comm]) }
  refine ⟨(RingEquiv.ofBijective G ⟨?_, ?_⟩).symm⟩
  · intro a b hab
    apply smul_id_inj
    intro Y
    have h1 : a • 𝟙 (e.functor.obj (e.inverse.obj Y)) = b • 𝟙 _ := by
      rw [← hg, ← hg]
      exact congrArg (fun r : R => e.functor.map (r • 𝟙 (e.inverse.obj Y))) hab
    have h2 := congrArg (fun f => (e.counitIso.app Y).inv ≫ f ≫ (e.counitIso.app Y).hom) h1
    simpa using h2
  · intro r
    obtain ⟨s, hs⟩ := exists_scalar e.inverse r
    refine ⟨s, huniq _ _ (fun X => ?_)⟩
    apply e.inverse.map_injective
    rw [hs]
    have h := e.unit.naturality (r • 𝟙 X)
    rw [← cancel_epi (e.unit.app X)]
    refine Eq.trans h.symm ?_
    simp

variable {k X Y : Type} [Field k]

lemma iso_iff (K L : Kernel k X Y) : KernelIso K L ↔ dimMatrix K = dimMatrix L := by
  constructor
  · intro h
    ext x y
    obtain ⟨i⟩ := h x y
    exact congrArg Nat.cast (FGModuleCat.isoToLinearEquiv i).finrank_eq
  · intro h x y
    have h1 := congrFun (congrFun h x) y
    have h2 : Module.finrank k (K x y) = Module.finrank k (L x y) := Nat.cast_injective h1
    exact ⟨(LinearEquiv.ofFinrankEq _ _ h2).toFGModuleCatIso⟩

lemma dim_sum (K L : Kernel k X Y) :
    dimMatrix (directSum K L) = dimMatrix K + dimMatrix L := by
  ext x y
  have : Module.finrank k (K x y × L x y) = _ := Module.finrank_prod
  exact (congrArg Nat.cast this).trans (Nat.cast_add _ _)

/-- standard kernel -/
def std (k : Type) [Field k] (m : X → Y → ℕ) : Kernel k X Y :=
  fun x y => FGModuleCat.of k (Fin (m x y) → k)

lemma dim_std (m : X → Y → ℕ) : dimMatrix (std k m) = Matrix.of fun x y => (m x y : ℤ) := by
  ext x y
  exact congrArg Nat.cast (Module.finrank_fin_fun k (n := m x y))

lemma universal {A : Type} [AddCommGroup A] (χ : Kernel k X Y → A)
    (h : IsAdditiveInvariant χ) :
    ∃! φ : Matrix X Y ℤ →+ A, ∀ K, χ K = φ (dimMatrix K) := by
  obtain ⟨hi, ha⟩ := h
  have hψ : ∀ m n : X → Y → ℕ, χ (std k (m + n)) = χ (std k m) + χ (std k n) := by
    intro m n
    rw [← ha]
    apply hi
    rw [iso_iff, dim_sum, dim_std, dim_std, dim_std]
    ext x y
    simp
  let p : Matrix X Y ℤ → X → Y → ℕ := fun M x y => (M x y).toNat
  let q : Matrix X Y ℤ → X → Y → ℕ := fun M x y => (-(M x y)).toNat
  let φ : Matrix X Y ℤ →+ A := AddMonoidHom.mk' (fun M => χ (std k (p M)) - χ (std k (q M))) (by
    intro M N
    have h1 : p (M + N) + (q M + q N) = q (M + N) + (p M + p N) := by
      funext x y
      simp only [p, q, Pi.add_apply, Matrix.add_apply]
      omega
    have h2 := congrArg (fun m => χ (std k m)) h1
    simp only [hψ] at h2
    rw [sub_add_sub_comm, sub_eq_sub_iff_add_eq_add, h2, add_comm])
  refine ⟨φ, fun K => ?_, fun φ' h' => ?_⟩
  · have h1 : χ K + χ (std k (q (dimMatrix K))) = χ (std k (p (dimMatrix K))) := by
      rw [← ha]
      apply hi
      rw [iso_iff, dim_sum, dim_std, dim_std]
      ext x y
      simp only [p, q, dimMatrix, Matrix.add_apply, Matrix.of_apply]
      omega
    exact eq_sub_of_add_eq h1
  · ext M
    change φ' M = χ (std k (p M)) - χ (std k (q M))
    rw [h', h', ← map_sub, dim_std, dim_std]
    congr 1
    ext x y
    simp only [p, q, Matrix.sub_apply, Matrix.of_apply]
    omega

lemma dim_conv {Z : Type} [Fintype Y] (K : Kernel k X Y) (L : Kernel k Y Z) :
    dimMatrix (convolution K L) = dimMatrix K * dimMatrix L := by
  ext x z
  have h : Module.finrank k ((y : Y) → (K x y ⊗[k] L y z)) =
      ∑ y, Module.finrank k (K x y) * Module.finrank k (L y z) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun y _ => Module.finrank_tensorProduct
  refine (congrArg Nat.cast h).trans ?_
  simp [Matrix.mul_apply, dimMatrix]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_376527.main := by
  refine ⟨fun R S _ _ => ⟨fun ⟨e⟩ => OMA_Helpers.ring_of_equiv e,
    fun ⟨e⟩ => ⟨(ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm⟩⟩, ?_⟩
  intro k X Y Z _ _ _ _
  exact ⟨OMA_Helpers.iso_iff, ⟨fun K L h => (OMA_Helpers.iso_iff K L).1 h, OMA_Helpers.dim_sum⟩,
    fun A _ χ h => OMA_Helpers.universal χ h, OMA_Helpers.dim_conv⟩
