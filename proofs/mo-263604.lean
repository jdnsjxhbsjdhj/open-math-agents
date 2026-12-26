import OMAStatements.S_mo_263604
import Mathlib

namespace OMA_Helpers
open CategoryTheory

theorem fwd (A : Type) [Ring A] (φ : A ≃+* A)
    (e : ModuleCat.restrictScalars.{0} φ.toRingHom ≅ 𝟭 (ModuleCat.{0} A)) :
    ∃ u : Aˣ, ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A) := by
  let f : A → A := fun x => (e.hom.app (ModuleCat.of A A)).hom x
  let g : A → A := fun x => (e.inv.app (ModuleCat.of A A)).hom x
  have hfg : ∀ x, f (g x) = x := fun x =>
    congrArg (fun h => h.hom x) (e.inv_hom_id_app (ModuleCat.of A A))
  have hgf : ∀ x, g (f x) = x := fun x =>
    congrArg (fun h => h.hom x) (e.hom_inv_id_app (ModuleCat.of A A))
  have hs : ∀ a x : A, f (φ a * x) = a * f x := fun a x =>
    (e.hom.app (ModuleCat.of A A)).hom.map_smul a x
  have hn : ∀ x b : A, f (x * b) = f x * b := fun x b =>
    congrArg (fun h => h.hom x)
      (e.hom.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton A A b)))
  have h1 : ∀ x, f x = f 1 * x := fun x => by simpa using hn 1 x
  have hr : f 1 * g 1 = 1 := by rw [← h1, hfg]
  have hl : g 1 * f 1 = 1 := by
    have : f (g 1 * f 1) = f 1 := by rw [hn, hfg, one_mul]
    rw [← hgf (g 1 * f 1), this, hgf]
  refine ⟨⟨g 1, f 1, hl, hr⟩, fun a => ?_⟩
  change φ a = g 1 * a * f 1
  have h2 : f 1 * φ a = a * f 1 := by rw [← h1, ← hs, mul_one]
  rw [mul_assoc, ← h2, ← mul_assoc, hl, one_mul]

noncomputable def homF (A : Type) [Ring A] (φ : A ≃+* A) (u : Aˣ)
    (h : ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A)) (M : ModuleCat.{0} A) :
    (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M ⟶ M :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M) (Y := M)
    { toFun := fun m => ((↑u⁻¹ : A) • (show M from m) : M)
      map_add' := fun x y => smul_add (M := A) (A := M) _ x y
      map_smul' := fun a x => by
        change (↑u⁻¹ : A) • (φ a • (show M from x)) = a • ((↑u⁻¹ : A) • (show M from x))
        rw [h, smul_smul, smul_smul]
        simp [mul_assoc] }

noncomputable def invF (A : Type) [Ring A] (φ : A ≃+* A) (u : Aˣ)
    (h : ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A)) (M : ModuleCat.{0} A) :
    M ⟶ (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M :=
  ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M)
    { toFun := fun m => ((u : A) • m : M)
      map_add' := fun x y => smul_add (M := A) (A := M) _ x y
      map_smul' := fun a x => by
        change (u : A) • (a • x) = φ a • ((u : A) • x)
        rw [h, smul_smul, smul_smul]
        simp [mul_assoc] }

theorem bwd (A : Type) [Ring A] (φ : A ≃+* A) (u : Aˣ)
    (h : ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A)) :
    Nonempty (ModuleCat.restrictScalars.{0} φ.toRingHom ≅ 𝟭 (ModuleCat.{0} A)) := by
  refine ⟨NatIso.ofComponents (fun M => ⟨homF A φ u h M, invF A φ u h M, ?_, ?_⟩) ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : M)
    change (u : A) • ((↑u⁻¹ : A) • x) = x
    simp [smul_smul]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : M)
    change (↑u⁻¹ : A) • ((u : A) • x) = x
    simp [smul_smul]
  · intro M N k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : M)
    exact (k.hom.map_smul (↑u⁻¹ : A) x).symm

def conj (A : Type) [Ring A] (u : Aˣ) : A ≃+* A where
  toFun a := u * a * (↑u⁻¹ : A)
  invFun a := (↑u⁻¹ : A) * a * u
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_263604.main := by
  refine ⟨fun A _ φ => ⟨fun ⟨e⟩ => fwd A φ e, fun ⟨u, h⟩ => bwd A φ u h⟩,
    fun A _ φ => ⟨fun ⟨e⟩ a => ?_, fun h => bwd A φ 1 (by simpa using h)⟩, ?_⟩
  · obtain ⟨u, h⟩ := fwd A φ e
    rw [h, mul_right_comm]
    simp
  · let u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
        by simp [Matrix.one_fin_two]⟩
    refine ⟨conj _ u, ⟨!![1, 0; 0, 0], fun h => ?_⟩, bwd _ _ u fun a => rfl⟩
    have h' : (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      = !![1, 0; 0, 0] := h
    have := congrFun (congrFun h' 0) 0
    simp at this
