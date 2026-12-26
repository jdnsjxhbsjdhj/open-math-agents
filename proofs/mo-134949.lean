import OMAStatements.S_mo_134949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134949.main := by
  have hkill : ∀ (A : Type) [AddCommGroup A] (q : ℚ) (a : A) (k : ℕ),
      (2 ^ k) • a = 0 → TensorProduct.tmul ℤ q a = 0 := by
    intro A _ q a k hk
    have h2 : (2 ^ k : ℚ) ≠ 0 := pow_ne_zero k (by norm_num)
    calc TensorProduct.tmul ℤ q a
        = TensorProduct.tmul ℤ ((q / (2 ^ k : ℚ)) * ((2 ^ k : ℕ) : ℤ)) a := by
          congr 1; push_cast; field_simp [h2]
      _ = TensorProduct.tmul ℤ (((2 ^ k : ℕ) : ℤ) • (q / (2 ^ k : ℚ))) a := by
          congr 1; rw [zsmul_eq_mul, mul_comm]
      _ = TensorProduct.tmul ℤ (q / (2 ^ k : ℚ)) (((2 ^ k : ℕ) : ℤ) • a) := by
          rw [TensorProduct.smul_tmul]
      _ = TensorProduct.tmul ℤ (q / (2 ^ k : ℚ)) 0 := by
          rw [natCast_zsmul, hk]
      _ = 0 := TensorProduct.tmul_zero _ _
  refine ⟨fun A _ a ⟨k, hk⟩ ↦ hkill A 1 a k hk, ?_⟩
  intro B A _ _ f hker hcok
  constructor
  · have hfact : f = (LinearMap.range f).subtype.comp f.rangeRestrict := by
      ext b; rfl
    have hcomp : LinearMap.lTensor ℚ f =
        (LinearMap.lTensor ℚ (LinearMap.range f).subtype).comp (LinearMap.lTensor ℚ f.rangeRestrict) := by
      rw [← LinearMap.lTensor_comp, ← hfact]
    rw [hcomp]
    have hinj1 : Function.Injective (LinearMap.lTensor ℚ (LinearMap.range f).subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
    have hinj2 : Function.Injective (LinearMap.lTensor ℚ f.rangeRestrict) := by
      have hex : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
        intro b
        constructor
        · intro hb
          have h0 : f b = 0 := congrArg Subtype.val hb
          exact ⟨⟨b, LinearMap.mem_ker.mpr h0⟩, rfl⟩
        · rintro ⟨⟨b', hb'⟩, rfl⟩
          exact Subtype.ext (LinearMap.mem_ker.mp hb')
      have hlex := Module.Flat.lTensor_exact ℚ hex
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (hlex x).mp hx
      have hy0 : y = 0 := by
        clear hx
        induction y using TensorProduct.induction_on with
        | zero => rfl
        | tmul q b =>
          obtain ⟨k, hk⟩ := hker b.1 (LinearMap.mem_ker.mp b.2)
          exact hkill (LinearMap.ker f) q b k (Subtype.ext hk)
        | add u v ihu ihv => rw [ihu, ihv, add_zero]
      rw [hy0, map_zero]
    exact hinj1.comp hinj2
  · intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul q a =>
      obtain ⟨k, b, hb⟩ := hcok a
      have h2 : (2 ^ k : ℚ) ≠ 0 := pow_ne_zero k (by norm_num)
      refine ⟨TensorProduct.tmul ℤ (q / (2 ^ k : ℚ)) b, ?_⟩
      change TensorProduct.tmul ℤ (q / (2 ^ k : ℚ)) (f b) = TensorProduct.tmul ℤ q a
      rw [← hb, ← natCast_zsmul, ← TensorProduct.smul_tmul]
      congr 1
      rw [zsmul_eq_mul]
      push_cast
      field_simp [h2]
    | add u v ihu ihv =>
      obtain ⟨bu, hbu⟩ := ihu
      obtain ⟨bv, hbv⟩ := ihv
      exact ⟨bu + bv, by rw [map_add, hbu, hbv]⟩
