import OMAStatements.S_mo_229398
import Mathlib

namespace OMA_Helpers

structure H where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3

lemma hext {x y : H} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

def eqv : H ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Mul H := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Inv H := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] lemma mul_a (x y : H) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : H) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : H) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : H).a = 0 := rfl
@[simp] lemma one_b : (1 : H).b = 0 := rfl
@[simp] lemma one_c : (1 : H).c = 0 := rfl
@[simp] lemma inv_a (x : H) : (x⁻¹).a = -x.a := rfl
@[simp] lemma inv_b (x : H) : (x⁻¹).b = -x.b := rfl
@[simp] lemma inv_c (x : H) : (x⁻¹).c = -x.c + x.a * x.b := rfl

instance : Group H := Group.ofLeftAxioms
  (by intro x y z; apply hext <;> simp <;> ring)
  (by intro x; apply hext <;> simp)
  (by intro x; apply hext <;> simp)

def A : Subgroup H where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

lemma mem_A (x : H) : x ∈ A ↔ x.a = 0 ∧ x.b = 0 := Iff.rfl

def J : H ≃* H where
  toFun x := ⟨-x.a, -x.b, x.c⟩
  invFun x := ⟨-x.a, -x.b, x.c⟩
  left_inv x := by apply hext <;> simp
  right_inv x := by apply hext <;> simp
  map_mul' x y := by apply hext <;> simp <;> ring

lemma J_apply (x : H) : J x = ⟨-x.a, -x.b, x.c⟩ := rfl

lemma comm_aux {E : Type} [Group E] (a b x y : E) (ha : ∀ g, a * g = g * a)
    (hb : ∀ g, b * g = g * b) :
    (a * x⁻¹) * (b * y⁻¹) * (a * x⁻¹)⁻¹ * (b * y⁻¹)⁻¹ = x⁻¹ * y⁻¹ * x * y := by
  calc _ = a * (x⁻¹ * b * y⁻¹ * x) * a⁻¹ * y * b⁻¹ := by group
    _ = x⁻¹ * b * y⁻¹ * x * y * b⁻¹ := by rw [ha]; group
    _ = b * (x⁻¹ * y⁻¹ * x * y) * b⁻¹ := by rw [← hb x⁻¹]; group
    _ = _ := by rw [hb]; group

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_229398.main := by
  refine ⟨?_, H, inferInstance, A, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ A J hc hq hJ hA h2 x y
    have h := comm_aux (J x * x) (J y * y) x y (hc _ (hJ x)) (hc _ (hJ y))
    simp only [mul_inv_cancel_right] at h
    have h3 := hA _ (hq x y)
    simp only [map_mul, map_inv] at h3
    rw [h] at h3
    have h4 : x⁻¹ * y⁻¹ * x * y = x * y * x⁻¹ * y⁻¹ := by
      calc _ = (y * x)⁻¹ * ((x * y * x⁻¹ * y⁻¹) * (y * x)) := by group
        _ = _ := by rw [hc _ (hq x y)]; group
    rw [h4] at h3
    have h5 := h2 _ (hq x y) (by nth_rewrite 1 [h3]; exact inv_mul_cancel _)
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h5, one_mul]
  · rw [Nat.card_congr eqv]; simp
  · rintro x ⟨h1, h2⟩ g
    apply hext <;> simp [h1, h2, add_comm]
  · intro x y
    rw [mem_A]; constructor <;> simp
  · intro x
    rw [mem_A, J_apply]; constructor <;> simp
  · rintro x ⟨h1, h2⟩
    rw [J_apply]; apply hext <;> simp [h1, h2]
  · rintro x ⟨h1, h2⟩ h
    have h3 := congrArg H.c h
    simp only [mul_c, one_c, h1, zero_mul, add_zero] at h3
    have key : ∀ c : ZMod 3, c + c = 0 → c = 0 := by decide
    exact hext h1 h2 (key _ h3)
  · refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h => ?_⟩
    have h3 := congrArg H.c h
    revert h3
    simp
