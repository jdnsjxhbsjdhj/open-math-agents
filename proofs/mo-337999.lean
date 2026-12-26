import OMAStatements.S_mo_337999
import Mathlib

namespace OMA_Helpers
open TensorProduct OMA.S_mo_337999

variable {K H : Type} [CommRing K] [Ring H] [Algebra K H]

lemma extP_tmul {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : Module.Dual K M) (g : Module.Dual K N) (x : M) (y : N) :
    extP f g (x ⊗ₜ[K] y) = f x * g y := by
  simp [extP]

lemma sep1 {M : Type} [AddCommGroup M] [Module K M] [Module.Free K M] {z w : M}
    (h : ∀ f : Module.Dual K M, f z = f w) : z = w :=
  (Module.Free.chooseBasis K M).ext_elem fun i =>
    h ((Module.Free.chooseBasis K M).coord i)

lemma coord_extP {M N I J : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (b : Module.Basis I K M) (c : Module.Basis J K N) (i : I) (j : J) (z : M ⊗[K] N) :
    (b.tensorProduct c).repr z (i, j) = extP (b.coord i) (c.coord j) z := by
  induction z with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [extP_tmul, mul_comm]

lemma sep2 [Module.Free K H] {z w : H ⊗[K] H}
    (h : ∀ f g : Module.Dual K H, extP f g z = extP f g w) : z = w := by
  let b := Module.Free.chooseBasis K H
  refine (b.tensorProduct b).ext_elem ?_
  rintro ⟨i, j⟩
  rw [coord_extP, coord_extP, h]

lemma sep3 [Module.Free K H] {z w : H ⊗[K] (H ⊗[K] H)}
    (h : ∀ f g k : Module.Dual K H, extP f (extP g k) z = extP f (extP g k) w) : z = w := by
  let b := Module.Free.chooseBasis K H
  refine (b.tensorProduct (b.tensorProduct b)).ext_elem ?_
  rintro ⟨i, j, k⟩
  have e : (b.tensorProduct b).coord (j, k) = extP (b.coord j) (b.coord k) :=
    LinearMap.ext fun z => coord_extP b b j k z
  rw [coord_extP, coord_extP, e, h]

lemma assocL (A : H →ₗ[K] H ⊗[K] H) (f g h : Module.Dual K H) (z : H ⊗[K] H) :
    extP (extP f g ∘ₗ A) h z =
      extP f (extP g h) (TensorProduct.assoc K H H H (A.rTensor H z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [extP_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
    induction A x with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, TensorProduct.add_tmul, ha, hb]
    | tmul a b => simp [extP_tmul, mul_assoc]

lemma assocR (A : H →ₗ[K] H ⊗[K] H) (f g h : Module.Dual K H) (z : H ⊗[K] H) :
    extP f (extP g h ∘ₗ A) z = extP f (extP g h) (A.lTensor H z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [extP_tmul]

lemma assoc_iff [Module.Free K H] (D : H →ₗ[K] H ⊗[K] H) :
    (∀ f g h, starP D (starP D f g) h = starP D f (starP D g h)) ↔ assocr D D = 0 := by
  have key : ∀ f g h x, starP D (starP D f g) h x - starP D f (starP D g h) x =
      extP f (extP g h) (assocr D D x) := by
    intro f g h x
    change extP (extP f g ∘ₗ D) h (D x) - extP f (extP g h ∘ₗ D) (D x) = _
    rw [assocL, assocR, ← map_sub]
    rfl
  constructor
  · intro H1
    ext x
    refine sep3 fun f g h => ?_
    rw [← key, H1]
    simp
  · intro H1 f g h
    ext x
    rw [← sub_eq_zero, key, H1]
    simp

lemma mulTwo (f g : Module.Dual K H) (a b : H ⊗[K] H) :
    extP (pull f) (pull g) (TensorProduct.tensorTensorTensorComm K H H H H (a ⊗ₜ[K] b)) =
      extP f g (a * b) := by
  induction a with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy]
  | tmul x y =>
    induction b with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy]
    | tmul z w => simp [extP_tmul, pull]

lemma extP_map (T : H →ₗ[K] H) (f g : Module.Dual K H) (z : H ⊗[K] H) :
    extP (f ∘ₗ T) (g ∘ₗ T) z = extP f g (TensorProduct.map T T z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [extP_tmul]

lemma extP_lid (e f : Module.Dual K H) (z : H ⊗[K] H) :
    extP e f z = f (TensorProduct.lid K H (e.rTensor H z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [extP_tmul]

lemma extP_rid (e f : Module.Dual K H) (z : H ⊗[K] H) :
    extP f e z = f (TensorProduct.rid K H (e.lTensor H z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [extP_tmul, mul_comm]

lemma assocr_add (D m : H →ₗ[K] H ⊗[K] H) :
    assocr (D + m) (D + m) =
      assocr D D + ((assocr D m + assocr m D) + assocr m m) := by
  ext x
  simp only [assocr, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.comp_apply, map_add]
  abel

end OMA_Helpers

open TensorProduct OMA.S_mo_337999 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_337999.main := by
  intro K H _ _ _ _ D
  refine ⟨?_, assoc_iff D, ?_, ?_, ?_, ?_⟩
  · intro D' h
    refine LinearMap.ext fun x => sep2 fun f g => ?_
    exact LinearMap.congr_fun (h f g) x
  · intro e
    constructor
    · intro h x
      refine ⟨sep1 (K := K) fun f => ?_, sep1 (K := K) fun f => ?_⟩
      · rw [← extP_lid]
        exact LinearMap.congr_fun (h f).1 x
      · rw [← extP_rid]
        exact LinearMap.congr_fun (h f).2 x
    · intro h f
      refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
      · change extP e f (D x) = f x
        rw [extP_lid, (h x).1]
      · change extP f e (D x) = f x
        rw [extP_rid, (h x).2]
  · have key : ∀ f g x y, starTwo D (pull f) (pull g) (x ⊗ₜ[K] y) = extP f g (D x * D y) :=
      fun f g x y => mulTwo f g (D x) (D y)
    have key2 : ∀ f g x y, pull (starP D f g) (x ⊗ₜ[K] y) = extP f g (D (x * y)) := by
      intro f g x y
      simp [pull, starP]
    constructor
    · intro h x y
      refine sep2 fun f g => ?_
      rw [← key, ← key2, h]
    · intro h f g
      refine TensorProduct.ext' fun x y => ?_
      rw [key, key2, h]
  · intro D' T
    constructor
    · constructor
      · intro h
        refine LinearMap.ext fun x => sep2 fun f g => ?_
        have := LinearMap.congr_fun (h f g) x
        exact (extP_map T f g (D x)).symm.trans this.symm
      · intro h f g
        refine LinearMap.ext fun x => ?_
        have := LinearMap.congr_fun h x
        exact (congrArg (extP f g) this.symm).trans (extP_map T f g (D x)).symm
    · constructor
      · intro h x y
        refine sep1 (K := K) fun f => ?_
        have := LinearMap.congr_fun (h f) (x ⊗ₜ[K] y)
        simpa [pull] using this.symm
      · intro h f
        refine TensorProduct.ext' fun x y => ?_
        simp [pull, h]
  · intro h m
    rw [assoc_iff, assocr_add, h, zero_add]
