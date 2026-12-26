import OMAStatements.S_mo_230079

open OMA.S_mo_230079
open CategoryTheory
open CategoryTheory.Limits (IsZero)
open CategoryTheory.Pretriangulated (Triangle)
open CochainComplex (HomComplex)
open scoped ModuleCat.Algebra TensorProduct

namespace OMA.P_mo_230079

/-! Part 1: Concrete base ring K2 and non-flat algebras R_ring, S_ring -/

structure K2 where
  c0 : ZMod 2
  c1 : ZMod 2
  deriving DecidableEq

namespace K2

lemma ext {x y : K2} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x; cases y; simp_all

instance : Zero K2 := ⟨⟨0, 0⟩⟩
instance : One K2 := ⟨⟨1, 0⟩⟩
instance : Add K2 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg K2 := ⟨fun x => x⟩
instance : Mul K2 := ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩⟩

@[simp] lemma zero_c0 : (0 : K2).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : K2).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : K2).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : K2).c1 = 0 := rfl
@[simp] lemma add_c0 (x y : K2) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : K2) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma neg_eq (x : K2) : -x = x := rfl
@[simp] lemma mul_c0 (x y : K2) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : K2) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl

instance : CommRing K2 :=
  CommRing.ofMinimalAxioms
    (fun a b c => by apply K2.ext <;> simp [add_assoc])
    (fun a => by apply K2.ext <;> simp)
    (fun a => by apply K2.ext <;> simp [CharTwo.add_self_eq_zero])
    (fun a b c => by apply K2.ext <;> simp <;> ring)
    (fun a b => by apply K2.ext <;> simp <;> ring)
    (fun a => by apply K2.ext <;> simp)
    (fun a b c => by apply K2.ext <;> simp <;> ring)

def t : K2 := ⟨0, 1⟩

@[simp] lemma t_c0 : t.c0 = 0 := rfl
@[simp] lemma t_c1 : t.c1 = 1 := rfl

end K2

structure A6 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  c3 : ZMod 2
  c4 : ZMod 2
  c5 : ZMod 2
  deriving DecidableEq

namespace A6

lemma ext {x y : A6} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) (h5 : x.c5 = y.c5) : x = y := by
  cases x; cases y; simp_all

instance : Zero A6 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One A6 := ⟨⟨1, 1, 0, 0, 0, 0⟩⟩
instance : Add A6 := ⟨fun x y =>
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩
instance : Neg A6 := ⟨fun x => x⟩
instance : Mul A6 := ⟨fun x y =>
  ⟨x.c0 * y.c0,
   x.c1 * y.c1,
   x.c1 * y.c2 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c1,
   x.c0 * y.c4 + x.c3 * y.c2 + x.c4 * y.c0,
   x.c1 * y.c5 + x.c2 * y.c3 + x.c5 * y.c1⟩⟩

@[simp] lemma zero_c0 : (0 : A6).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : A6).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : A6).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : A6).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : A6).c4 = 0 := rfl
@[simp] lemma zero_c5 : (0 : A6).c5 = 0 := rfl
@[simp] lemma one_c0 : (1 : A6).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : A6).c1 = 1 := rfl
@[simp] lemma one_c2 : (1 : A6).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : A6).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : A6).c4 = 0 := rfl
@[simp] lemma one_c5 : (1 : A6).c5 = 0 := rfl
@[simp] lemma add_c0 (x y : A6) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : A6) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : A6) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : A6) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma add_c4 (x y : A6) : (x + y).c4 = x.c4 + y.c4 := rfl
@[simp] lemma add_c5 (x y : A6) : (x + y).c5 = x.c5 + y.c5 := rfl
@[simp] lemma neg_eq (x : A6) : -x = x := rfl
@[simp] lemma mul_c0 (x y : A6) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : A6) : (x * y).c1 = x.c1 * y.c1 := rfl
@[simp] lemma mul_c2 (x y : A6) : (x * y).c2 = x.c1 * y.c2 + x.c2 * y.c0 := rfl
@[simp] lemma mul_c3 (x y : A6) : (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c1 := rfl
@[simp] lemma mul_c4 (x y : A6) : (x * y).c4 = x.c0 * y.c4 + x.c3 * y.c2 + x.c4 * y.c0 := rfl
@[simp] lemma mul_c5 (x y : A6) : (x * y).c5 = x.c1 * y.c5 + x.c2 * y.c3 + x.c5 * y.c1 := rfl

instance : Ring A6 :=
  Ring.ofMinimalAxioms
    (fun a b c => by apply A6.ext <;> simp [add_assoc])
    (fun a => by apply A6.ext <;> simp)
    (fun a => by apply A6.ext <;> simp [CharTwo.add_self_eq_zero])
    (fun a b c => by apply A6.ext <;> simp <;> ring)
    (fun a => by apply A6.ext <;> simp)
    (fun a => by apply A6.ext <;> simp)
    (fun a b c => by apply A6.ext <;> simp <;> ring)
    (fun a b c => by apply A6.ext <;> simp <;> ring)

def e1 : A6 := ⟨1, 0, 0, 0, 0, 0⟩
def e2 : A6 := ⟨0, 1, 0, 0, 0, 0⟩
def d : A6 := ⟨0, 0, 1, 0, 0, 0⟩
def h : A6 := ⟨0, 0, 0, 1, 0, 0⟩
def hd : A6 := ⟨0, 0, 0, 0, 1, 0⟩
def dh : A6 := ⟨0, 0, 0, 0, 0, 1⟩

@[simp] lemma e1_add_e2 : e1 + e2 = 1 := by apply A6.ext <;> simp [e1, e2]
@[simp] lemma e1_mul_e1 : e1 * e1 = e1 := by apply A6.ext <;> simp [e1]
@[simp] lemma e2_mul_e2 : e2 * e2 = e2 := by apply A6.ext <;> simp [e2]
@[simp] lemma e1_mul_e2 : e1 * e2 = 0 := by apply A6.ext <;> simp [e1, e2]
@[simp] lemma e2_mul_e1 : e2 * e1 = 0 := by apply A6.ext <;> simp [e1, e2]
@[simp] lemma d_mul_e1 : d * e1 = d := by apply A6.ext <;> simp [d, e1]
@[simp] lemma e2_mul_d : e2 * d = d := by apply A6.ext <;> simp [d, e2]
@[simp] lemma d_mul_e2 : d * e2 = 0 := by apply A6.ext <;> simp [d, e2]
@[simp] lemma e1_mul_d : e1 * d = 0 := by apply A6.ext <;> simp [d, e1]
@[simp] lemma h_mul_e2 : h * e2 = h := by apply A6.ext <;> simp [h, e2]
@[simp] lemma e1_mul_h : e1 * h = h := by apply A6.ext <;> simp [h, e1]
@[simp] lemma h_mul_e1 : h * e1 = 0 := by apply A6.ext <;> simp [h, e1]
@[simp] lemma e2_mul_h : e2 * h = 0 := by apply A6.ext <;> simp [h, e2]
@[simp] lemma h_mul_d : h * d = hd := by apply A6.ext <;> simp [h, d, hd]
@[simp] lemma d_mul_h : d * h = dh := by apply A6.ext <;> simp [h, d, dh]
@[simp] lemma hd_mul_e1 : hd * e1 = hd := by apply A6.ext <;> simp [hd, e1]
@[simp] lemma e1_mul_hd : e1 * hd = hd := by apply A6.ext <;> simp [hd, e1]
@[simp] lemma hd_mul_e2 : hd * e2 = 0 := by apply A6.ext <;> simp [hd, e2]
@[simp] lemma e2_mul_hd : e2 * hd = 0 := by apply A6.ext <;> simp [hd, e2]
@[simp] lemma dh_mul_e2 : dh * e2 = dh := by apply A6.ext <;> simp [dh, e2]
@[simp] lemma e2_mul_dh : e2 * dh = dh := by apply A6.ext <;> simp [dh, e2]
@[simp] lemma dh_mul_e1 : dh * e1 = 0 := by apply A6.ext <;> simp [dh, e1]
@[simp] lemma e1_mul_dh : e1 * dh = 0 := by apply A6.ext <;> simp [dh, e1]
@[simp] lemma d_mul_d : d * d = 0 := by apply A6.ext <;> simp [d]
@[simp] lemma h_mul_h : h * h = 0 := by apply A6.ext <;> simp [h]
@[simp] lemma d_mul_hd : d * hd = 0 := by apply A6.ext <;> simp [d, hd]
@[simp] lemma hd_mul_d : hd * d = 0 := by apply A6.ext <;> simp [d, hd]
@[simp] lemma dh_mul_d : dh * d = 0 := by apply A6.ext <;> simp [d, dh]
@[simp] lemma d_mul_dh : d * dh = 0 := by apply A6.ext <;> simp [d, dh]
@[simp] lemma h_mul_dh : h * dh = 0 := by apply A6.ext <;> simp [h, dh]
@[simp] lemma dh_mul_h : dh * h = 0 := by apply A6.ext <;> simp [h, dh]
@[simp] lemma hd_mul_h : hd * h = 0 := by apply A6.ext <;> simp [h, hd]
@[simp] lemma h_mul_hd : h * hd = 0 := by apply A6.ext <;> simp [h, hd]
@[simp] lemma hd_mul_hd : hd * hd = 0 := by apply A6.ext <;> simp [hd]
@[simp] lemma dh_mul_dh : dh * dh = 0 := by apply A6.ext <;> simp [dh]

lemma add_self (x : A6) : x + x = 0 := by apply A6.ext <;> simp [CharTwo.add_self_eq_zero]
lemma neg_eq_self (x : A6) : -x = x := rfl

lemma finite_A6 : Finite A6 := by
  refine Finite.of_injective (fun x : A6 => (x.c0, x.c1, x.c2, x.c3, x.c4, x.c5)) ?_
  intro x y h
  apply A6.ext <;> simp_all

end A6

structure R_ring where
  val : A6
  deriving DecidableEq

namespace R_ring

lemma ext {x y : R_ring} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : Zero R_ring := ⟨⟨0⟩⟩
instance : One R_ring := ⟨⟨1⟩⟩
instance : Add R_ring := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg R_ring := ⟨fun x => ⟨-x.val⟩⟩
instance : Mul R_ring := ⟨fun x y => ⟨x.val * y.val⟩⟩

@[simp] lemma zero_val : (0 : R_ring).val = 0 := rfl
@[simp] lemma one_val : (1 : R_ring).val = 1 := rfl
@[simp] lemma add_val (x y : R_ring) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : R_ring) : (-x).val = -x.val := rfl
@[simp] lemma mul_val (x y : R_ring) : (x * y).val = x.val * y.val := rfl

instance : Ring R_ring :=
  Ring.ofMinimalAxioms
    (fun a b c => by apply R_ring.ext; simp [add_assoc])
    (fun a => by apply R_ring.ext; simp)
    (fun a => by apply R_ring.ext; simp [A6.add_self])
    (fun a b c => by apply R_ring.ext; simp [mul_assoc])
    (fun a => by apply R_ring.ext; simp)
    (fun a => by apply R_ring.ext; simp)
    (fun a b c => by apply R_ring.ext; simp [left_distrib])
    (fun a b c => by apply R_ring.ext; simp [right_distrib])

def algHomK2 : K2 →+* R_ring where
  toFun c := ⟨⟨c.c0, c.c0, 0, 0, 0, c.c1⟩⟩
  map_one' := by apply R_ring.ext; apply A6.ext <;> simp
  map_mul' a b := by apply R_ring.ext; apply A6.ext <;> simp <;> ring
  map_zero' := by apply R_ring.ext; apply A6.ext <;> simp
  map_add' a b := by apply R_ring.ext; apply A6.ext <;> simp

instance : Algebra K2 R_ring :=
  RingHom.toAlgebra' algHomK2 (fun c x => by apply R_ring.ext; apply A6.ext <;> simp [algHomK2] <;> ring)

@[simp] lemma algebraMap_c0 (c : K2) : (algebraMap K2 R_ring c).val.c0 = c.c0 := rfl
@[simp] lemma algebraMap_c1 (c : K2) : (algebraMap K2 R_ring c).val.c1 = c.c0 := rfl
@[simp] lemma algebraMap_c2 (c : K2) : (algebraMap K2 R_ring c).val.c2 = 0 := rfl
@[simp] lemma algebraMap_c3 (c : K2) : (algebraMap K2 R_ring c).val.c3 = 0 := rfl
@[simp] lemma algebraMap_c4 (c : K2) : (algebraMap K2 R_ring c).val.c4 = 0 := rfl
@[simp] lemma algebraMap_c5 (c : K2) : (algebraMap K2 R_ring c).val.c5 = c.c1 := rfl

def e1 : R_ring := ⟨A6.e1⟩
def e2 : R_ring := ⟨A6.e2⟩

@[simp] lemma e1_ne_zero : e1 ≠ 0 := by
  intro h; have := congrArg (fun x => x.val.c0) h; simp [e1, A6.e1] at this

@[simp] lemma t_smul_e1 : K2.t • e1 = 0 := by
  rw [Algebra.smul_def]
  apply R_ring.ext; apply A6.ext <;> simp [e1, A6.e1]

end R_ring

structure S_ring where
  val : A6
  deriving DecidableEq

namespace S_ring

lemma ext {x y : S_ring} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : Zero S_ring := ⟨⟨0⟩⟩
instance : One S_ring := ⟨⟨1⟩⟩
instance : Add S_ring := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg S_ring := ⟨fun x => ⟨-x.val⟩⟩
instance : Mul S_ring := ⟨fun x y => ⟨x.val * y.val⟩⟩

@[simp] lemma zero_val : (0 : S_ring).val = 0 := rfl
@[simp] lemma one_val : (1 : S_ring).val = 1 := rfl
@[simp] lemma add_val (x y : S_ring) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : S_ring) : (-x).val = -x.val := rfl
@[simp] lemma mul_val (x y : S_ring) : (x * y).val = x.val * y.val := rfl

instance : Ring S_ring :=
  Ring.ofMinimalAxioms
    (fun a b c => by apply S_ring.ext; simp [add_assoc])
    (fun a => by apply S_ring.ext; simp)
    (fun a => by apply S_ring.ext; simp [A6.add_self])
    (fun a b c => by apply S_ring.ext; simp [mul_assoc])
    (fun a => by apply S_ring.ext; simp)
    (fun a => by apply S_ring.ext; simp)
    (fun a b c => by apply S_ring.ext; simp [left_distrib])
    (fun a b c => by apply S_ring.ext; simp [right_distrib])

def algHomK2 : K2 →+* S_ring where
  toFun c := ⟨⟨c.c0, c.c0, 0, 0, c.c1, c.c1⟩⟩
  map_one' := by apply S_ring.ext; apply A6.ext <;> simp
  map_mul' a b := by apply S_ring.ext; apply A6.ext <;> simp <;> ring
  map_zero' := by apply S_ring.ext; apply A6.ext <;> simp
  map_add' a b := by apply S_ring.ext; apply A6.ext <;> simp

instance : Algebra K2 S_ring :=
  RingHom.toAlgebra' algHomK2 (fun c x => by apply S_ring.ext; apply A6.ext <;> simp [algHomK2] <;> ring)

@[simp] lemma algebraMap_c0 (c : K2) : (algebraMap K2 S_ring c).val.c0 = c.c0 := rfl
@[simp] lemma algebraMap_c1 (c : K2) : (algebraMap K2 S_ring c).val.c1 = c.c0 := rfl
@[simp] lemma algebraMap_c2 (c : K2) : (algebraMap K2 S_ring c).val.c2 = 0 := rfl
@[simp] lemma algebraMap_c3 (c : K2) : (algebraMap K2 S_ring c).val.c3 = 0 := rfl
@[simp] lemma algebraMap_c4 (c : K2) : (algebraMap K2 S_ring c).val.c4 = c.c1 := rfl
@[simp] lemma algebraMap_c5 (c : K2) : (algebraMap K2 S_ring c).val.c5 = c.c1 := rfl

def e1 : S_ring := ⟨A6.e1⟩
def e2 : S_ring := ⟨A6.e2⟩
def dS : S_ring := ⟨A6.d⟩
def hS : S_ring := ⟨A6.h⟩
def hdS : S_ring := ⟨A6.hd⟩
def dhS : S_ring := ⟨A6.dh⟩

@[simp] lemma t_smul_dS : K2.t • dS = 0 := by
  rw [Algebra.smul_def]
  apply S_ring.ext; apply A6.ext <;> simp [dS, A6.d]

end S_ring

def ringEquivRA6 : R_ring ≃+* A6 where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def ringEquivSA6 : S_ring ≃+* A6 where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-! Part 2: Non-flatness of R_ring and S_ring over K2 -/

lemma ideal_span_t_c0 (y : Ideal.span ({K2.t} : Set K2)) : y.1.c0 = 0 := by
  obtain ⟨y, hy⟩ := y
  rw [Ideal.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  simp

def k2ZMod2Module : Module K2 (ZMod 2) where
  smul c z := c.c0 * z
  one_smul z := one_mul z
  mul_smul a b z := mul_assoc a.c0 b.c0 z
  smul_zero a := mul_zero a.c0
  smul_add a x y := mul_add a.c0 x y
  add_smul a b z := add_mul a.c0 b.c0 z
  zero_smul z := zero_mul z

lemma not_flat_R : ¬ Module.Flat K2 R_ring := by
  intro hflat
  letI : Module K2 (ZMod 2) := k2ZMod2Module
  let I : Ideal K2 := Ideal.span {K2.t}
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := R_ring)
    I.subtype (Submodule.subtype_injective I)
  let tMem : I := ⟨K2.t, Ideal.subset_span rfl⟩
  let x : R_ring ⊗[K2] I := R_ring.e1 ⊗ₜ[K2] tMem
  have hzero : I.subtype.lTensor R_ring x = 0 := by
    simp only [x, LinearMap.lTensor_tmul, Submodule.coe_subtype, tMem]
    change R_ring.e1 ⊗ₜ[K2] (K2.t • (1 : K2)) = 0
    rw [← TensorProduct.smul_tmul, R_ring.t_smul_e1, TensorProduct.zero_tmul]
  have hx0 : x = 0 := hinj (hzero.trans (map_zero _).symm)
  let β : R_ring →ₗ[K2] I →ₗ[K2] ZMod 2 :=
    { toFun := fun r =>
        { toFun := fun y => r.val.c0 * y.1.c1
          map_add' := fun y₁ y₂ => by simp [mul_add]
          map_smul' := fun c y => by
            have hy0 := ideal_span_t_c0 y
            change r.val.c0 * (c.c0 * y.1.c1 + c.c1 * y.1.c0) = c.c0 * (r.val.c0 * y.1.c1)
            rw [hy0, mul_zero, add_zero]
            ring }
      map_add' := fun r₁ r₂ => by ext y; simp [add_mul]
      map_smul' := fun c r => by
        ext y
        change (algebraMap K2 R_ring c * r).val.c0 * y.1.c1 = c.c0 * (r.val.c0 * y.1.c1)
        simp [mul_assoc] }
  have hval : TensorProduct.lift β x = 1 := by
    simp [x, β, tMem, R_ring.e1, A6.e1]
  rw [hx0, map_zero] at hval
  exact one_ne_zero hval.symm

lemma not_flat_S : ¬ Module.Flat K2 S_ring := by
  intro hflat
  letI : Module K2 (ZMod 2) := k2ZMod2Module
  let I : Ideal K2 := Ideal.span {K2.t}
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S_ring)
    I.subtype (Submodule.subtype_injective I)
  let tMem : I := ⟨K2.t, Ideal.subset_span rfl⟩
  let x : S_ring ⊗[K2] I := S_ring.dS ⊗ₜ[K2] tMem
  have hzero : I.subtype.lTensor S_ring x = 0 := by
    simp only [x, LinearMap.lTensor_tmul, Submodule.coe_subtype, tMem]
    change S_ring.dS ⊗ₜ[K2] (K2.t • (1 : K2)) = 0
    rw [← TensorProduct.smul_tmul, S_ring.t_smul_dS, TensorProduct.zero_tmul]
  have hx0 : x = 0 := hinj (hzero.trans (map_zero _).symm)
  let β : S_ring →ₗ[K2] I →ₗ[K2] ZMod 2 :=
    { toFun := fun s =>
        { toFun := fun y => s.val.c2 * y.1.c1
          map_add' := fun y₁ y₂ => by simp [mul_add]
          map_smul' := fun c y => by
            have hy0 := ideal_span_t_c0 y
            change s.val.c2 * (c.c0 * y.1.c1 + c.c1 * y.1.c0) = c.c0 * (s.val.c2 * y.1.c1)
            rw [hy0, mul_zero, add_zero]
            ring }
      map_add' := fun s₁ s₂ => by ext y; simp [add_mul]
      map_smul' := fun c s => by
        ext y
        change (algebraMap K2 S_ring c * s).val.c2 * y.1.c1 = c.c0 * (s.val.c2 * y.1.c1)
        simp [mul_assoc] }
  have hval : TensorProduct.lift β x = 1 := by
    simp [x, β, tMem, S_ring.dS, A6.d]
  rw [hx0, map_zero] at hval
  exact one_ne_zero hval.symm

/-! Part 3: RightModA6 endofunctors E2Cube, PhiA6, PsiA6 and homotopy equivalences -/

abbrev RightModA6 := ModuleCat.{0} A6ᵐᵒᵖ

lemma modA6_add_self {M : Type*} [AddCommGroup M] [Module A6ᵐᵒᵖ M] (m : M) : m + m = 0 := by
  have h11 : (1 + 1 : A6) = 0 := A6.add_self 1
  have h : MulOpposite.op (1 + 1 : A6) • m = 0 := by
    rw [h11, MulOpposite.op_zero, zero_smul]
  rwa [MulOpposite.op_add, add_smul, MulOpposite.op_one, one_smul] at h

lemma modA6_neg_eq {M : Type*} [AddCommGroup M] [Module A6ᵐᵒᵖ M] (m : M) : -m = m :=
  neg_eq_of_add_eq_zero_left (modA6_add_self m)

def zsmul2 {M : Type*} [AddCommGroup M] (c : ZMod 2) (m : M) : M :=
  if c = 0 then 0 else m

@[simp] lemma zsmul2_zero {M : Type*} [AddCommGroup M] (m : M) : zsmul2 0 m = 0 := by
  simp [zsmul2]

@[simp] lemma zsmul2_one {M : Type*} [AddCommGroup M] (m : M) : zsmul2 1 m = m := by
  simp [zsmul2]

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

@[simp] lemma zsmul2_smul_zero {M : Type*} [AddCommGroup M] (c : ZMod 2) :
    zsmul2 c (0 : M) = 0 := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

lemma zsmul2_add {M : Type*} [AddCommGroup M] [Module A6ᵐᵒᵖ M] (c : ZMod 2) (x y : M) :
    zsmul2 c (x + y) = zsmul2 c x + zsmul2 c y := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

lemma zsmul2_add_left {M : Type*} [AddCommGroup M] [Module A6ᵐᵒᵖ M] (a b : ZMod 2) (m : M) :
    zsmul2 (a + b) m = zsmul2 a m + zsmul2 b m := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zsmul2, show (1 + 1 : ZMod 2) = 0 by decide, modA6_add_self]

lemma zsmul2_mul {M : Type*} [AddCommGroup M] (a b : ZMod 2) (m : M) :
    zsmul2 (a * b) m = zsmul2 b (zsmul2 a m) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [zsmul2]

lemma zsmul2_map {M N F : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (c : ZMod 2) (m : M) : f (zsmul2 c m) = zsmul2 c (f m) := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

lemma zsmul2_op_smul {M : Type*} [AddCommGroup M] [Module A6ᵐᵒᵖ M]
    (c : ZMod 2) (a : A6) (m : M) :
    MulOpposite.op a • zsmul2 c m = zsmul2 c (MulOpposite.op a • m) := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

lemma zsmul2_eq_op_smul {M : RightModA6} (c : ZMod 2) (m : M) :
    zsmul2 c m = MulOpposite.op (⟨c, c, 0, 0, 0, 0⟩ : A6) • m := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]
  · rw [show (⟨0, 0, 0, 0, 0, 0⟩ : A6) = 0 from rfl, MulOpposite.op_zero, zero_smul]
  · rw [show (⟨1, 1, 0, 0, 0, 0⟩ : A6) = 1 from rfl, MulOpposite.op_one, one_smul]

structure E2Sub (M : RightModA6) where
  val : M
  prop : MulOpposite.op A6.e2 • val = val

namespace E2Sub

lemma ext {M : RightModA6} {x y : E2Sub M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance (M : RightModA6) : Zero (E2Sub M) := ⟨⟨0, by simp⟩⟩
instance (M : RightModA6) : Add (E2Sub M) :=
  ⟨fun x y => ⟨x.val + y.val, by simp [smul_add, x.prop, y.prop]⟩⟩
instance (M : RightModA6) : Neg (E2Sub M) :=
  ⟨fun x => ⟨-x.val, by simp [smul_neg, x.prop]⟩⟩

@[simp] lemma zero_val (M : RightModA6) : (0 : E2Sub M).val = 0 := rfl
@[simp] lemma add_val {M : RightModA6} (x y : E2Sub M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {M : RightModA6} (x : E2Sub M) : (-x).val = -x.val := rfl

instance (M : RightModA6) : AddCommGroup (E2Sub M) where
  add_assoc a b c := by apply E2Sub.ext; simp [add_assoc]
  zero_add a := by apply E2Sub.ext; simp
  add_zero a := by apply E2Sub.ext; simp
  neg_add_cancel a := by apply E2Sub.ext; simp
  add_comm a b := by apply E2Sub.ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma add_self {M : RightModA6} (x : E2Sub M) : x + x = 0 := by
  apply E2Sub.ext; simp [modA6_add_self]

def smul2 {M : RightModA6} (c : ZMod 2) (x : E2Sub M) : E2Sub M :=
  ⟨zsmul2 c x.val, by rw [zsmul2_op_smul, x.prop]⟩

@[simp] lemma smul2_val {M : RightModA6} (c : ZMod 2) (x : E2Sub M) :
    (smul2 c x).val = zsmul2 c x.val := rfl

@[simp] lemma smul2_zero {M : RightModA6} (x : E2Sub M) : smul2 0 x = 0 := by
  apply E2Sub.ext; simp
@[simp] lemma smul2_one {M : RightModA6} (x : E2Sub M) : smul2 1 x = x := by
  apply E2Sub.ext; simp
@[simp] lemma smul2_smul_zero {M : RightModA6} (c : ZMod 2) : smul2 c (0 : E2Sub M) = 0 := by
  apply E2Sub.ext; simp

lemma smul2_add {M : RightModA6} (c : ZMod 2) (x y : E2Sub M) :
    smul2 c (x + y) = smul2 c x + smul2 c y := by
  apply E2Sub.ext; simp [zsmul2_add]

lemma smul2_add_left {M : RightModA6} (a b : ZMod 2) (x : E2Sub M) :
    smul2 (a + b) x = smul2 a x + smul2 b x := by
  apply E2Sub.ext; simp [zsmul2_add_left]

lemma smul2_mul {M : RightModA6} (a b : ZMod 2) (x : E2Sub M) :
    smul2 (a * b) x = smul2 b (smul2 a x) := by
  apply E2Sub.ext; simp [zsmul2_mul]

def map {M N : RightModA6} (f : M ⟶ N) (x : E2Sub M) : E2Sub N :=
  ⟨f x.val, by
    have := congrArg f x.prop
    rw [map_smul] at this
    exact this⟩

@[simp] lemma map_val {M N : RightModA6} (f : M ⟶ N) (x : E2Sub M) :
    (map f x).val = f x.val := rfl

@[simp] lemma map_add {M N : RightModA6} (f : M ⟶ N) (x y : E2Sub M) :
    map f (x + y) = map f x + map f y := by
  apply E2Sub.ext; exact _root_.map_add (ConcreteCategory.hom f) x.val y.val

lemma map_smul2 {M N : RightModA6} (f : M ⟶ N) (c : ZMod 2) (x : E2Sub M) :
    map f (smul2 c x) = smul2 c (map f x) := by
  apply E2Sub.ext; exact zsmul2_map (ConcreteCategory.hom f) c x.val

end E2Sub

structure E2CubeCarrier (M : RightModA6) where
  x0 : E2Sub M
  x1 : E2Sub M
  x2 : E2Sub M

namespace E2CubeCarrier

lemma ext {M : RightModA6} {x y : E2CubeCarrier M}
    (h0 : x.x0 = y.x0) (h1 : x.x1 = y.x1) (h2 : x.x2 = y.x2) : x = y := by
  cases x; cases y; simp_all

instance (M : RightModA6) : Zero (E2CubeCarrier M) := ⟨⟨0, 0, 0⟩⟩
instance (M : RightModA6) : Add (E2CubeCarrier M) :=
  ⟨fun a b => ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2⟩⟩
instance (M : RightModA6) : Neg (E2CubeCarrier M) := ⟨fun a => ⟨-a.x0, -a.x1, -a.x2⟩⟩

@[simp] lemma zero_x0 (M : RightModA6) : (0 : E2CubeCarrier M).x0 = 0 := rfl
@[simp] lemma zero_x1 (M : RightModA6) : (0 : E2CubeCarrier M).x1 = 0 := rfl
@[simp] lemma zero_x2 (M : RightModA6) : (0 : E2CubeCarrier M).x2 = 0 := rfl
@[simp] lemma add_x0 {M : RightModA6} (a b : E2CubeCarrier M) : (a + b).x0 = a.x0 + b.x0 := rfl
@[simp] lemma add_x1 {M : RightModA6} (a b : E2CubeCarrier M) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] lemma add_x2 {M : RightModA6} (a b : E2CubeCarrier M) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] lemma neg_x0 {M : RightModA6} (a : E2CubeCarrier M) : (-a).x0 = -a.x0 := rfl
@[simp] lemma neg_x1 {M : RightModA6} (a : E2CubeCarrier M) : (-a).x1 = -a.x1 := rfl
@[simp] lemma neg_x2 {M : RightModA6} (a : E2CubeCarrier M) : (-a).x2 = -a.x2 := rfl

instance (M : RightModA6) : AddCommGroup (E2CubeCarrier M) where
  add_assoc a b c := by apply E2CubeCarrier.ext <;> simp [add_assoc]
  zero_add a := by apply E2CubeCarrier.ext <;> simp
  add_zero a := by apply E2CubeCarrier.ext <;> simp
  neg_add_cancel a := by apply E2CubeCarrier.ext <;> simp
  add_comm a b := by apply E2CubeCarrier.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (M : RightModA6) : SMul A6ᵐᵒᵖ (E2CubeCarrier M) where
  smul r a :=
    let s := r.unop
    ⟨E2Sub.smul2 s.c1 a.x0,
     E2Sub.smul2 s.c0 a.x1 + E2Sub.smul2 s.c2 a.x0,
     E2Sub.smul2 s.c1 a.x2 + E2Sub.smul2 s.c3 a.x1 + E2Sub.smul2 s.c5 a.x0⟩

@[simp] lemma smul_x0' {M : RightModA6} (r : A6ᵐᵒᵖ) (a : E2CubeCarrier M) :
    (r • a).x0 = E2Sub.smul2 r.unop.c1 a.x0 := rfl
@[simp] lemma smul_x1' {M : RightModA6} (r : A6ᵐᵒᵖ) (a : E2CubeCarrier M) :
    (r • a).x1 = E2Sub.smul2 r.unop.c0 a.x1 + E2Sub.smul2 r.unop.c2 a.x0 := rfl
@[simp] lemma smul_x2' {M : RightModA6} (r : A6ᵐᵒᵖ) (a : E2CubeCarrier M) :
    (r • a).x2 =
      E2Sub.smul2 r.unop.c1 a.x2 + E2Sub.smul2 r.unop.c3 a.x1 + E2Sub.smul2 r.unop.c5 a.x0 := rfl

@[simp] lemma smul_x0 {M : RightModA6} (s : A6) (a : E2CubeCarrier M) :
    (MulOpposite.op s • a).x0 = E2Sub.smul2 s.c1 a.x0 := rfl
@[simp] lemma smul_x1 {M : RightModA6} (s : A6) (a : E2CubeCarrier M) :
    (MulOpposite.op s • a).x1 = E2Sub.smul2 s.c0 a.x1 + E2Sub.smul2 s.c2 a.x0 := rfl
@[simp] lemma smul_x2 {M : RightModA6} (s : A6) (a : E2CubeCarrier M) :
    (MulOpposite.op s • a).x2 =
      E2Sub.smul2 s.c1 a.x2 + E2Sub.smul2 s.c3 a.x1 + E2Sub.smul2 s.c5 a.x0 := rfl

instance (M : RightModA6) : Module A6ᵐᵒᵖ (E2CubeCarrier M) where
  one_smul a := by apply E2CubeCarrier.ext <;> simp [MulOpposite.unop_one]
  mul_smul r t a := by
    apply E2CubeCarrier.ext
    · simp [MulOpposite.unop_mul, E2Sub.smul2_mul]
    · simp only [smul_x1', smul_x0', MulOpposite.unop_mul, A6.mul_c0, A6.mul_c2,
        E2Sub.smul2_add_left, E2Sub.smul2_add, E2Sub.smul2_mul]
      abel
    · simp only [smul_x2', smul_x1', smul_x0', MulOpposite.unop_mul, A6.mul_c1, A6.mul_c3,
        A6.mul_c5, E2Sub.smul2_add_left, E2Sub.smul2_add, E2Sub.smul2_mul]
      abel
  smul_zero r := by apply E2CubeCarrier.ext <;> simp
  smul_add r a b := by
    apply E2CubeCarrier.ext <;> simp only [smul_x0', smul_x1', smul_x2', add_x0, add_x1, add_x2,
      E2Sub.smul2_add] <;> abel
  add_smul r t a := by
    apply E2CubeCarrier.ext <;> simp only [smul_x0', smul_x1', smul_x2', add_x0, add_x1, add_x2,
      MulOpposite.unop_add, A6.add_c0, A6.add_c1, A6.add_c2, A6.add_c3, A6.add_c5,
      E2Sub.smul2_add_left] <;> abel
  zero_smul a := by apply E2CubeCarrier.ext <;> simp [MulOpposite.unop_zero]

end E2CubeCarrier

lemma modHom_ext {R : Type*} [Ring R] {M N : ModuleCat R} {f g : M ⟶ N}
    (h : ∀ x : M, f x = g x) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext h)

@[simp] lemma modCat_add_apply {R : Type*} [Ring R] {M N : ModuleCat R}
    (f g : M ⟶ N) (x : M) : (f + g) x = f x + g x := rfl

@[simp] lemma modCat_neg_apply {R : Type*} [Ring R] {M N : ModuleCat R}
    (f : M ⟶ N) (x : M) : (-f) x = -f x := rfl

@[simp] lemma modCat_zero_apply {R : Type*} [Ring R] {M N : ModuleCat R} (x : M) :
    (0 : M ⟶ N) x = 0 := rfl

@[simp] lemma modCat_ofHom_apply {R : Type*} [Ring R] {X Y : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (x : ModuleCat.of R X) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom ((ModuleCat.ofHom f))) x = f x := rfl

@[simp] lemma modOf_sub_add_val {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (S : Submodule R A) (x y : ModuleCat.of R S) : (x + y).1 = x.1 + y.1 := rfl

@[simp] lemma modOf_sub_smul_val {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (S : Submodule R A) (r : R) (x : ModuleCat.of R S) : (r • x).1 = r • x.1 := rfl

@[simp] lemma d_comp_d_apply {C_mod : CochainComplex RightModA6 ℤ} (i j k : ℤ) (x : C_mod.X i) :
    C_mod.d j k (C_mod.d i j x) = 0 := by
  rw [← CategoryTheory.comp_apply, C_mod.d_comp_d]
  rfl

@[simp] lemma d_comp_d_hom_apply {C_mod : CochainComplex RightModA6 ℤ} (i j k : ℤ) (x : C_mod.X i) :
    (C_mod.d j k).hom ((C_mod.d i j).hom x) = 0 :=
  d_comp_d_apply i j k x

@[simp] lemma zsmul2_modHom_map {M N : RightModA6} (f : M ⟶ N) (c : ZMod 2) (m : M) :
    f (zsmul2 c m) = zsmul2 c (f m) := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

@[simp] lemma zsmul2_modHom_hom_map {M N : RightModA6} (f : M ⟶ N) (c : ZMod 2) (m : M) :
    f.hom (zsmul2 c m) = zsmul2 c (f.hom m) := by
  rcases zmod2_cases c with rfl | rfl <;> simp [zsmul2]

@[simp] lemma prod_add_fst' {A B : Type*} [Add A] [Add B] (p q : A × B) :
    (p + q).1 = p.1 + q.1 := rfl

@[simp] lemma prod_add_snd' {A B : Type*} [Add A] [Add B] (p q : A × B) :
    (p + q).2 = p.2 + q.2 := rfl

@[simp] lemma prod_smul_fst' {R A B : Type*} [SMul R A] [SMul R B] (r : R) (p : A × B) :
    (r • p).1 = r • p.1 := rfl

@[simp] lemma prod_smul_snd' {R A B : Type*} [SMul R A] [SMul R B] (r : R) (p : A × B) :
    (r • p).2 = r • p.2 := rfl

@[simp] lemma modOf_prod_zero_fst {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] : (0 : ModuleCat.of R (A × B)).1 = 0 := rfl

@[simp] lemma modOf_prod_zero_snd {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] : (0 : ModuleCat.of R (A × B)).2 = 0 := rfl

@[simp] lemma modOf_prod_add_fst {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (p q : ModuleCat.of R (A × B)) :
    (p + q).1 = p.1 + q.1 := rfl

@[simp] lemma modOf_prod_add_snd {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (p q : ModuleCat.of R (A × B)) :
    (p + q).2 = p.2 + q.2 := rfl

@[simp] lemma modOf_prod_smul_fst {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (r : R) (p : ModuleCat.of R (A × B)) :
    (r • p).1 = r • p.1 := rfl

@[simp] lemma modOf_prod_smul_snd {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (r : R) (p : ModuleCat.of R (A × B)) :
    (r • p).2 = r • p.2 := rfl

@[simp] lemma zsmul2_prod_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] (c : ZMod 2) (p : A × B) :
    (zsmul2 c p).1 = zsmul2 c p.1 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_prod_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B] (c : ZMod 2) (p : A × B) :
    (zsmul2 c p).2 = zsmul2 c p.2 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_modOf_prod_fst {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (c : ZMod 2) (p : ModuleCat.of R (A × B)) :
    (zsmul2 c p).1 = zsmul2 c p.1 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_modOf_prod_snd {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (c : ZMod 2) (p : ModuleCat.of R (A × B)) :
    (zsmul2 c p).2 = zsmul2 c p.2 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_cube_x0 {M : RightModA6} (c : ZMod 2) (a : E2CubeCarrier M) :
    (zsmul2 c a).x0 = E2Sub.smul2 c a.x0 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_cube_x1 {M : RightModA6} (c : ZMod 2) (a : E2CubeCarrier M) :
    (zsmul2 c a).x1 = E2Sub.smul2 c a.x1 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

@[simp] lemma zsmul2_cube_x2 {M : RightModA6} (c : ZMod 2) (a : E2CubeCarrier M) :
    (zsmul2 c a).x2 = E2Sub.smul2 c a.x2 := by
  rcases zmod2_cases c with rfl | rfl <;> rfl

def e2CubeMap {M N : RightModA6} (f : M ⟶ N) :
    ModuleCat.of A6ᵐᵒᵖ (E2CubeCarrier M) ⟶ ModuleCat.of A6ᵐᵒᵖ (E2CubeCarrier N) :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨E2Sub.map f a.x0, E2Sub.map f a.x1, E2Sub.map f a.x2⟩
      map_add' := fun a b => by
        apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> exact map_add f.hom _ _
      map_smul' := fun r a => by
        induction r using MulOpposite.rec' with
        | h s =>
          simp only [RingHom.id_apply]
          apply E2CubeCarrier.ext <;> apply E2Sub.ext <;>
            simp only [E2CubeCarrier.smul_x0, E2CubeCarrier.smul_x1, E2CubeCarrier.smul_x2,
              E2Sub.map_val, E2Sub.add_val, E2Sub.smul2_val]
          · rw [zsmul2_map]
          · rw [map_add, zsmul2_map, zsmul2_map]
          · rw [map_add, map_add, zsmul2_map, zsmul2_map, zsmul2_map] }

@[simp] lemma e2CubeMap_apply {M N : RightModA6} (f : M ⟶ N) (a : E2CubeCarrier M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (CategoryTheory.ConcreteCategory.hom (e2CubeMap f)) a =
      (⟨E2Sub.map f a.x0, E2Sub.map f a.x1, E2Sub.map f a.x2⟩ : E2CubeCarrier N) := rfl

@[simp] lemma e2CubeMap_hom_apply {M N : RightModA6} (f : M ⟶ N) (a : E2CubeCarrier M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      ((e2CubeMap f).hom) a =
      (⟨E2Sub.map f a.x0, E2Sub.map f a.x1, E2Sub.map f a.x2⟩ : E2CubeCarrier N) := rfl

abbrev e2Cube : RightModA6 ⥤ RightModA6 where
  obj M := ModuleCat.of A6ᵐᵒᵖ (E2CubeCarrier M)
  map f := e2CubeMap f
  map_id M := by refine modHom_ext fun a => ?_; apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> simp
  map_comp f g := by refine modHom_ext fun a => ?_; apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> simp

@[simp] lemma e2Cube_map_apply {M N : RightModA6} (f : M ⟶ N) (a : e2Cube.obj M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (e2Cube.map f)) a = ⟨E2Sub.map f a.x0, E2Sub.map f a.x1, E2Sub.map f a.x2⟩ := rfl

@[simp] lemma e2Cube_map_hom_apply {M N : RightModA6} (f : M ⟶ N) (a : e2Cube.obj M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) ((e2Cube.map f).hom) a = ⟨E2Sub.map f a.x0, E2Sub.map f a.x1, E2Sub.map f a.x2⟩ := rfl

@[simp] lemma e2Cube_zero_x0 (M : RightModA6) : (0 : e2Cube.obj M).x0 = 0 := rfl
@[simp] lemma e2Cube_zero_x1 (M : RightModA6) : (0 : e2Cube.obj M).x1 = 0 := rfl
@[simp] lemma e2Cube_zero_x2 (M : RightModA6) : (0 : e2Cube.obj M).x2 = 0 := rfl
@[simp] lemma e2Cube_add_x0 {M : RightModA6} (a b : e2Cube.obj M) : (a + b).x0 = a.x0 + b.x0 := rfl
@[simp] lemma e2Cube_add_x1 {M : RightModA6} (a b : e2Cube.obj M) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] lemma e2Cube_add_x2 {M : RightModA6} (a b : e2Cube.obj M) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] lemma e2Cube_smul_x0 {M : RightModA6} (r : A6ᵐᵒᵖ) (a : e2Cube.obj M) :
    (r • a).x0 = E2Sub.smul2 r.unop.c1 a.x0 := rfl
@[simp] lemma e2Cube_smul_x1 {M : RightModA6} (r : A6ᵐᵒᵖ) (a : e2Cube.obj M) :
    (r • a).x1 = E2Sub.smul2 r.unop.c0 a.x1 + E2Sub.smul2 r.unop.c2 a.x0 := rfl
@[simp] lemma e2Cube_smul_x2 {M : RightModA6} (r : A6ᵐᵒᵖ) (a : e2Cube.obj M) :
    (r • a).x2 = E2Sub.smul2 r.unop.c1 a.x2 + E2Sub.smul2 r.unop.c3 a.x1 + E2Sub.smul2 r.unop.c5 a.x0 := rfl

instance : e2Cube.Additive where
  map_add {M N} f g := by
    ext a
    apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> rfl

lemma e2Cube_acyclic {X : CochainComplex RightModA6 ℤ} (hX : X.Acyclic) :
    ((e2Cube.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff]
  change ((e2Cube.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).sc n |>.Exact
  rw [ShortComplex.moduleCat_exact_iff]
  intro a ha
  have hx := hX n
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at hx
  have h0 : (X.sc n).g a.x0.val = 0 := congrArg E2Sub.val (congrArg E2CubeCarrier.x0 ha)
  have h1 : (X.sc n).g a.x1.val = 0 := congrArg E2Sub.val (congrArg E2CubeCarrier.x1 ha)
  have h2 : (X.sc n).g a.x2.val = 0 := congrArg E2Sub.val (congrArg E2CubeCarrier.x2 ha)
  obtain ⟨y0, hy0⟩ := hx a.x0.val h0
  obtain ⟨y1, hy1⟩ := hx a.x1.val h1
  obtain ⟨y2, hy2⟩ := hx a.x2.val h2
  let b0 : E2Sub ((X.sc n).X₁) :=
    ⟨MulOpposite.op A6.e2 • y0, by rw [← mul_smul, ← MulOpposite.op_mul, A6.e2_mul_e2]⟩
  let b1 : E2Sub ((X.sc n).X₁) :=
    ⟨MulOpposite.op A6.e2 • y1, by rw [← mul_smul, ← MulOpposite.op_mul, A6.e2_mul_e2]⟩
  let b2 : E2Sub ((X.sc n).X₁) :=
    ⟨MulOpposite.op A6.e2 • y2, by rw [← mul_smul, ← MulOpposite.op_mul, A6.e2_mul_e2]⟩
  refine ⟨⟨b0, b1, b2⟩, ?_⟩
  apply E2CubeCarrier.ext <;> apply E2Sub.ext <;>
    simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
      e2Cube_map_apply, e2CubeMap_apply, E2Sub.map_val, b0, b1, b2] <;>
    (change (X.sc n).f (MulOpposite.op A6.e2 • _) = _
     rw [map_smul]
     first | (rw [hy0]; exact a.x0.prop) | (rw [hy1]; exact a.x1.prop) | (rw [hy2]; exact a.x2.prop))

lemma op_smul_dh_e2 {M : RightModA6} (m : M) :
    MulOpposite.op A6.e2 • (MulOpposite.op A6.dh • m) = MulOpposite.op A6.dh • m := by
  rw [← mul_smul, ← MulOpposite.op_mul, A6.dh_mul_e2]

lemma op_smul_h_e2 {M : RightModA6} (m : M) :
    MulOpposite.op A6.e2 • (MulOpposite.op A6.h • m) = MulOpposite.op A6.h • m := by
  rw [← mul_smul, ← MulOpposite.op_mul, A6.h_mul_e2]

lemma op_smul_e2_e2 {M : RightModA6} (m : M) :
    MulOpposite.op A6.e2 • (MulOpposite.op A6.e2 • m) = MulOpposite.op A6.e2 • m := by
  rw [← mul_smul, ← MulOpposite.op_mul, A6.e2_mul_e2]

def deltaMap (M : RightModA6) : M ⟶ e2Cube.obj M :=
  ModuleCat.ofHom
    { toFun := fun m =>
        ⟨⟨MulOpposite.op A6.dh • m, op_smul_dh_e2 m⟩,
         ⟨MulOpposite.op A6.h • m, op_smul_h_e2 m⟩,
         ⟨MulOpposite.op A6.e2 • m, op_smul_e2_e2 m⟩⟩
      map_add' := fun x y => by apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> simp [smul_add]
      map_smul' := fun r m => by
        induction r using MulOpposite.rec' with
        | h s =>
          apply E2CubeCarrier.ext <;> apply E2Sub.ext <;> simp only [RingHom.id_apply,
            e2Cube_smul_x0, e2Cube_smul_x1, e2Cube_smul_x2, MulOpposite.unop_op,
            E2CubeCarrier.smul_x0, E2CubeCarrier.smul_x1, E2CubeCarrier.smul_x2,
            e2Cube_add_x0, e2Cube_add_x1, e2Cube_add_x2,
            E2Sub.add_val, E2Sub.smul2_val, zsmul2_eq_op_smul, ← mul_smul,
            ← MulOpposite.op_mul, ← add_smul, ← MulOpposite.op_add]
          all_goals congr 2; apply A6.ext <;> simp [A6.dh, A6.h, A6.e2] }

def deltaNT : 𝟭 RightModA6 ⟶ e2Cube where
  app M := deltaMap M
  naturality M N f := by
    refine modHom_ext fun m => ?_
    apply E2CubeCarrier.ext <;> apply E2Sub.ext <;>
      simp [deltaMap, e2Cube, LinearMap.coe_mk, AddHom.coe_mk, map_smul]

@[simp] lemma deltaMap_x0 {M : RightModA6} (m : M) :
    (E2CubeCarrier.x0 (M := M) (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (deltaMap M)) m)).val = MulOpposite.op A6.dh • m := rfl
@[simp] lemma deltaMap_x1 {M : RightModA6} (m : M) :
    (E2CubeCarrier.x1 (M := M) (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (deltaMap M)) m)).val = MulOpposite.op A6.h • m := rfl
@[simp] lemma deltaMap_x2 {M : RightModA6} (m : M) :
    (E2CubeCarrier.x2 (M := M) (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (deltaMap M)) m)).val = MulOpposite.op A6.e2 • m := rfl

@[simp] lemma deltaMap_hom_x0 {M : RightModA6} (m : M) :
    ((deltaMap M).hom m).x0.val = MulOpposite.op A6.dh • m := rfl
@[simp] lemma deltaMap_hom_x1 {M : RightModA6} (m : M) :
    ((deltaMap M).hom m).x1.val = MulOpposite.op A6.h • m := rfl
@[simp] lemma deltaMap_hom_x2 {M : RightModA6} (m : M) :
    ((deltaMap M).hom m).x2.val = MulOpposite.op A6.e2 • m := rfl

@[simp] lemma deltaNT_app_x0 {M : RightModA6} (m : M) :
    (deltaNT.app M m).x0.val = MulOpposite.op A6.dh • m := rfl
@[simp] lemma deltaNT_app_x1 {M : RightModA6} (m : M) :
    (deltaNT.app M m).x1.val = MulOpposite.op A6.h • m := rfl
@[simp] lemma deltaNT_app_x2 {M : RightModA6} (m : M) :
    (deltaNT.app M m).x2.val = MulOpposite.op A6.e2 • m := rfl

@[simp] lemma deltaNT_app_hom_x0 {M : RightModA6} (m : M) :
    ((deltaNT.app M).hom m).x0.val = MulOpposite.op A6.dh • m := rfl
@[simp] lemma deltaNT_app_hom_x1 {M : RightModA6} (m : M) :
    ((deltaNT.app M).hom m).x1.val = MulOpposite.op A6.h • m := rfl
@[simp] lemma deltaNT_app_hom_x2 {M : RightModA6} (m : M) :
    ((deltaNT.app M).hom m).x2.val = MulOpposite.op A6.e2 • m := rfl

def muMap (M : RightModA6) : e2Cube.obj M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun a => a.x0.val + MulOpposite.op A6.d • a.x1.val + MulOpposite.op A6.dh • a.x2.val
      map_add' := fun a b => by simp [smul_add]; abel
      map_smul' := fun r a => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        simp only [RingHom.id_apply, e2Cube_smul_x0, e2Cube_smul_x1, e2Cube_smul_x2,
          MulOpposite.unop_op, E2CubeCarrier.smul_x0,
          E2CubeCarrier.smul_x1, E2CubeCarrier.smul_x2, E2Sub.add_val, E2Sub.smul2_val,
          smul_add, zsmul2_eq_op_smul]
        have hx0 : a.x0.val = MulOpposite.op A6.e2 • a.x0.val := a.x0.prop.symm
        have hx1 : a.x1.val = MulOpposite.op A6.e2 • a.x1.val := a.x1.prop.symm
        have hx2 : a.x2.val = MulOpposite.op A6.e2 • a.x2.val := a.x2.prop.symm
        conv_lhs =>
          rw [hx0, hx1, hx2]
          simp only [← mul_smul, ← MulOpposite.op_mul]
        conv_rhs =>
          rw [hx0, hx1, hx2]
          simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul]
        have h0 : A6.e2 * ⟨s.c1, s.c1, 0, 0, 0, 0⟩ + A6.e2 * ⟨s.c2, s.c2, 0, 0, 0, 0⟩ * A6.d +
            A6.e2 * ⟨s.c5, s.c5, 0, 0, 0, 0⟩ * A6.dh = A6.e2 * s := by
          apply A6.ext <;> simp [A6.e2, A6.d, A6.dh]
        have h1 : A6.e2 * ⟨s.c0, s.c0, 0, 0, 0, 0⟩ * A6.d +
            A6.e2 * ⟨s.c3, s.c3, 0, 0, 0, 0⟩ * A6.dh = A6.e2 * A6.d * s := by
          apply A6.ext <;> simp [A6.e2, A6.d, A6.dh]
        have h2 : A6.e2 * ⟨s.c1, s.c1, 0, 0, 0, 0⟩ * A6.dh = A6.e2 * A6.dh * s := by
          apply A6.ext <;> simp [A6.e2, A6.dh]
        rw [← h0, ← h1, ← h2]
        simp only [MulOpposite.op_add, add_smul]
        abel }

def muNT : e2Cube ⟶ 𝟭 RightModA6 where
  app M := muMap M
  naturality M N f := by
    refine modHom_ext fun a => ?_
    simp [muMap, e2Cube, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]

@[simp] lemma muMap_apply {M : RightModA6} (a : e2Cube.obj M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (muMap M)) a = a.x0.val + MulOpposite.op A6.d • a.x1.val + MulOpposite.op A6.dh • a.x2.val :=
  rfl

@[simp] lemma muMap_hom_apply {M : RightModA6} (a : e2Cube.obj M) :
    (muMap M).hom a = a.x0.val + MulOpposite.op A6.d • a.x1.val + MulOpposite.op A6.dh • a.x2.val :=
  rfl

@[simp] lemma muNT_app_apply {M : RightModA6} (a : e2Cube.obj M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (muNT.app M)) a = a.x0.val + MulOpposite.op A6.d • a.x1.val + MulOpposite.op A6.dh • a.x2.val :=
  rfl

@[simp] lemma muNT_app_hom_apply {M : RightModA6} (a : e2Cube.obj M) :
    (muNT.app M).hom a = a.x0.val + MulOpposite.op A6.d • a.x1.val + MulOpposite.op A6.dh • a.x2.val :=
  rfl

lemma deltaMap_naturality {M N : RightModA6} (f : M ⟶ N) (m : M) :
    e2Cube.map f (deltaMap M m) = deltaMap N (f m) :=
  (congrArg (fun k => k m) (deltaNT.naturality f)).symm

lemma muMap_naturality {M N : RightModA6} (f : M ⟶ N) (a : e2Cube.obj M) :
    f (muMap M a) = muMap N (e2Cube.map f a) :=
  (congrArg (fun k => k a) (muNT.naturality f)).symm

lemma XIsoOfEq_hom_d_early {C_mod : CochainComplex RightModA6 ℤ} {i i' j j' : ℤ}
    (hi : i = i') (hj : j = j') (x : C_mod.X i) :
    (C_mod.XIsoOfEq hj).hom (C_mod.d i j x) = C_mod.d i' j' ((C_mod.XIsoOfEq hi).hom x) := by
  subst hi hj
  simp

lemma XIsoOfEq_hom_f {X Y : CochainComplex RightModA6 ℤ} (f : X ⟶ Y) {i j : ℤ}
    (h : i = j) (x : X.X i) :
    (Y.XIsoOfEq h).hom (f.f i x) = f.f j ((X.XIsoOfEq h).hom x) := by
  subst h
  simp

lemma XIsoOfEq_inv_f {X Y : CochainComplex RightModA6 ℤ} (f : X ⟶ Y) {i j : ℤ}
    (h : i = j) (x : X.X j) :
    (Y.XIsoOfEq h).inv (f.f j x) = f.f i ((X.XIsoOfEq h).inv x) := by
  subst h
  simp

@[simp] lemma XIsoOfEq_hom_hom_apply {C_mod : CochainComplex RightModA6 ℤ} {i j k : ℤ}
    (h1 : i = j) (h2 : j = k) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h2).hom ((C_mod.XIsoOfEq h1).hom x) =
      (C_mod.XIsoOfEq (h1.trans h2)).hom x := by
  subst h1 h2
  rfl

@[simp] lemma XIsoOfEq_hom_hom_hom_apply {C_mod : CochainComplex RightModA6 ℤ} {i j k : ℤ}
    (h1 : i = j) (h2 : j = k) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h2).hom.hom ((C_mod.XIsoOfEq h1).hom.hom x) =
      (C_mod.XIsoOfEq (h1.trans h2)).hom.hom x := by
  subst h1 h2
  rfl

@[simp] lemma XIsoOfEq_hom_self_apply {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h).hom x = x := by
  simp

@[simp] lemma XIsoOfEq_hom_self_hom_apply {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h).hom.hom x = x := by
  simp

@[simp] lemma XIsoOfEq_inv_self_apply {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h).inv x = x := by
  simp

@[simp] lemma XIsoOfEq_inv_self_hom_apply {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (x : C_mod.X i) :
    (C_mod.XIsoOfEq h).inv.hom x = x := by
  simp

@[simp] lemma e2Cube_map_XIsoOfEq_self {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (v : e2Cube.obj (C_mod.X i)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (CategoryTheory.ConcreteCategory.hom (e2Cube.map (C_mod.XIsoOfEq h).hom)) v = v := by
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, CategoryTheory.Functor.map_id]
  rfl

@[simp] lemma e2Cube_map_XIsoOfEq_self_hom {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (v : e2Cube.obj (C_mod.X i)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) ((e2Cube.map (C_mod.XIsoOfEq h).hom).hom) v = v := by
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, CategoryTheory.Functor.map_id]
  rfl

@[simp] lemma e2Cube_map_XIsoOfEq_comp {C_mod : CochainComplex RightModA6 ℤ} {i j k : ℤ}
    (h1 : i = j) (h2 : j = k) (v : e2Cube.obj (C_mod.X i)) :
    e2Cube.map (C_mod.XIsoOfEq h2).hom (e2Cube.map (C_mod.XIsoOfEq h1).hom v) =
      e2Cube.map (C_mod.XIsoOfEq (h1.trans h2)).hom v := by
  subst h1 h2
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, CategoryTheory.Functor.map_id]
  rfl

@[simp] lemma E2Sub_map_XIsoOfEq_self {C_mod : CochainComplex RightModA6 ℤ} {i : ℤ}
    (h : i = i) (u : E2Sub (C_mod.X i)) :
    E2Sub.map (C_mod.XIsoOfEq h).hom u = u := by
  apply E2Sub.ext
  simp


end OMA.P_mo_230079

universe w v u

/-! Section G1 -/

namespace OMA.P_mo_230079



section Gen
variable {C : Type u} [Category.{v} C] [Abelian C]
  [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
variable {F G : C ⥤ C} [F.Additive] [G.Additive] (α : F ⟶ G)

omit [Abelian C] in
lemma c2 [Preadditive C] [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
    {X Y : C} (f : X ⟶ Y) : f + f = 0 := hc.out X Y f

omit [Abelian C] in
lemma c2neg [Preadditive C] [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
    {X Y : C} (f : X ⟶ Y) : -f = f := neg_eq_of_add_eq_zero_left (c2 f)

omit [Abelian C] in
lemma c2s [Preadditive C] [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
    {X Y : C} (f : X ⟶ Y) : (2 : ℤ) • f = 0 := by rw [two_smul]; exact c2 f

omit [Abelian C] in
lemma c2n [Preadditive C] [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
    {X Y : C} (f : X ⟶ Y) : (2 : ℕ) • f = 0 := by rw [two_smul]; exact c2 f

open Limits

noncomputable def conD (X : CochainComplex C ℤ) (n m : ℤ) :
    (F.obj (X.X (n + 1)) ⊞ G.obj (X.X n) : C) ⟶ (F.obj (X.X (m + 1)) ⊞ G.obj (X.X m) : C) :=
  if h : n + 1 = m then
    biprod.fst ≫ F.map (X.d (n + 1) (m + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ G.map (X.XIsoOfEq h).hom ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n m) ≫ biprod.inr
  else 0

omit hc [F.Additive] [G.Additive] in
lemma conD_succ (X : CochainComplex C ℤ) (n : ℤ) :
    conD α X n (n + 1) = biprod.fst ≫ F.map (X.d (n + 1) (n + 1 + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n (n + 1)) ≫ biprod.inr := by
  simp [conD]

noncomputable abbrev conObj (X : CochainComplex C ℤ) : CochainComplex C ℤ where
  X n := (F.obj (X.X (n + 1)) ⊞ G.obj (X.X n) : C)
  d n m := conD α X n m
  shape n m hnm := dif_neg (by simpa using hnm)
  d_comp_d' n m k hnm hmk := by
    subst hnm hmk
    simp only [conD_succ, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
      zero_comp, comp_zero, add_zero, zero_add, ← NatTrans.naturality_assoc, ← F.map_comp_assoc,
      ← G.map_comp_assoc, X.d_comp_d, F.map_zero, G.map_zero, c2]

lemma conObj_d (X : CochainComplex C ℤ) (n : ℤ) :
    (conObj α X).d n (n + 1) = biprod.fst ≫ F.map (X.d (n + 1) (n + 1 + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n (n + 1)) ≫ biprod.inr := conD_succ α X n

lemma conObj_d' (X : CochainComplex C ℤ) (n m : ℤ) (h : n + 1 = m) :
    (conObj α X).d n m = biprod.fst ≫ F.map (X.d (n + 1) (m + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ G.map (X.XIsoOfEq h).hom ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n m) ≫ biprod.inr := dif_pos h

noncomputable abbrev conMap {X Y : CochainComplex C ℤ} (f : X ⟶ Y) : conObj α X ⟶ conObj α Y where
  f n := biprod.map (F.map (f.f (n + 1))) (G.map (f.f n))
  comm' n m hnm := by
    subst hnm
    simp only [conD_succ, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      biprod.map_fst_assoc, biprod.map_snd_assoc, biprod.inl_map, biprod.inr_map,
      ← F.map_comp_assoc, ← G.map_comp_assoc, HomologicalComplex.Hom.comm,
      ← NatTrans.naturality_assoc]

noncomputable abbrev con : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj X := conObj α X
  map f := conMap α f
  map_id X := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    change biprod.map (F.map (𝟙 (X.X (n + 1)))) (G.map (𝟙 (X.X n))) =
      𝟙 (F.obj (X.X (n + 1)) ⊞ G.obj (X.X n))
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  map_comp {X Y Z} f g := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    change biprod.map (F.map (f.f (n + 1) ≫ g.f (n + 1))) (G.map (f.f n ≫ g.f n)) =
      biprod.map (F.map (f.f (n + 1))) (G.map (f.f n)) ≫
        biprod.map (F.map (g.f (n + 1))) (G.map (g.f n))
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma con_map_f {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) :
    ((con α).map f).f n = biprod.map (F.map (f.f (n + 1))) (G.map (f.f n)) := rfl

lemma con_obj_d (X : CochainComplex C ℤ) (n : ℤ) :
    ((con α).obj X).d n (n + 1) = biprod.fst ≫ F.map (X.d (n + 1) (n + 1 + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n (n + 1)) ≫ biprod.inr := conD_succ α X n

instance : (con α).Additive where
  map_add {X Y} f g := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    change biprod.map (F.map ((f + g).f (n + 1))) (G.map ((f + g).f n)) =
      biprod.map (F.map (f.f (n + 1))) (G.map (f.f n)) +
      biprod.map (F.map (g.f (n + 1))) (G.map (g.f n))
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma con_acyclic
    (hF : ∀ X : CochainComplex C ℤ, X.Acyclic → ((F.mapHomologicalComplex (.up ℤ)).obj X).Acyclic)
    (hG : ∀ X : CochainComplex C ℤ, X.Acyclic → ((G.mapHomologicalComplex (.up ℤ)).obj X).Acyclic)
    (X : CochainComplex C ℤ) (hX : X.Acyclic) : ((con α).obj X).Acyclic := by
  intro m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements _ n (n + 1) (n + 1 + 1)
    (by simp) (by simp)]
  intro A x₂ hx₂
  rw [con_obj_d] at hx₂
  have hF' := hF X hX (n + 1 + 1)
  rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements _ (n + 1) (n + 1 + 1) (n + 1 + 1 + 1)
    (by simp) (by simp)] at hF'
  have hG' := hG X hX (n + 1)
  rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements _ n (n + 1) (n + 1 + 1)
    (by simp) (by simp)] at hG'
  have h1 := congrArg (fun k => k ≫ biprod.fst) hx₂
  have h2 := congrArg (fun k => k ≫ biprod.snd) hx₂
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, biprod.inl_fst,
    biprod.inr_fst, biprod.inl_snd, biprod.inr_snd, comp_zero, zero_comp, add_zero, zero_add,
    Category.comp_id] at h1 h2
  obtain ⟨A1, π1, hπ1, (x1 : A1 ⟶ F.obj (X.X (n + 1))), hx1⟩ := hF' (x₂ ≫ biprod.fst) ((Category.assoc _ _ _).trans h1)
  obtain ⟨A2, π2, hπ2, (y1 : A2 ⟶ G.obj (X.X n)), hy1⟩ := hG' (π1 ≫ x₂ ≫ biprod.snd + x1 ≫ α.app _) (by
    change (π1 ≫ x₂ ≫ biprod.snd + x1 ≫ α.app (X.X (n + 1))) ≫ G.map (X.d (n + 1) (n + 1 + 1)) = 0
    change π1 ≫ x₂ ≫ biprod.fst = x1 ≫ F.map (X.d (n + 1) (n + 1 + 1)) at hx1
    have hx1' := congrArg (fun k => k ≫ α.app (X.X (n + 1 + 1))) hx1
    simp only [Category.assoc] at hx1'
    simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.naturality]
    rw [← hx1', ← Preadditive.comp_add, (add_comm _ _).trans h2, comp_zero])
  change π1 ≫ x₂ ≫ biprod.fst = x1 ≫ F.map (X.d (n + 1) (n + 1 + 1)) at hx1
  change π2 ≫ (π1 ≫ x₂ ≫ biprod.snd + x1 ≫ α.app (X.X (n + 1))) = y1 ≫ G.map (X.d n (n + 1)) at hy1
  refine ⟨A2, π2 ≫ π1, epi_comp _ _, (π2 ≫ x1) ≫ biprod.inl + y1 ≫ biprod.inr, ?_⟩
  rw [con_obj_d]
  apply biprod.hom_ext
  · simp [hx1]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, biprod.inl_fst_assoc,
      biprod.inr_fst_assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc, biprod.inl_snd,
      biprod.inr_snd, comp_zero, zero_comp, add_zero, zero_add, Category.comp_id, ← hy1]
    rw [add_comm (π2 ≫ π1 ≫ _), ← add_assoc, c2, zero_add]

lemma con_XIso (X : CochainComplex C ℤ) {n m : ℤ} (h : n = m) :
    (((con α).obj X).XIsoOfEq h).hom =
      biprod.map (F.map (X.XIsoOfEq (congrArg (· + 1) h)).hom) (G.map (X.XIsoOfEq h).hom) := by
  subst h
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

end Gen

end OMA.P_mo_230079

/-! Section G2 -/

namespace OMA.P_mo_230079

section Gen2
variable {C : Type u} [Category.{v} C] [Abelian C]
  [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
variable {F G : C ⥤ C} [F.Additive] [G.Additive] (α : F ⟶ G)

open Limits

lemma XIso_id (X : CochainComplex C ℤ) {n : ℤ} (h : n = n) : (X.XIsoOfEq h).hom = 𝟙 _ := rfl

lemma c2pow (a : ℤ) {U V : C} (g : U ⟶ V) : a.negOnePow • g = g := by
  rcases Int.units_eq_one_or a.negOnePow with h | h <;> rw [h]
  · simp
  · rw [Units.neg_smul, one_smul, c2neg]

lemma shiftD (X : CochainComplex C ℤ) (a i j : ℤ) :
    (X⟦a⟧).d i j = (X.d (i + a) (j + a) : X.X (i + a) ⟶ X.X (j + a)) := c2pow a _

lemma conD_shift (X : CochainComplex C ℤ) (a n : ℤ) :
    conD α (X⟦a⟧) n (n + 1) = (biprod.fst ≫ F.map (X.d (n + 1 + a) (n + 1 + 1 + a)) ≫ biprod.inl
        + biprod.fst ≫ α.app (X.X (n + 1 + a)) ≫ biprod.inr
        + biprod.snd ≫ G.map (X.d (n + a) (n + 1 + a)) ≫ biprod.inr :
        (F.obj (X.X (n + 1 + a)) ⊞ G.obj (X.X (n + a)) : C) ⟶
          (F.obj (X.X (n + 1 + 1 + a)) ⊞ G.obj (X.X (n + 1 + a)) : C)) := by
  rw [conD_succ, shiftD, shiftD]
  rfl

lemma conD_eq (X : CochainComplex C ℤ) (n m : ℤ) (h : n + 1 = m) :
    conD α X n m = biprod.fst ≫ F.map (X.d (n + 1) (m + 1)) ≫ biprod.inl
      + biprod.fst ≫ α.app _ ≫ G.map (X.XIsoOfEq h).hom ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n m) ≫ biprod.inr := dif_pos h

noncomputable def conShiftIsoX (a : ℤ) (X : CochainComplex C ℤ) (n : ℤ) :
    ((con α).obj (X⟦a⟧)).X n ≅ (((con α).obj X)⟦a⟧).X n where
  hom := (biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).hom) (𝟙 _) :
    (F.obj (X.X (n + 1 + a)) ⊞ G.obj (X.X (n + a)) : C) ⟶ (F.obj (X.X (n + a + 1)) ⊞ G.obj (X.X (n + a)) : C))
  inv := (biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).inv) (𝟙 _) :
    (F.obj (X.X (n + a + 1)) ⊞ G.obj (X.X (n + a)) : C) ⟶ (F.obj (X.X (n + 1 + a)) ⊞ G.obj (X.X (n + a)) : C))
  hom_inv_id := by
    change (biprod.map _ _ ≫ biprod.map _ _ : (F.obj (X.X (n + 1 + a)) ⊞ G.obj (X.X (n + a)) : C) ⟶ _) = 𝟙 (F.obj (X.X (n + 1 + a)) ⊞ G.obj (X.X (n + a)) : C)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp_assoc]
  inv_hom_id := by
    change (biprod.map _ _ ≫ biprod.map _ _ : (F.obj (X.X (n + a + 1)) ⊞ G.obj (X.X (n + a)) : C) ⟶ _) = 𝟙 (F.obj (X.X (n + a + 1)) ⊞ G.obj (X.X (n + a)) : C)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp_assoc]

lemma conShift_comm (a : ℤ) (X : CochainComplex C ℤ) (n : ℤ) :
    biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).hom) (𝟙 (G.obj (X.X (n + a)))) ≫
      conD α X (n + a) (n + 1 + a) =
    (biprod.fst ≫ F.map (X.d (n + 1 + a) (n + 1 + 1 + a)) ≫ biprod.inl
        + biprod.fst ≫ α.app (X.X (n + 1 + a)) ≫ biprod.inr
        + biprod.snd ≫ G.map (X.d (n + a) (n + 1 + a)) ≫ biprod.inr) ≫
      biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + 1 + a = n + 1 + a + 1)).hom)
        (𝟙 (G.obj (X.X (n + 1 + a)))) := by
  rw [conD_eq _ _ _ _ (by lia : n + a + 1 = n + 1 + a)]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, biprod.map_fst_assoc,
    biprod.map_snd_assoc, biprod.inl_map, biprod.inr_map, Category.id_comp, Category.comp_id,
    ← F.map_comp_assoc, HomologicalComplex.XIsoOfEq_hom_comp_d,
    HomologicalComplex.d_comp_XIsoOfEq_hom]
  congr 2
  rw [NatTrans.naturality_assoc, ← G.map_comp_assoc,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom, XIso_id, G.map_id, Category.id_comp]

noncomputable def conShiftIsoObj (a : ℤ) (X : CochainComplex C ℤ) :
    (con α).obj (X⟦a⟧) ≅ ((con α).obj X)⟦a⟧ :=
  HomologicalComplex.Hom.isoOfComponents (conShiftIsoX α a X)
    (by
      rintro n _ rfl
      rw [shiftD]
      refine (conShift_comm α a X n).trans ?_
      rw [← conD_shift]
      rfl)

noncomputable def conShiftIso (a : ℤ) :
    shiftFunctor (CochainComplex C ℤ) a ⋙ con α ≅ con α ⋙ shiftFunctor (CochainComplex C ℤ) a :=
  NatIso.ofComponents (fun X => conShiftIsoObj α a X)
    (fun {X Y} f => by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      change biprod.map (F.map (f.f (n + 1 + a))) (G.map (f.f (n + a))) ≫
          biprod.map (F.map (Y.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).hom) (𝟙 _) =
        biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).hom) (𝟙 _) ≫
          biprod.map (F.map (f.f (n + a + 1))) (G.map (f.f (n + a)))
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp only [Category.assoc, biprod.inl_map, biprod.inr_map, biprod.inl_map_assoc,
          biprod.inr_map_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          comp_zero, Category.id_comp, Category.comp_id, ← F.map_comp,
          HomologicalComplex.XIsoOfEq_hom_naturality])

lemma conShiftIso_hom_f (a : ℤ) (X : CochainComplex C ℤ) (n : ℤ) :
    ((conShiftIso α a).hom.app X).f n =
      biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + a = n + a + 1)).hom) (𝟙 (G.obj (X.X (n + a)))) := rfl

noncomputable instance conCommShift : (con α).CommShift ℤ where
  commShiftIso := conShiftIso α
  commShiftIso_zero := by
    ext X n
    rw [Functor.CommShift.isoZero_hom_app, HomologicalComplex.comp_f, conShiftIso_hom_f]
    rw [CochainComplex.shiftFunctorZero_inv_app_f, con_XIso, con_map_f,
      CochainComplex.shiftFunctorZero_hom_app_f, CochainComplex.shiftFunctorZero_hom_app_f]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp, ← G.map_comp]
  commShiftIso_add a b := by
    ext X n
    rw [Functor.CommShift.isoAdd_hom_app, conShiftIso_hom_f]
    simp only [HomologicalComplex.comp_f]
    rw [CochainComplex.shiftFunctorAdd_inv_app_f, con_XIso]
    change biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + (a + b) = n + (a + b) + 1)).hom)
        (𝟙 (G.obj (X.X (n + (a + b))))) =
      biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + (a + b) = n + 1 + b + a)).hom)
        (G.map (X.XIsoOfEq (by lia : n + (a + b) = n + b + a)).hom) ≫
      biprod.map (F.map (X.XIsoOfEq (by lia : n + 1 + b + a = n + b + 1 + a)).hom)
        (𝟙 (G.obj (X.X (n + b + a)))) ≫
      biprod.map (F.map (X.XIsoOfEq (by lia : n + b + 1 + a = n + b + a + 1)).hom)
        (𝟙 (G.obj (X.X (n + b + a)))) ≫
      biprod.map (F.map (X.XIsoOfEq (by lia : n + b + a + 1 = n + (a + b) + 1)).hom)
        (G.map (X.XIsoOfEq (by lia : n + b + a = n + (a + b))).hom)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp, ← G.map_comp]

end Gen2
end OMA.P_mo_230079

/-! Section G3 -/

namespace OMA.P_mo_230079

section Gen3
variable {C : Type u} [Category.{v} C] [Abelian C]
  [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
variable {F G : C ⥤ C} [F.Additive] [G.Additive] (α : F ⟶ G)

open Limits CochainComplex CochainComplex.HomComplex

noncomputable def bm {X Y : CochainComplex C ℤ} {n m : ℤ} (p : X.X (n + 1) ⟶ Y.X (m + 1))
    (q : X.X n ⟶ Y.X m) : ((con α).obj X).X n ⟶ ((con α).obj Y).X m :=
  biprod.map (F.map p) (G.map q)

lemma bm_comp {X Y Z : CochainComplex C ℤ} {n m l : ℤ} (p : X.X (n + 1) ⟶ Y.X (m + 1))
    (q : X.X n ⟶ Y.X m) (p' : Y.X (m + 1) ⟶ Z.X (l + 1)) (q' : Y.X m ⟶ Z.X l) :
    bm α p q ≫ bm α p' q' = bm α (p ≫ p') (q ≫ q') := by
  change biprod.map (F.map p) (G.map q) ≫ biprod.map (F.map p') (G.map q') =
    biprod.map (F.map (p ≫ p')) (G.map (q ≫ q'))
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma bm_comp' {X Y Z : CochainComplex C ℤ} {n m l : ℤ} (p : X.X (n + 1) ⟶ Y.X (m + 1))
    (q : X.X n ⟶ Y.X m) (p' : Y.X (m + 1) ⟶ Z.X (l + 1)) (q' : Y.X m ⟶ Z.X l) :
    bm α p q ≫ bm α p' q' = bm α (p ≫ p') (q ≫ q') := bm_comp α p q p' q'

lemma bm_comp'_assoc {X Y Z : CochainComplex C ℤ} {n m l : ℤ} (p : X.X (n + 1) ⟶ Y.X (m + 1))
    (q : X.X n ⟶ Y.X m) (p' : Y.X (m + 1) ⟶ Z.X (l + 1)) (q' : Y.X m ⟶ Z.X l) {W : C}
    (h : (F.obj (Z.X (l + 1)) ⊞ G.obj (Z.X l) : C) ⟶ W) :
    bm α p q ≫ bm α p' q' ≫ h = bm α (p ≫ p') (q ≫ q') ≫ h := by
  rw [← Category.assoc, bm_comp']

lemma bm_add {X Y : CochainComplex C ℤ} {n m : ℤ} (p p' : X.X (n + 1) ⟶ Y.X (m + 1))
    (q q' : X.X n ⟶ Y.X m) : bm α p q + bm α p' q' = bm α (p + p') (q + q') := by
  change biprod.map (F.map p) (G.map q) + biprod.map (F.map p') (G.map q') =
    biprod.map (F.map (p + p')) (G.map (q + q'))
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

omit hc in
lemma bmap_id (A B : C) : biprod.map (𝟙 A) (𝟙 B) = 𝟙 (A ⊞ B) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma bm_id (X : CochainComplex C ℤ) (n : ℤ) :
    bm α (𝟙 (X.X (n + 1))) (𝟙 (X.X n)) = 𝟙 (((con α).obj X).X n) := by
  change biprod.map (F.map (𝟙 (X.X (n + 1)))) (G.map (𝟙 (X.X n))) =
      𝟙 (F.obj (X.X (n + 1)) ⊞ G.obj (X.X n))
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma bm_zero {X Y : CochainComplex C ℤ} {n m : ℤ} :
    bm α (0 : X.X (n + 1) ⟶ Y.X (m + 1)) (0 : X.X n ⟶ Y.X m) = 0 := by
  change biprod.map (F.map 0) (G.map 0) = 0
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

lemma d_bm {X Y : CochainComplex C ℤ} {n m : ℤ} (p : X.X (n + 1 + 1) ⟶ Y.X (m + 1))
    (q : X.X (n + 1) ⟶ Y.X m) : ((con α).obj X).d n (n + 1) ≫ bm α p q =
      biprod.fst ≫ F.map (X.d (n + 1) (n + 1 + 1) ≫ p) ≫ biprod.inl
      + biprod.fst ≫ F.map q ≫ α.app (Y.X m) ≫ biprod.inr
      + biprod.snd ≫ G.map (X.d n (n + 1) ≫ q) ≫ biprod.inr := by
  rw [con_obj_d]
  change (_ : (F.obj (X.X (n + 1)) ⊞ G.obj (X.X n) : C) ⟶ _) ≫ biprod.map (F.map p) (G.map q) = _
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    biprod.inl_map, biprod.inr_map, F.map_comp, G.map_comp, NatTrans.naturality_assoc]

lemma bm_d {X Y : CochainComplex C ℤ} {n m : ℤ} (p : X.X (n + 1) ⟶ Y.X (m + 1))
    (q : X.X n ⟶ Y.X m) : bm α p q ≫ ((con α).obj Y).d m (m + 1) =
      biprod.fst ≫ F.map (p ≫ Y.d (m + 1) (m + 1 + 1)) ≫ biprod.inl
      + biprod.fst ≫ F.map p ≫ α.app (Y.X (m + 1)) ≫ biprod.inr
      + biprod.snd ≫ G.map (q ≫ Y.d m (m + 1)) ≫ biprod.inr := by
  rw [con_obj_d]
  change biprod.map (F.map p) (G.map q) ≫ (_ : (F.obj (Y.X (m + 1)) ⊞ G.obj (Y.X m) : C) ⟶ _) = _
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    biprod.map_fst_assoc, biprod.map_snd_assoc, F.map_comp, G.map_comp]

variable {X Y : CochainComplex C ℤ} (f : X ⟶ Y)

noncomputable def conConeX (n : ℤ) :
    ((con α).obj (mappingCone f)).X n ≅ (mappingCone ((con α).map f)).X n where
  hom := bm α ((mappingCone.fst f).1.v (n + 1) (n + 1 + 1) (by lia))
      ((mappingCone.fst f).1.v n (n + 1) (by lia)) ≫
        (mappingCone.inl ((con α).map f)).v (n + 1) n (by lia) +
    bm α ((mappingCone.snd f).v (n + 1) (n + 1) (by lia)) ((mappingCone.snd f).v n n (by lia)) ≫
        (mappingCone.inr ((con α).map f)).f n
  inv := (mappingCone.fst ((con α).map f)).1.v n (n + 1) (by lia) ≫
      bm α ((mappingCone.inl f).v (n + 1 + 1) (n + 1) (by lia))
        ((mappingCone.inl f).v (n + 1) n (by lia)) +
    (mappingCone.snd ((con α).map f)).v n n (by lia) ≫
      bm α ((mappingCone.inr f).f (n + 1)) ((mappingCone.inr f).f n)
  hom_inv_id := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc, zero_comp, comp_zero, add_zero,
      mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_add, bm_comp]
    refine (bm_add α _ _ _ _).trans ?_
    rw [mappingCone.id_X, mappingCone.id_X]
    exact bm_id α _ n
  inv_hom_id := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, bm_comp'_assoc,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, mappingCone.inl_v_snd_v,
      mappingCone.inr_f_snd_v, bm_id, bm_zero, zero_comp, comp_zero, add_zero, zero_add,
      Category.id_comp, mappingCone.id_X]

noncomputable def conConeIso :
    (con α).obj (mappingCone f) ≅ mappingCone ((con α).map f) :=
  HomologicalComplex.Hom.isoOfComponents (conConeX α f) (by
    rintro n _ rfl
    rw [mappingCone.ext_to_iff _ _ (n + 1 + 1) (by lia)]
    simp only [conConeX, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      mappingCone.d_fst_v _ n (n + 1) (n + 1 + 1) (by lia) (by lia),
      mappingCone.d_snd_v _ n (n + 1) (by lia),
      mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc, zero_comp, comp_zero, add_zero,
      mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_add,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, mappingCone.inl_v_snd_v,
      mappingCone.inr_f_snd_v, Category.comp_id, c2neg]
    constructor
    · rw [d_bm, bm_d, mappingCone.d_fst_v _ (n + 1) (n + 1 + 1) (n + 1 + 1 + 1) (by lia) (by lia),
        mappingCone.d_fst_v _ n (n + 1) (n + 1 + 1) (by lia) (by lia), c2neg, c2neg]
    · rw [d_bm, bm_d]
      change bm α _ _ ≫ bm α (f.f (n + 1 + 1)) (f.f (n + 1)) + _ = _
      rw [bm_comp, mappingCone.d_snd_v _ (n + 1) (n + 1 + 1) (by lia),
        mappingCone.d_snd_v _ n (n + 1) (by lia)]
      change biprod.map (F.map _) (G.map _) + _ = _
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)

omit hc in
lemma fst_v_neg [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)] (n : ℤ) :
    (mappingCone.triangle f).mor₃.f n = (mappingCone.fst f).1.v n (n + 1) (by lia) := by
  apply mappingCone.ext_from _ (n + 1) n (by lia)
  · exact (mappingCone.inl_v_triangle_mor₃_f f (n + 1) n (by lia)).trans
      ((c2neg _).trans (mappingCone.inl_v_fst_v f (n + 1) n (by lia)).symm)
  · exact (mappingCone.inr_f_triangle_mor₃_f f n).trans
      (mappingCone.inr_f_fst_v f n (n + 1) (by lia)).symm

lemma conConeX_fst (n : ℤ) : (conConeX α f n).hom ≫
    (mappingCone.fst ((con α).map f)).1.v n (n + 1) (by lia) =
      bm α ((mappingCone.fst f).1.v (n + 1) (n + 1 + 1) (by lia))
        ((mappingCone.fst f).1.v n (n + 1) (by lia)) := by
  have h1 := mappingCone.inl_v_fst_v ((con α).map f) (n + 1) n (by lia)
  have h2 := mappingCone.inr_f_fst_v ((con α).map f) n (n + 1) (by lia)
  refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
  rw [Category.assoc, Category.assoc, h1, h2, comp_zero, add_zero]
  exact Category.comp_id _

noncomputable def conTriIso :
    (con α).mapTriangle.obj (mappingCone.triangle f) ≅ mappingCone.triangle ((con α).map f) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (conConeIso α f)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      change bm α ((mappingCone.inr f).f (n + 1)) ((mappingCone.inr f).f n) ≫ (conConeX α f n).hom =
        𝟙 _ ≫ (mappingCone.inr ((con α).map f)).f n
      simp only [conConeX, Preadditive.comp_add, bm_comp'_assoc, mappingCone.inr_f_fst_v,
        mappingCone.inr_f_snd_v, bm_id, bm_zero, zero_comp, zero_add])
    (by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      change (bm α ((mappingCone.triangle f).mor₃.f (n + 1)) ((mappingCone.triangle f).mor₃.f n) ≫
        ((conShiftIso α 1).hom.app X).f n) ≫ 𝟙 _ =
          (conConeX α f n).hom ≫ (mappingCone.triangle ((con α).map f)).mor₃.f n
      refine Eq.trans ?_ ((congrArg (fun k => (conConeX α f n).hom ≫ k)
        (fst_v_neg ((con α).map f) n)).trans (conConeX_fst α f n)).symm
      rw [fst_v_neg f (n + 1), fst_v_neg f n, conShiftIso_hom_f]
      change (biprod.map (F.map _) (G.map _) ≫ biprod.map (F.map (𝟙 _)) (𝟙 _)) ≫ 𝟙 _ =
        biprod.map (F.map _) (G.map _)
      rw [Category.comp_id, F.map_id]
      refine Eq.trans (congrArg (fun k => _ ≫ k) ?_) (Category.comp_id _)
      exact bmap_id _ _)

end Gen3
end OMA.P_mo_230079

/-! Section G4 -/

namespace OMA.P_mo_230079

section Gen4
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
variable {F G : C ⥤ C} [F.Additive] [G.Additive] (α : F ⟶ G)

open Limits CochainComplex

lemma isZero_Q_iff (X : CochainComplex C ℤ) :
    IsZero (DerivedCategory.Q.obj X) ↔ X.Acyclic := by
  constructor
  · intro h n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso ((DerivedCategory.homologyFunctor C n).map_isZero h)
      ((DerivedCategory.homologyFunctorFactors C n).app X).symm
  · intro h
    have hq : QuasiIso (0 : X ⟶ X) := by
      rw [quasiIso_iff]
      intro n
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hz := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h n)
      exact ⟨0, hz.eq_of_src _ _, hz.eq_of_src _ _⟩
    have hi : IsIso (DerivedCategory.Q.map (0 : X ⟶ X)) := inferInstance
    rw [Functor.map_zero] at hi
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    rw [← IsIso.hom_inv_id (0 : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj X), zero_comp]

lemma quasiIso_iff_cone {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    QuasiIso f ↔ (mappingCone f).Acyclic := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isZero_Q_iff]
  exact ((Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (DerivedCategory.mappingCone_triangle_distinguished f)).symm)

def Pac (F : C ⥤ C) [F.Additive] : Prop :=
  ∀ X : CochainComplex C ℤ, X.Acyclic → ((F.mapHomologicalComplex (.up ℤ)).obj X).Acyclic

lemma con_quasiIso (hF : Pac F) (hG : Pac G) {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (hf : QuasiIso f) : QuasiIso ((con α).map f) := by
  rw [quasiIso_iff_cone] at hf ⊢
  rw [← isZero_Q_iff]
  exact IsZero.of_iso ((isZero_Q_iff _).mpr (con_acyclic α hF hG _ hf))
    (DerivedCategory.Q.mapIso (conConeIso α f)).symm

lemma con_inv (hF : Pac F) (hG : Pac G) :
    (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (con α ⋙ DerivedCategory.Q) := by
  intro X Y f hf
  have : QuasiIso ((con α).map f) := con_quasiIso α hF hG f hf
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((con α).map f)))

noncomputable def conDer (hF : Pac F) (hG : Pac G) : DerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift (con α ⋙ DerivedCategory.Q) (con_inv α hF hG) DerivedCategory.Q

noncomputable instance conLift (hF : Pac F) (hG : Pac G) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (con α ⋙ DerivedCategory.Q) (conDer α hF hG) :=
  Localization.liftingLift _ _ _

noncomputable instance conDerShift (hF : Pac F) (hG : Pac G) : (conDer α hF hG).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    ℤ (con α ⋙ DerivedCategory.Q) (conDer α hF hG)

noncomputable def conFac (hF : Pac F) (hG : Pac G) :
    DerivedCategory.Q ⋙ conDer α hF hG ≅ con α ⋙ DerivedCategory.Q :=
  Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (con α ⋙ DerivedCategory.Q) (conDer α hF hG)

instance (hF : Pac F) (hG : Pac G) : NatTrans.CommShift (conFac α hF hG).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ (con α ⋙ DerivedCategory.Q) (conDer α hF hG)

instance conDer_tri (hF : Pac F) (hG : Pac G) : (conDer α hF hG).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨X, Y, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp hT
    refine Pretriangulated.isomorphic_distinguished _
      (DerivedCategory.mappingCone_triangle_distinguished ((con α).map f)) _ ?_
    exact (conDer α hF hG).mapTriangle.mapIso e ≪≫
      (Functor.mapTriangleCompIso DerivedCategory.Q (conDer α hF hG)).symm.app _ ≪≫
      (Functor.mapTriangleIso (conFac α hF hG)).app _ ≪≫
      (Functor.mapTriangleCompIso (con α) DerivedCategory.Q).app _ ≪≫
      DerivedCategory.Q.mapTriangle.mapIso (conTriIso α f)

instance conDer_additive (hF : Pac F) (hG : Pac G) : (conDer α hF hG).Additive := inferInstance

end Gen4
end OMA.P_mo_230079

/-! Section G5 -/

namespace OMA.P_mo_230079

section Gen5
variable {C : Type u} [Category.{v} C] [Abelian C]
open Limits

structure TW (E : C ⥤ C) where
  dl (M : C) : M ⟶ E.obj M
  mu (M : C) : E.obj M ⟶ M
  io (M : C) : E.obj M ⟶ E.obj (E.obj M)
  pr (M : C) : E.obj (E.obj M) ⟶ E.obj M
  ndl {M N : C} (f : M ⟶ N) : f ≫ dl N = dl M ≫ E.map f
  nmu {M N : C} (f : M ⟶ N) : E.map f ≫ mu N = mu M ≫ f
  nio {M N : C} (f : M ⟶ N) : E.map f ≫ io N = io M ≫ E.map (E.map f)
  npr {M N : C} (f : M ⟶ N) : E.map (E.map f) ≫ pr N = pr M ≫ E.map f
  h1 (M : C) : io M ≫ mu (E.obj M) = 𝟙 (E.obj M)
  h1' (M : C) : io M ≫ E.map (mu M) = 𝟙 (E.obj M)
  h2 (M : C) : E.map (dl M) ≫ pr M = 𝟙 (E.obj M)
  h2' (M : C) : dl (E.obj M) ≫ pr M = 𝟙 (E.obj M)
  h3 (M : C) : io M ≫ pr M = 0
  h4 (M : C) : pr M ≫ E.map (dl M) + mu (E.obj M) ≫ io M =
    𝟙 (E.obj (E.obj M)) + pr M ≫ mu M ≫ dl M ≫ io M
  h4' (M : C) : pr M ≫ dl (E.obj M) + E.map (mu M) ≫ io M =
    𝟙 (E.obj (E.obj M)) + pr M ≫ mu M ≫ dl M ≫ io M

namespace TW
variable {E : C ⥤ C} (T : TW E)

lemma dl_nat {M N : C} (f : M ⟶ N) : f ≫ T.dl N = T.dl M ≫ E.map f := T.ndl f
lemma dl_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : E.obj N ⟶ Z) :
    f ≫ T.dl N ≫ k = T.dl M ≫ E.map f ≫ k := by
  rw [← Category.assoc, dl_nat, Category.assoc]
lemma mu_nat {M N : C} (f : M ⟶ N) : E.map f ≫ T.mu N = T.mu M ≫ f := T.nmu f
lemma mu_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : N ⟶ Z) :
    E.map f ≫ T.mu N ≫ k = T.mu M ≫ f ≫ k := by
  rw [← Category.assoc, mu_nat, Category.assoc]
lemma io_nat {M N : C} (f : M ⟶ N) : E.map f ≫ T.io N = T.io M ≫ E.map (E.map f) :=
  T.nio f
lemma io_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : E.obj (E.obj N) ⟶ Z) :
    E.map f ≫ T.io N ≫ k = T.io M ≫ E.map (E.map f) ≫ k := by
  rw [← Category.assoc, io_nat, Category.assoc]
lemma pr_nat {M N : C} (f : M ⟶ N) : E.map (E.map f) ≫ T.pr N = T.pr M ≫ E.map f :=
  T.npr f
lemma pr_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : E.obj N ⟶ Z) :
    E.map (E.map f) ≫ T.pr N ≫ k = T.pr M ≫ E.map f ≫ k := by
  rw [← Category.assoc, pr_nat, Category.assoc]
lemma Edl_nat {M N : C} (f : M ⟶ N) :
    E.map f ≫ E.map (T.dl N) = E.map (T.dl M) ≫ E.map (E.map f) := by
  rw [← E.map_comp, dl_nat, E.map_comp]
lemma Edl_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : E.obj (E.obj N) ⟶ Z) :
    E.map f ≫ E.map (T.dl N) ≫ k = E.map (T.dl M) ≫ E.map (E.map f) ≫ k := by
  rw [← Category.assoc, Edl_nat, Category.assoc]
lemma Emu_nat {M N : C} (f : M ⟶ N) :
    E.map (E.map f) ≫ E.map (T.mu N) = E.map (T.mu M) ≫ E.map f := by
  rw [← E.map_comp, mu_nat, E.map_comp]
lemma Emu_nat_assoc {M N : C} (f : M ⟶ N) {Z : C} (k : E.obj N ⟶ Z) :
    E.map (E.map f) ≫ E.map (T.mu N) ≫ k = E.map (T.mu M) ≫ E.map f ≫ k := by
  rw [← Category.assoc, Emu_nat, Category.assoc]
lemma e1 (M : C) : T.io M ≫ T.mu (E.obj M) = 𝟙 (E.obj M) := T.h1 M
lemma e1_assoc (M : C) {Z : C} (k : E.obj M ⟶ Z) :
    T.io M ≫ T.mu (E.obj M) ≫ k = k := by
  rw [← Category.assoc, e1, Category.id_comp]
lemma e1' (M : C) : T.io M ≫ E.map (T.mu M) = 𝟙 (E.obj M) := T.h1' M
lemma e1'_assoc (M : C) {Z : C} (k : E.obj M ⟶ Z) :
    T.io M ≫ E.map (T.mu M) ≫ k = k := by
  rw [← Category.assoc, e1', Category.id_comp]
lemma e2 (M : C) : E.map (T.dl M) ≫ T.pr M = 𝟙 (E.obj M) := T.h2 M
lemma e2_assoc (M : C) {Z : C} (k : E.obj M ⟶ Z) :
    E.map (T.dl M) ≫ T.pr M ≫ k = k := by
  rw [← Category.assoc, e2, Category.id_comp]
lemma e2' (M : C) : T.dl (E.obj M) ≫ T.pr M = 𝟙 (E.obj M) := T.h2' M
lemma e2'_assoc (M : C) {Z : C} (k : E.obj M ⟶ Z) :
    T.dl (E.obj M) ≫ T.pr M ≫ k = k := by
  rw [← Category.assoc, e2', Category.id_comp]
lemma e3 (M : C) : T.io M ≫ T.pr M = 0 := T.h3 M
lemma e3_assoc (M : C) {Z : C} (k : E.obj M ⟶ Z) :
    T.io M ≫ T.pr M ≫ k = 0 := by
  rw [← Category.assoc, e3, zero_comp]
lemma e4 (M : C) : T.mu (E.obj M) ≫ T.io M =
    𝟙 (E.obj (E.obj M)) + T.pr M ≫ T.mu M ≫ T.dl M ≫ T.io M - T.pr M ≫ E.map (T.dl M) :=
  eq_sub_of_add_eq ((add_comm _ _).trans (T.h4 M))
lemma e4' (M : C) : E.map (T.mu M) ≫ T.io M =
    𝟙 (E.obj (E.obj M)) + T.pr M ≫ T.mu M ≫ T.dl M ≫ T.io M - T.pr M ≫ T.dl (E.obj M) :=
  eq_sub_of_add_eq ((add_comm _ _).trans (T.h4' M))
lemma e4a {M N : C} (g : E.obj (E.obj M) ⟶ N) : T.mu (E.obj M) ≫ T.io M ≫ g =
    g + T.pr M ≫ T.mu M ≫ T.dl M ≫ T.io M ≫ g - T.pr M ≫ E.map (T.dl M) ≫ g := by
  rw [← Category.assoc, e4]; simp
lemma e4a' {M N : C} (g : E.obj (E.obj M) ⟶ N) : E.map (T.mu M) ≫ T.io M ≫ g =
    g + T.pr M ≫ T.mu M ≫ T.dl M ≫ T.io M ≫ g - T.pr M ≫ T.dl (E.obj M) ≫ g := by
  rw [← Category.assoc, e4']; simp

lemma e4b {M N : C} (g : E.obj (E.obj M) ⟶ N) : T.io (E.obj M) ≫ E.map (E.map (T.mu M)) ≫ g =
    g + T.pr M ≫ T.mu M ≫ T.dl M ≫ T.io M ≫ g - T.pr M ≫ T.dl (E.obj M) ≫ g := by
  rw [← io_nat_assoc, e4a']

variable [E.Additive] [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]

omit hc in
lemma E_ext {A B Z : C} {f g : E.obj (A ⊞ B) ⟶ Z}
    (h1 : E.map biprod.inl ≫ f = E.map biprod.inl ≫ g)
    (h2 : E.map biprod.inr ≫ f = E.map biprod.inr ≫ g) : f = g := by
  have h : E.map (biprod.fst : A ⊞ B ⟶ A) ≫ E.map biprod.inl +
      E.map (biprod.snd : A ⊞ B ⟶ B) ≫ E.map biprod.inr = 𝟙 _ := by
    rw [← E.map_comp, ← E.map_comp, ← E.map_add, biprod.total, E.map_id]
  rw [← Category.id_comp f, ← Category.id_comp g, ← h]
  simp only [Preadditive.add_comp, Category.assoc, h1, h2]

omit hc in
lemma E1 {A B : C} :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map biprod.fst = 𝟙 _ := by
  rw [← E.map_comp, biprod.inl_fst, E.map_id]
omit hc in
lemma E1_assoc {A B : C} {Z : C} (k : E.obj (A) ⟶ Z) :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map (biprod.fst : A ⊞ B ⟶ A) ≫ k = k := by
  rw [← Category.assoc, E1, Category.id_comp]
omit hc in
lemma E2 {A B : C} :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map biprod.snd = 𝟙 _ := by
  rw [← E.map_comp, biprod.inr_snd, E.map_id]
omit hc in
lemma E2_assoc {A B : C} {Z : C} (k : E.obj (B) ⟶ Z) :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map (biprod.snd : A ⊞ B ⟶ B) ≫ k = k := by
  rw [← Category.assoc, E2, Category.id_comp]
omit hc in
lemma E3 {A B : C} :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map biprod.snd = 0 := by
  rw [← E.map_comp, biprod.inl_snd, E.map_zero]
omit hc in
lemma E3_assoc {A B : C} {Z : C} (k : E.obj (B) ⟶ Z) :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map (biprod.snd : A ⊞ B ⟶ B) ≫ k = 0 := by
  rw [← Category.assoc, E3, zero_comp]
omit hc in
lemma E4 {A B : C} :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map biprod.fst = 0 := by
  rw [← E.map_comp, biprod.inr_fst, E.map_zero]
omit hc in
lemma E4_assoc {A B : C} {Z : C} (k : E.obj (A) ⟶ Z) :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map (biprod.fst : A ⊞ B ⟶ A) ≫ k = 0 := by
  rw [← Category.assoc, E4, zero_comp]

omit hc in
lemma EE1 {A B : C} :
    E.map (E.map (biprod.inl : A ⟶ A ⊞ B)) ≫ E.map (E.map biprod.fst) = 𝟙 _ := by
  rw [← E.map_comp, E1, E.map_id]
omit hc in
lemma EE1_assoc {A B : C} {Z : C} (k : E.obj (E.obj (A)) ⟶ Z) :
    E.map (E.map (biprod.inl : A ⟶ A ⊞ B)) ≫ E.map (E.map (biprod.fst : A ⊞ B ⟶ A)) ≫ k = k := by
  rw [← Category.assoc, EE1, Category.id_comp]
omit hc in
lemma EE2 {A B : C} :
    E.map (E.map (biprod.inr : B ⟶ A ⊞ B)) ≫ E.map (E.map biprod.snd) = 𝟙 _ := by
  rw [← E.map_comp, E2, E.map_id]
omit hc in
lemma EE2_assoc {A B : C} {Z : C} (k : E.obj (E.obj (B)) ⟶ Z) :
    E.map (E.map (biprod.inr : B ⟶ A ⊞ B)) ≫ E.map (E.map (biprod.snd : A ⊞ B ⟶ B)) ≫ k = k := by
  rw [← Category.assoc, EE2, Category.id_comp]
omit hc in
lemma EE3 {A B : C} :
    E.map (E.map (biprod.inl : A ⟶ A ⊞ B)) ≫ E.map (E.map biprod.snd) = 0 := by
  rw [← E.map_comp, E3, E.map_zero]
omit hc in
lemma EE3_assoc {A B : C} {Z : C} (k : E.obj (E.obj (B)) ⟶ Z) :
    E.map (E.map (biprod.inl : A ⟶ A ⊞ B)) ≫ E.map (E.map (biprod.snd : A ⊞ B ⟶ B)) ≫ k = 0 := by
  rw [← Category.assoc, EE3, zero_comp]
omit hc in
lemma EE4 {A B : C} :
    E.map (E.map (biprod.inr : B ⟶ A ⊞ B)) ≫ E.map (E.map biprod.fst) = 0 := by
  rw [← E.map_comp, E4, E.map_zero]
omit hc in
lemma EE4_assoc {A B : C} {Z : C} (k : E.obj (E.obj (A)) ⟶ Z) :
    E.map (E.map (biprod.inr : B ⟶ A ⊞ B)) ≫ E.map (E.map (biprod.fst : A ⊞ B ⟶ A)) ≫ k = 0 := by
  rw [← Category.assoc, EE4, zero_comp]

omit hc in
lemma EEE1 {A B : C} :
    E.map (E.map (E.map (biprod.inl : A ⟶ A ⊞ B))) ≫ E.map (E.map (E.map biprod.fst)) = 𝟙 _ := by
  rw [← E.map_comp, EE1, E.map_id]
omit hc in
lemma EEE1_assoc {A B : C} {Z : C} (k : E.obj (E.obj (E.obj (A))) ⟶ Z) :
    E.map (E.map (E.map (biprod.inl : A ⟶ A ⊞ B))) ≫ E.map (E.map (E.map (biprod.fst : A ⊞ B ⟶ A))) ≫ k = k := by
  rw [← Category.assoc, EEE1, Category.id_comp]
omit hc in
lemma EEE2 {A B : C} :
    E.map (E.map (E.map (biprod.inr : B ⟶ A ⊞ B))) ≫ E.map (E.map (E.map biprod.snd)) = 𝟙 _ := by
  rw [← E.map_comp, EE2, E.map_id]
omit hc in
lemma EEE2_assoc {A B : C} {Z : C} (k : E.obj (E.obj (E.obj (B))) ⟶ Z) :
    E.map (E.map (E.map (biprod.inr : B ⟶ A ⊞ B))) ≫ E.map (E.map (E.map (biprod.snd : A ⊞ B ⟶ B))) ≫ k = k := by
  rw [← Category.assoc, EEE2, Category.id_comp]
omit hc in
lemma EEE3 {A B : C} :
    E.map (E.map (E.map (biprod.inl : A ⟶ A ⊞ B))) ≫ E.map (E.map (E.map biprod.snd)) = 0 := by
  rw [← E.map_comp, EE3, E.map_zero]
omit hc in
lemma EEE3_assoc {A B : C} {Z : C} (k : E.obj (E.obj (E.obj (B))) ⟶ Z) :
    E.map (E.map (E.map (biprod.inl : A ⟶ A ⊞ B))) ≫ E.map (E.map (E.map (biprod.snd : A ⊞ B ⟶ B))) ≫ k = 0 := by
  rw [← Category.assoc, EEE3, zero_comp]
omit hc in
lemma EEE4 {A B : C} :
    E.map (E.map (E.map (biprod.inr : B ⟶ A ⊞ B))) ≫ E.map (E.map (E.map biprod.fst)) = 0 := by
  rw [← E.map_comp, EE4, E.map_zero]
omit hc in
lemma EEE4_assoc {A B : C} {Z : C} (k : E.obj (E.obj (E.obj (A))) ⟶ Z) :
    E.map (E.map (E.map (biprod.inr : B ⟶ A ⊞ B))) ≫ E.map (E.map (E.map (biprod.fst : A ⊞ B ⟶ A))) ≫ k = 0 := by
  rw [← Category.assoc, EEE4, zero_comp]

noncomputable def dPhi {X0 X1 X2 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) :
    (X1 ⊞ E.obj X0 : C) ⟶ (X2 ⊞ E.obj X1 : C) :=
  biprod.fst ≫ d1 ≫ biprod.inl + biprod.fst ≫ T.dl X1 ≫ biprod.inr +
    biprod.snd ≫ E.map d0 ≫ biprod.inr

noncomputable def dPsi {X0 X1 X2 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) :
    (E.obj X1 ⊞ X0 : C) ⟶ (E.obj X2 ⊞ X1 : C) :=
  biprod.fst ≫ E.map d1 ≫ biprod.inl + biprod.fst ≫ T.mu X1 ≫ biprod.inr +
    biprod.snd ≫ d0 ≫ biprod.inr

noncomputable def iA (X0 X1 X2 : C) :
    X1 ⟶ (E.obj (X2 ⊞ E.obj X1) ⊞ (X1 ⊞ E.obj X0) : C) :=
  T.dl X1 ≫ T.io X1 ≫ E.map biprod.inr ≫ biprod.inl + biprod.inl ≫ biprod.inr

noncomputable def pA (X0 X1 X2 : C) :
    (E.obj (X2 ⊞ E.obj X1) ⊞ (X1 ⊞ E.obj X0) : C) ⟶ X1 :=
  biprod.fst ≫ E.map biprod.snd ≫ T.pr X1 ≫ T.mu X1 + biprod.snd ≫ biprod.fst

noncomputable def sA (X0 X1 X2 X3 : C) :
    (E.obj (X3 ⊞ E.obj X2) ⊞ (X2 ⊞ E.obj X1) : C) ⟶
      (E.obj (X2 ⊞ E.obj X1) ⊞ (X1 ⊞ E.obj X0) : C) :=
  biprod.fst ≫ E.map biprod.snd ≫ T.pr X2 ≫ E.map biprod.inl ≫ biprod.inl +
    biprod.snd ≫ biprod.snd ≫ T.io X1 ≫ E.map biprod.inr ≫ biprod.inl

lemma A_i {X0 X1 X2 X3 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) :
    T.iA X0 X1 X2 ≫ T.dPsi (T.dPhi d0 d1) (T.dPhi d1 d2) = d1 ≫ T.iA X1 X2 X3 := by
  simp only [iA, dPsi, dPhi]
  apply biprod.hom_ext <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2, Edl_nat_assoc, io_nat_assoc, e1_assoc, EE1_assoc, EE2_assoc, EE3_assoc, EE4_assoc,
    EEE1_assoc, EEE2_assoc, EEE3_assoc, EEE4_assoc,
    EE1, EE2, EE3, EE4]
  all_goals try rw [← biprod.total]
  all_goals rw [← sub_eq_zero]
  all_goals simp only [sub_eq_add_neg, c2neg, neg_add]
  all_goals abel_nf
  all_goals simp [c2s, c2n]

lemma A_p {X0 X1 X2 X3 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) :
    T.dPsi (T.dPhi d0 d1) (T.dPhi d1 d2) ≫ T.pA X1 X2 X3 = T.pA X0 X1 X2 ≫ d1 := by
  simp only [pA, dPsi, dPhi]
  refine biprod.hom_ext' _ _ (E_ext ?_ ?_) ?_ <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2]

lemma A_ip (X0 X1 X2 : C) : T.iA X0 X1 X2 ≫ T.pA X0 X1 X2 = 𝟙 X1 := by
  simp [iA, pA, E2_assoc, e3_assoc]

lemma A_h {X0 X1 X2 X3 X4 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) (d3 : X3 ⟶ X4) :
    T.pA X1 X2 X3 ≫ T.iA X1 X2 X3 =
      T.dPsi (T.dPhi d1 d2) (T.dPhi d2 d3) ≫ T.sA X1 X2 X3 X4 +
        T.sA X0 X1 X2 X3 ≫ T.dPsi (T.dPhi d0 d1) (T.dPhi d1 d2) + 𝟙 _ := by
  simp only [pA, dPsi, dPhi, sA, iA]
  refine biprod.hom_ext' _ _ (E_ext ?_ ?_) ?_ <;>
  apply biprod.hom_ext <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2, Edl_nat_assoc, io_nat_assoc, e1_assoc, e4a, EE1_assoc, EE2_assoc, EE3_assoc,
    EE4_assoc, EEE1_assoc, EEE2_assoc, EEE3_assoc, EEE4_assoc,
    EE1, EE2, EE3, EE4]
  all_goals try rw [← biprod.total]
  all_goals rw [← sub_eq_zero]
  all_goals simp only [sub_eq_add_neg, c2neg, neg_add]
  all_goals abel_nf
  all_goals simp [c2s, c2n]

noncomputable def iB (X0 X1 X2 : C) :
    X1 ⟶ ((E.obj X2 ⊞ X1) ⊞ E.obj (E.obj X1 ⊞ X0) : C) :=
  biprod.inr ≫ biprod.inl + T.dl X1 ≫ T.io X1 ≫ E.map biprod.inl ≫ biprod.inr

noncomputable def pB (X0 X1 X2 : C) :
    ((E.obj X2 ⊞ X1) ⊞ E.obj (E.obj X1 ⊞ X0) : C) ⟶ X1 :=
  biprod.fst ≫ biprod.snd + biprod.snd ≫ E.map biprod.fst ≫ T.pr X1 ≫ T.mu X1

noncomputable def sB (X0 X1 X2 X3 : C) :
    ((E.obj X3 ⊞ X2) ⊞ E.obj (E.obj X2 ⊞ X1) : C) ⟶
      ((E.obj X2 ⊞ X1) ⊞ E.obj (E.obj X1 ⊞ X0) : C) :=
  biprod.snd ≫ E.map biprod.fst ≫ T.pr X2 ≫ biprod.inl ≫ biprod.inl +
    biprod.snd ≫ E.map biprod.snd ≫ T.io X1 ≫ E.map biprod.inl ≫ biprod.inr

lemma B_i {X0 X1 X2 X3 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) :
    T.iB X0 X1 X2 ≫ T.dPhi (T.dPsi d0 d1) (T.dPsi d1 d2) = d1 ≫ T.iB X1 X2 X3 := by
  simp only [iB, dPsi, dPhi]
  apply biprod.hom_ext <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2'_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2, Edl_nat_assoc, io_nat_assoc, e1'_assoc, e4b, EE1_assoc, EE2_assoc, EE3_assoc,
    EE4_assoc, Emu_nat_assoc, EEE1_assoc, EEE2_assoc, EEE3_assoc, EEE4_assoc,
    EE1, EE2, EE3, EE4]
  all_goals rw [← sub_eq_zero]
  all_goals simp only [sub_eq_add_neg, c2neg, neg_add]
  all_goals abel_nf
  all_goals simp [c2s, c2n]

lemma B_p {X0 X1 X2 X3 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) :
    T.dPhi (T.dPsi d0 d1) (T.dPsi d1 d2) ≫ T.pB X1 X2 X3 = T.pB X0 X1 X2 ≫ d1 := by
  simp only [pB, dPsi, dPhi]
  refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) (E_ext ?_ ?_) <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2'_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2, Edl_nat_assoc, io_nat_assoc, e1'_assoc, e4b, EE1_assoc, EE2_assoc, EE3_assoc,
    EE4_assoc, Emu_nat_assoc, EEE1_assoc, EEE2_assoc, EEE3_assoc, EEE4_assoc,
    EE1, EE2, EE3, EE4]

lemma B_ip (X0 X1 X2 : C) : T.iB X0 X1 X2 ≫ T.pB X0 X1 X2 = 𝟙 X1 := by
  simp [iB, pB, E1_assoc, e3_assoc]

lemma B_h {X0 X1 X2 X3 X4 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) (d3 : X3 ⟶ X4) :
    T.pB X1 X2 X3 ≫ T.iB X1 X2 X3 =
      T.dPhi (T.dPsi d1 d2) (T.dPsi d2 d3) ≫ T.sB X1 X2 X3 X4 +
        T.sB X0 X1 X2 X3 ≫ T.dPhi (T.dPsi d0 d1) (T.dPsi d1 d2) + 𝟙 _ := by
  simp only [pB, dPsi, dPhi, sB, iB]
  refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) (E_ext ?_ ?_) <;>
  apply biprod.hom_ext <;>
  simp [mu_nat, mu_nat_assoc, dl_nat_assoc, pr_nat_assoc, e2'_assoc, E1_assoc, E2_assoc, E3_assoc,
    E4_assoc, c2, Edl_nat_assoc, io_nat_assoc, e1'_assoc, EE1_assoc, EE2_assoc, EE3_assoc,
    EE4_assoc, Emu_nat_assoc, EEE1_assoc, EEE2_assoc, EEE3_assoc, EEE4_assoc,
    EE1, EE2, EE3, EE4]
  · rw [← add_assoc, c2, zero_add]
  · rw [e4b]
    simp only [dl_nat_assoc, io_nat_assoc]
    rw [sub_add_cancel, add_comm (E.map biprod.inl), add_assoc, c2, add_zero]
  · rw [← add_assoc, c2, zero_add, c2]

omit hc in
lemma Em1 {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map (biprod.map f g) = E.map f ≫ E.map biprod.inl := by
  rw [← E.map_comp, biprod.inl_map, E.map_comp]
omit hc in
lemma Em1_assoc {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') {Z : C} (k : E.obj (A' ⊞ B') ⟶ Z) :
    E.map (biprod.inl : A ⟶ A ⊞ B) ≫ E.map (biprod.map f g) ≫ k = E.map f ≫ E.map (biprod.inl : A' ⟶ A' ⊞ B') ≫ k := by
  rw [← Category.assoc, Em1, Category.assoc]
omit hc in
lemma Em2 {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map (biprod.map f g) = E.map g ≫ E.map biprod.inr := by
  rw [← E.map_comp, biprod.inr_map, E.map_comp]
omit hc in
lemma Em2_assoc {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') {Z : C} (k : E.obj (A' ⊞ B') ⟶ Z) :
    E.map (biprod.inr : B ⟶ A ⊞ B) ≫ E.map (biprod.map f g) ≫ k = E.map g ≫ E.map (biprod.inr : B' ⟶ A' ⊞ B') ≫ k := by
  rw [← Category.assoc, Em2, Category.assoc]

omit hc in
lemma A_nat {X0 X1 X2 Y0 Y1 Y2 : C} (f0 : X0 ⟶ Y0) (f1 : X1 ⟶ Y1) (f2 : X2 ⟶ Y2) :
    f1 ≫ T.iA Y0 Y1 Y2 = T.iA X0 X1 X2 ≫
      biprod.map (E.map (biprod.map f2 (E.map f1))) (biprod.map f1 (E.map f0)) := by
  simp only [iA]
  apply biprod.hom_ext
  · simp [dl_nat_assoc, io_nat_assoc, Em1, Em2]
  · simp

omit hc in
lemma B_nat {X0 X1 X2 Y0 Y1 Y2 : C} (f0 : X0 ⟶ Y0) (f1 : X1 ⟶ Y1) (f2 : X2 ⟶ Y2) :
    f1 ≫ T.iB Y0 Y1 Y2 = T.iB X0 X1 X2 ≫
      biprod.map (biprod.map (E.map f2) f1) (E.map (biprod.map (E.map f1) f0)) := by
  simp only [iB]
  apply biprod.hom_ext
  · simp
  · simp [dl_nat_assoc, io_nat_assoc, Em1, Em2]

noncomputable def sL (X0 X1 X2 : C) : (X2 ⊞ E.obj X1 : C) ⟶ (X1 ⊞ E.obj X0 : C) :=
  biprod.snd ≫ T.mu X1 ≫ biprod.inl

lemma L_h (c c' : ∀ M : C, M ⟶ M) (hc' : ∀ {M N : C} (f : M ⟶ N), f ≫ c' N = c' M ≫ f)
    (h1 : ∀ M, T.dl M ≫ T.mu M = c M + c' M)
    (h2 : ∀ M, T.mu M ≫ T.dl M = E.map (c M) + c' (E.obj M))
    {X0 X1 X2 X3 : C} (d0 : X0 ⟶ X1) (d1 : X1 ⟶ X2) (d2 : X2 ⟶ X3) :
    biprod.map (c X2) (E.map (c X1)) = T.dPhi d1 d2 ≫ T.sL X1 X2 X3 +
      T.sL X0 X1 X2 ≫ T.dPhi d0 d1 + c' (X2 ⊞ E.obj X1) := by
  have k1 : biprod.inl ≫ c' (X2 ⊞ E.obj X1) = c' X2 ≫ biprod.inl := hc' _
  have k2 : biprod.inr ≫ c' (X2 ⊞ E.obj X1) = c' (E.obj X1) ≫ biprod.inr := hc' _
  have h1' : ∀ M {Z : C} (g : M ⟶ Z), T.dl M ≫ T.mu M ≫ g = c M ≫ g + c' M ≫ g := fun M Z g => by
    rw [← Category.assoc, h1, Preadditive.add_comp]
  have h2' : ∀ M {Z : C} (g : E.obj M ⟶ Z), T.mu M ≫ T.dl M ≫ g =
      E.map (c M) ≫ g + c' (E.obj M) ≫ g := fun M Z g => by
    rw [← Category.assoc, h2, Preadditive.add_comp]
  simp only [dPhi, sL, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  apply biprod.hom_ext'
  · simp [k1, h1', add_assoc, c2]
  · simp only [k2, biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_snd_assoc,
      biprod.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add, Preadditive.comp_add,
      biprod.inr_map, mu_nat_assoc, h2']
    rw [← add_assoc, c2, zero_add, add_assoc, c2, add_zero]

end TW
end Gen5
end OMA.P_mo_230079

/-! Section G6 -/

namespace OMA.P_mo_230079

section Gen6
variable {C : Type u} [Category.{v} C] [Abelian C]
  [hc : Fact (∀ (X Y : C) (f : X ⟶ Y), f + f = 0)]
open Limits CochainComplex

omit hc in
lemma mkHtpy {X Y : CochainComplex C ℤ} (f g : X ⟶ Y) (s : ∀ n, X.X (n + 1) ⟶ Y.X n)
    (hs : ∀ n, f.f (n + 1) = X.d (n + 1) (n + 1 + 1) ≫ s (n + 1) + s n ≫ Y.d n (n + 1) + g.f (n + 1)) :
    Nonempty (Homotopy f g) := by
  let h : ∀ i j, (ComplexShape.up ℤ).Rel j i → (X.X i ⟶ Y.X j) := fun i j hij =>
    (X.XIsoOfEq (show i = j + 1 from hij.symm)).hom ≫ s j
  have e : f = Homotopy.nullHomotopicMap' h + g := by
    refine HomologicalComplex.Hom.ext (funext fun m => ?_)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    rw [HomologicalComplex.add_f_apply,
      Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)
        (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl), hs]
    simp [h]
  rw [e]
  exact ⟨((Homotopy.nullHomotopy' h).add (Homotopy.refl g)).trans (Homotopy.ofEq (zero_add g))⟩

variable {E : C ⥤ C} [E.Additive] (T : TW E)

def TW.δ : 𝟭 C ⟶ E := { app := T.dl, naturality := fun _ _ f => T.ndl f }
def TW.μ : E ⟶ 𝟭 C := { app := T.mu, naturality := fun _ _ f => T.nmu f }

lemma Phi_d (X : CochainComplex C ℤ) (n : ℤ) :
    ((con T.δ).obj X).d n (n + 1) = T.dPhi (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) :=
  conD_succ T.δ X n
lemma Psi_d (X : CochainComplex C ℤ) (n : ℤ) :
    ((con T.μ).obj X).d n (n + 1) = T.dPsi (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) :=
  conD_succ T.μ X n

lemma PsiPhi_d (X : CochainComplex C ℤ) (n : ℤ) :
    ((con T.μ).obj ((con T.δ).obj X)).d n (n + 1) =
      T.dPsi (T.dPhi (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)))
        (T.dPhi (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))) :=
  (Psi_d T _ n).trans (congrArg₂ (fun a b => T.dPsi a b) (Phi_d T X n) (Phi_d T X (n + 1)))
lemma PhiPsi_d (X : CochainComplex C ℤ) (n : ℤ) :
    ((con T.δ).obj ((con T.μ).obj X)).d n (n + 1) =
      T.dPhi (T.dPsi (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)))
        (T.dPsi (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))) :=
  (Phi_d T _ n).trans (congrArg₂ (fun a b => T.dPhi a b) (Psi_d T X n) (Psi_d T X (n + 1)))

noncomputable def iAc (X : CochainComplex C ℤ) :
    X⟦(1 : ℤ)⟧ ⟶ (con T.μ).obj ((con T.δ).obj X) where
  f n := T.iA (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1))
  comm' n m hnm := by
    subst hnm
    rw [PsiPhi_d, shiftD]
    exact T.A_i (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))

noncomputable def pAc (X : CochainComplex C ℤ) :
    (con T.μ).obj ((con T.δ).obj X) ⟶ X⟦(1 : ℤ)⟧ where
  f n := T.pA (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1))
  comm' n m hnm := by
    subst hnm
    rw [PsiPhi_d, shiftD]
    exact (T.A_p (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))).symm

lemma iAc_pAc (X : CochainComplex C ℤ) : iAc T X ≫ pAc T X = 𝟙 _ :=
  HomologicalComplex.Hom.ext (funext fun n => T.A_ip _ _ _)

lemma pAc_iAc (X : CochainComplex C ℤ) : Nonempty (Homotopy (pAc T X ≫ iAc T X) (𝟙 _)) := by
  refine mkHtpy _ _ (fun n => T.sA (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1)) (X.X (n + 1 + 1 + 1)))
    (fun n => ?_)
  rw [PsiPhi_d, PsiPhi_d]
  exact T.A_h (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))
    (X.d (n + 1 + 1 + 1) (n + 1 + 1 + 1 + 1))

lemma iAc_nat {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    f⟦(1 : ℤ)⟧' ≫ iAc T Y = iAc T X ≫ (con T.μ).map ((con T.δ).map f) :=
  HomologicalComplex.Hom.ext (funext fun n => T.A_nat (f.f n) (f.f (n + 1)) (f.f (n + 1 + 1)))

noncomputable def iBc (X : CochainComplex C ℤ) :
    X⟦(1 : ℤ)⟧ ⟶ (con T.δ).obj ((con T.μ).obj X) where
  f n := T.iB (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1))
  comm' n m hnm := by
    subst hnm
    rw [PhiPsi_d, shiftD]
    exact T.B_i (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))

noncomputable def pBc (X : CochainComplex C ℤ) :
    (con T.δ).obj ((con T.μ).obj X) ⟶ X⟦(1 : ℤ)⟧ where
  f n := T.pB (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1))
  comm' n m hnm := by
    subst hnm
    rw [PhiPsi_d, shiftD]
    exact (T.B_p (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))).symm

lemma iBc_pBc (X : CochainComplex C ℤ) : iBc T X ≫ pBc T X = 𝟙 _ :=
  HomologicalComplex.Hom.ext (funext fun n => T.B_ip _ _ _)

lemma pBc_iBc (X : CochainComplex C ℤ) : Nonempty (Homotopy (pBc T X ≫ iBc T X) (𝟙 _)) := by
  refine mkHtpy _ _ (fun n => T.sB (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1)) (X.X (n + 1 + 1 + 1)))
    (fun n => ?_)
  rw [PhiPsi_d, PhiPsi_d]
  exact T.B_h (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1)) (X.d (n + 1 + 1) (n + 1 + 1 + 1))
    (X.d (n + 1 + 1 + 1) (n + 1 + 1 + 1 + 1))

lemma iBc_nat {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    f⟦(1 : ℤ)⟧' ≫ iBc T Y = iBc T X ≫ (con T.δ).map ((con T.μ).map f) :=
  HomologicalComplex.Hom.ext (funext fun n => T.B_nat (f.f n) (f.f (n + 1)) (f.f (n + 1 + 1)))

variable [HasDerivedCategory.{w} C]

noncomputable def isoA : CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q ≅
    (con T.δ ⋙ con T.μ) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun X =>
    { hom := DerivedCategory.Q.map (iAc T X)
      inv := DerivedCategory.Q.map (pAc T X)
      hom_inv_id := by
        rw [← Functor.map_comp, iAc_pAc, CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        rw [← Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ (pAc_iAc T X).some,
          CategoryTheory.Functor.map_id]; rfl })
    (fun f => by
      change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
        DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
      rw [← Functor.map_comp, ← Functor.map_comp, iAc_nat]; rfl)

noncomputable def isoB : CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q ≅
    (con T.μ ⋙ con T.δ) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun X =>
    { hom := DerivedCategory.Q.map (iBc T X)
      inv := DerivedCategory.Q.map (pBc T X)
      hom_inv_id := by
        rw [← Functor.map_comp, iBc_pBc, CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        rw [← Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ (pBc_iBc T X).some,
          CategoryTheory.Functor.map_id]; rfl })
    (fun f => by
      change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
        DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
      rw [← Functor.map_comp, ← Functor.map_comp, iBc_nat]; rfl)

lemma pac_id : Pac (𝟭 C) := fun X hX => by
  have e : ((𝟭 C).mapHomologicalComplex (.up ℤ)).obj X ≅ X :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j _
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  exact fun n => (hX n).of_iso e.symm

variable (hE : Pac E)

noncomputable def isoDA : CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ) ≅
    conDer T.δ pac_id hE ⋙ conDer T.μ hE pac_id :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q)
      (CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ)) := ⟨(DerivedCategory.Q.commShiftIso (1 : ℤ)).symm⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      ((con T.δ ⋙ con T.μ) ⋙ DerivedCategory.Q)
      (conDer T.δ pac_id hE ⋙ conDer T.μ hE pac_id) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (conFac T.δ pac_id hE) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (conFac T.μ hE pac_id) ≪≫
      (Functor.associator _ _ _).symm⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _ (isoA T)

noncomputable def isoDB : CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ) ≅
    conDer T.μ hE pac_id ⋙ conDer T.δ pac_id hE :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q)
      (CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ)) := ⟨(DerivedCategory.Q.commShiftIso (1 : ℤ)).symm⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      ((con T.μ ⋙ con T.δ) ⋙ DerivedCategory.Q)
      (conDer T.μ hE pac_id ⋙ conDer T.δ pac_id hE) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (conFac T.μ hE pac_id) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (conFac T.δ pac_id hE) ≪≫
      (Functor.associator _ _ _).symm⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _ (isoB T)

lemma conDer_equiv : (conDer T.δ pac_id hE).IsEquivalence := by
  let P := conDer T.δ pac_id hE
  let R := conDer T.μ hE pac_id
  have a1 : (P ⋙ R).IsEquivalence := Functor.isEquivalence_of_iso (isoDA T hE)
  have a2 : (R ⋙ P).IsEquivalence := Functor.isEquivalence_of_iso (isoDB T hE)
  have f1 : P.Faithful := Functor.Faithful.of_comp P R
  have f2 : R.Faithful := Functor.Faithful.of_comp R P
  have f3 : P.Full := Functor.Full.of_comp_faithful P R
  have f4 : P.EssSurj := ⟨fun Y => ⟨R.obj ((R ⋙ P).objPreimage Y), ⟨(R ⋙ P).objObjPreimageIso Y⟩⟩⟩
  exact { }

end Gen6
end OMA.P_mo_230079

/-! Section G7 -/

namespace OMA.P_mo_230079
section Gen7
open Limits

instance fact2 : Fact (∀ (X Y : RightModA6) (f : X ⟶ Y), f + f = 0) :=
  ⟨fun X Y f => modHom_ext fun x => modA6_add_self (M := Y) (f x)⟩

lemma dh_central (b : A6) : A6.dh * b = b * A6.dh := by
  apply A6.ext <;> simp [A6.dh]

lemma hd_add_dh_central (b : A6) : (A6.hd + A6.dh) * b = b * (A6.hd + A6.dh) := by
  apply A6.ext <;> simp [A6.hd, A6.dh]

lemma opm {M : RightModA6} (a b : A6) (m : M) :
    MulOpposite.op a • MulOpposite.op b • m = MulOpposite.op (b * a) • m := by
  rw [← mul_smul, ← MulOpposite.op_mul]

lemma e2p {M : RightModA6} (x : E2Sub M) (a : A6) :
    MulOpposite.op a • x.val = MulOpposite.op (A6.e2 * a) • x.val := by
  conv_lhs => rw [← x.prop]
  rw [opm]

lemma e2h {M : RightModA6} (x : E2Sub M) : MulOpposite.op A6.h • x.val = 0 := by
  rw [e2p, A6.e2_mul_h, MulOpposite.op_zero, zero_smul]
lemma e2hd {M : RightModA6} (x : E2Sub M) : MulOpposite.op A6.hd • x.val = 0 := by
  rw [e2p, A6.e2_mul_hd, MulOpposite.op_zero, zero_smul]
lemma op0 {M : RightModA6} (m : M) : MulOpposite.op (0 : A6) • m = 0 := by
  rw [MulOpposite.op_zero, zero_smul]

lemma sub_x1 {M : RightModA6} (z : E2Sub (e2Cube.obj M)) :
    (E2CubeCarrier.x1 (M := M) z.val).val = 0 := by
  have h := congrArg (fun a : E2CubeCarrier M => a.x1.val) z.prop
  exact h.symm.trans (by
    change ((MulOpposite.op A6.e2 • (z.val : E2CubeCarrier M)).x1).val = 0
    rw [E2CubeCarrier.smul_x1]
    simp [A6.e2])

def io3 {M : RightModA6} (x : E2Sub M) : E2Sub (e2Cube.obj M) :=
  ⟨(⟨x, 0, 0⟩ : E2CubeCarrier M), by
    change (MulOpposite.op A6.e2 • (⟨x, 0, 0⟩ : E2CubeCarrier M)) = _
    apply E2CubeCarrier.ext
    · rw [E2CubeCarrier.smul_x0]; simp [A6.e2]
    · rw [E2CubeCarrier.smul_x1]; simp [A6.e2]
    · rw [E2CubeCarrier.smul_x2]; simp [A6.e2]⟩

lemma io3_add {M : RightModA6} (x y : E2Sub M) : io3 (x + y) = io3 x + io3 y := by
  apply E2Sub.ext
  apply E2CubeCarrier.ext
  · rfl
  · exact (add_zero (0 : E2Sub M)).symm
  · exact (add_zero (0 : E2Sub M)).symm

lemma io3_smul2 {M : RightModA6} (c : ZMod 2) (x : E2Sub M) :
    io3 (E2Sub.smul2 c x) = E2Sub.smul2 c (io3 x) := by
  rcases zmod2_cases c with rfl | rfl
  · simp only [E2Sub.smul2_zero]; rfl
  · simp only [E2Sub.smul2_one]

def pr3 {M : RightModA6} (z : E2Sub (e2Cube.obj M)) : E2Sub M := E2CubeCarrier.x2 (M := M) z.val

lemma pr3_add {M : RightModA6} (x y : E2Sub (e2Cube.obj M)) : pr3 (x + y) = pr3 x + pr3 y := rfl
lemma pr3_smul2 {M : RightModA6} (c : ZMod 2) (x : E2Sub (e2Cube.obj M)) :
    pr3 (E2Sub.smul2 c x) = E2Sub.smul2 c (pr3 x) := by
  rcases zmod2_cases c with rfl | rfl
  · simp only [E2Sub.smul2_zero]; rfl
  · simp only [E2Sub.smul2_one]

def ioMap (M : RightModA6) : e2Cube.obj M ⟶ e2Cube.obj (e2Cube.obj M) :=
  ModuleCat.ofHom (Y := E2CubeCarrier (e2Cube.obj M))
    { toFun := fun a : E2CubeCarrier M => ⟨io3 a.x0, io3 a.x1, io3 a.x2⟩
      map_add' := fun a b => by
        apply E2CubeCarrier.ext <;> exact io3_add _ _
      map_smul' := fun r a => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        apply E2CubeCarrier.ext <;>
          simp only [RingHom.id_apply, E2CubeCarrier.smul_x0, E2CubeCarrier.smul_x1,
            E2CubeCarrier.smul_x2, io3_add, io3_smul2] }

def prMap (M : RightModA6) : e2Cube.obj (e2Cube.obj M) ⟶ e2Cube.obj M :=
  ModuleCat.ofHom (X := E2CubeCarrier (e2Cube.obj M)) (Y := E2CubeCarrier M)
    { toFun := fun a : E2CubeCarrier (e2Cube.obj M) => ⟨pr3 a.x0, pr3 a.x1, pr3 a.x2⟩
      map_add' := fun a b => by
        apply E2CubeCarrier.ext <;> exact pr3_add _ _
      map_smul' := fun r a => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        simp only [RingHom.id_apply]
        apply E2CubeCarrier.ext
        · exact pr3_smul2 _ _
        · rw [E2CubeCarrier.smul_x1, E2CubeCarrier.smul_x1, ← pr3_smul2, ← pr3_smul2]; rfl
        · rw [E2CubeCarrier.smul_x2, E2CubeCarrier.smul_x2, ← pr3_smul2, ← pr3_smul2,
            ← pr3_smul2]; rfl }

lemma cube_ext {M : RightModA6} {a b : e2Cube.obj M}
    (h0 : (E2CubeCarrier.x0 (M := M) a).val = (E2CubeCarrier.x0 (M := M) b).val)
    (h1 : (E2CubeCarrier.x1 (M := M) a).val = (E2CubeCarrier.x1 (M := M) b).val)
    (h2 : (E2CubeCarrier.x2 (M := M) a).val = (E2CubeCarrier.x2 (M := M) b).val) : a = b :=
  E2CubeCarrier.ext (E2Sub.ext h0) (E2Sub.ext h1) (E2Sub.ext h2)

lemma act0 {M : RightModA6} (s : A6) (a : e2Cube.obj M) :
    (E2CubeCarrier.x0 (M := M) (MulOpposite.op s • a)).val = zsmul2 s.c1 (E2CubeCarrier.x0 (M := M) a).val := rfl
lemma act1 {M : RightModA6} (s : A6) (a : e2Cube.obj M) :
    (E2CubeCarrier.x1 (M := M) (MulOpposite.op s • a)).val = zsmul2 s.c0 (E2CubeCarrier.x1 (M := M) a).val +
      zsmul2 s.c2 (E2CubeCarrier.x0 (M := M) a).val := rfl
lemma act2 {M : RightModA6} (s : A6) (a : e2Cube.obj M) :
    (E2CubeCarrier.x2 (M := M) (MulOpposite.op s • a)).val = zsmul2 s.c1 (E2CubeCarrier.x2 (M := M) a).val +
      zsmul2 s.c3 (E2CubeCarrier.x1 (M := M) a).val + zsmul2 s.c5 (E2CubeCarrier.x0 (M := M) a).val := rfl

lemma tw_h1 (M : RightModA6) : ioMap M ≫ muMap (e2Cube.obj M) = 𝟙 (e2Cube.obj M) := by
  refine modHom_ext fun a => ?_
  change (io3 (E2CubeCarrier.x0 (M := M) a)).val +
    MulOpposite.op A6.d • (io3 (E2CubeCarrier.x1 (M := M) a)).val +
    MulOpposite.op A6.dh • (io3 (E2CubeCarrier.x2 (M := M) a)).val = a
  apply cube_ext <;>
    simp only [e2Cube_add_x0, e2Cube_add_x1, e2Cube_add_x2, E2Sub.add_val, act0, act1, act2] <;>
    simp [io3, A6.d, A6.dh]

lemma tw_h1' (M : RightModA6) : ioMap M ≫ e2Cube.map (muMap M) = 𝟙 (e2Cube.obj M) := by
  refine modHom_ext fun a => ?_
  have k : ∀ x : E2Sub M, muMap M (io3 x).val = x.val := fun x => by
    change x.val + MulOpposite.op A6.d • (0 : M) + MulOpposite.op A6.dh • (0 : M) = x.val
    simp
  exact cube_ext (k _) (k _) (k _)

lemma tw_h2 (M : RightModA6) : e2Cube.map (deltaMap M) ≫ prMap M = 𝟙 (e2Cube.obj M) := by
  refine modHom_ext fun a => ?_
  exact cube_ext (E2Sub.prop _) (E2Sub.prop _) (E2Sub.prop _)

lemma tw_h2' (M : RightModA6) : deltaMap (e2Cube.obj M) ≫ prMap M = 𝟙 (e2Cube.obj M) := by
  refine modHom_ext fun a => ?_
  apply cube_ext
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.dh • a)).val = (E2CubeCarrier.x0 (M := M) a).val
    rw [act2]; simp [A6.dh]
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.h • a)).val = (E2CubeCarrier.x1 (M := M) a).val
    rw [act2]; simp [A6.h]
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.e2 • a)).val = (E2CubeCarrier.x2 (M := M) a).val
    rw [act2]; simp [A6.e2]

lemma tw_h3 (M : RightModA6) : ioMap M ≫ prMap M = 0 :=
  modHom_ext fun _ => rfl

lemma muE {M : RightModA6} (z : e2Cube.obj (e2Cube.obj M)) :
    muMap (e2Cube.obj M) z = (E2CubeCarrier.x0 (M := e2Cube.obj M) z).val +
      MulOpposite.op A6.d • (E2CubeCarrier.x1 (M := e2Cube.obj M) z).val +
      MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := e2Cube.obj M) z).val := rfl

lemma mdv0 {M : RightModA6} (b0 b1 b2 : E2Sub M) :
    MulOpposite.op A6.dh • (b0.val + MulOpposite.op A6.d • b1.val + MulOpposite.op A6.dh • b2.val) =
      MulOpposite.op A6.dh • b0.val := by
  simp only [smul_add, opm, A6.d_mul_dh, A6.dh_mul_dh, op0, add_zero]
lemma mdv1 {M : RightModA6} (b0 b1 b2 : E2Sub M) :
    MulOpposite.op A6.h • (b0.val + MulOpposite.op A6.d • b1.val + MulOpposite.op A6.dh • b2.val) =
      MulOpposite.op A6.dh • b1.val := by
  simp only [smul_add, opm, A6.d_mul_h, A6.dh_mul_h, op0, add_zero, e2h, zero_add]
lemma mdv2 {M : RightModA6} (b0 b1 b2 : E2Sub M) :
    MulOpposite.op A6.e2 • (b0.val + MulOpposite.op A6.d • b1.val + MulOpposite.op A6.dh • b2.val) =
      b0.val + MulOpposite.op A6.dh • b2.val := by
  simp only [smul_add, opm, A6.d_mul_e2, A6.dh_mul_e2, op0, add_zero, b0.prop]

lemma tw_h4 (M : RightModA6) : prMap M ≫ e2Cube.map (deltaMap M) + muMap (e2Cube.obj M) ≫ ioMap M =
    𝟙 (e2Cube.obj (e2Cube.obj M)) + prMap M ≫ muMap M ≫ deltaMap M ≫ ioMap M := by
  refine modHom_ext fun z => ?_
  set z0 := E2CubeCarrier.x0 (M := e2Cube.obj M) z with hz0
  set z1 := E2CubeCarrier.x1 (M := e2Cube.obj M) z with hz1
  set z2 := E2CubeCarrier.x2 (M := e2Cube.obj M) z with hz2
  have m0 : (E2CubeCarrier.x0 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x0 (M := M) z0.val).val := by
    simp only [e2Cube_add_x0, E2Sub.add_val, act0]; simp [A6.d, A6.dh]
  have m1 : (E2CubeCarrier.x1 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x0 (M := M) z1.val).val := by
    simp only [e2Cube_add_x1, E2Sub.add_val, act1, sub_x1]; simp [A6.d, A6.dh]
    exact sub_x1 _
  have m2 : (E2CubeCarrier.x2 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x2 (M := M) z0.val).val +
        (E2CubeCarrier.x0 (M := M) z2.val).val := by
    simp only [e2Cube_add_x2, E2Sub.add_val, act2, sub_x1]; simp [A6.d, A6.dh]
  apply cube_ext <;> apply cube_ext
  · change MulOpposite.op A6.dh • (pr3 z0).val + (E2CubeCarrier.x0 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x0 (M := M) z0.val).val +
      MulOpposite.op A6.dh • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [m0, mdv0, add_comm]
  · change MulOpposite.op A6.h • (pr3 z0).val + 0 = (E2CubeCarrier.x1 (M := M) z0.val).val + 0
    rw [sub_x1, e2h]
  · change MulOpposite.op A6.e2 • (pr3 z0).val + 0 = (E2CubeCarrier.x2 (M := M) z0.val).val + 0
    rw [(pr3 z0).prop]; rfl
  · change MulOpposite.op A6.dh • (pr3 z1).val + (E2CubeCarrier.x1 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x0 (M := M) z1.val).val +
      MulOpposite.op A6.h • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [m1, mdv1, add_comm]
  · change MulOpposite.op A6.h • (pr3 z1).val + 0 = (E2CubeCarrier.x1 (M := M) z1.val).val + 0
    rw [sub_x1, e2h]
  · change MulOpposite.op A6.e2 • (pr3 z1).val + 0 = (E2CubeCarrier.x2 (M := M) z1.val).val + 0
    rw [(pr3 z1).prop]; rfl
  · change MulOpposite.op A6.dh • (pr3 z2).val + (E2CubeCarrier.x2 (M := M) (z0.val + MulOpposite.op A6.d • z1.val +
      MulOpposite.op A6.dh • z2.val)).val = (E2CubeCarrier.x0 (M := M) z2.val).val +
      MulOpposite.op A6.e2 • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [m2, mdv2]; change _ + ((pr3 z0).val + _) = _; abel
  · change MulOpposite.op A6.h • (pr3 z2).val + 0 = (E2CubeCarrier.x1 (M := M) z2.val).val + 0
    rw [sub_x1, e2h]
  · change MulOpposite.op A6.e2 • (pr3 z2).val + 0 = (E2CubeCarrier.x2 (M := M) z2.val).val + 0
    rw [(pr3 z2).prop]; rfl

lemma tw_h4' (M : RightModA6) : prMap M ≫ deltaMap (e2Cube.obj M) + e2Cube.map (muMap M) ≫ ioMap M =
    𝟙 (e2Cube.obj (e2Cube.obj M)) + prMap M ≫ muMap M ≫ deltaMap M ≫ ioMap M := by
  refine modHom_ext fun z => ?_
  set z0 := E2CubeCarrier.x0 (M := e2Cube.obj M) z with hz0
  set z1 := E2CubeCarrier.x1 (M := e2Cube.obj M) z with hz1
  set z2 := E2CubeCarrier.x2 (M := e2Cube.obj M) z with hz2
  let p : e2Cube.obj M := (⟨pr3 z0, pr3 z1, pr3 z2⟩ : E2CubeCarrier M)
  have mm : ∀ y : E2Sub (e2Cube.obj M), muMap M y.val = (E2CubeCarrier.x0 (M := M) y.val).val +
      MulOpposite.op A6.dh • (pr3 y).val := fun y => by
    change (E2CubeCarrier.x0 (M := M) y.val).val + MulOpposite.op A6.d • (E2CubeCarrier.x1 (M := M) y.val).val +
      MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := M) y.val).val = _
    rw [sub_x1, smul_zero, add_zero]; rfl
  have p0 : (E2CubeCarrier.x0 (M := M) p).val = (pr3 z0).val := rfl
  have p1 : (E2CubeCarrier.x1 (M := M) p).val = (pr3 z1).val := rfl
  have p2 : (E2CubeCarrier.x2 (M := M) p).val = (pr3 z2).val := rfl
  apply cube_ext <;> apply cube_ext
  · change (E2CubeCarrier.x0 (M := M) (MulOpposite.op A6.dh • p)).val + muMap M z0.val =
      (E2CubeCarrier.x0 (M := M) z0.val).val +
      MulOpposite.op A6.dh • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [act0, mm, mdv0]; simp [A6.dh]
  · change (E2CubeCarrier.x1 (M := M) (MulOpposite.op A6.dh • p)).val + 0 = (E2CubeCarrier.x1 (M := M) z0.val).val + 0
    rw [sub_x1, act1]; simp [A6.dh]
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.dh • p)).val + 0 = (pr3 z0).val + 0
    rw [act2, p0, p1, p2]; simp [A6.dh]
  · change (E2CubeCarrier.x0 (M := M) (MulOpposite.op A6.h • p)).val + muMap M z1.val =
      (E2CubeCarrier.x0 (M := M) z1.val).val +
      MulOpposite.op A6.h • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [act0, mm, mdv1]; simp [A6.h]
  · change (E2CubeCarrier.x1 (M := M) (MulOpposite.op A6.h • p)).val + 0 = (E2CubeCarrier.x1 (M := M) z1.val).val + 0
    rw [sub_x1, act1]; simp [A6.h]
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.h • p)).val + 0 = (pr3 z1).val + 0
    rw [act2, p0, p1, p2]; simp [A6.h]
  · change (E2CubeCarrier.x0 (M := M) (MulOpposite.op A6.e2 • p)).val + muMap M z2.val =
      (E2CubeCarrier.x0 (M := M) z2.val).val +
      MulOpposite.op A6.e2 • ((pr3 z0).val + MulOpposite.op A6.d • (pr3 z1).val + MulOpposite.op A6.dh • (pr3 z2).val)
    rw [act0, mm, mdv2, p0]; simp [A6.e2]; abel
  · change (E2CubeCarrier.x1 (M := M) (MulOpposite.op A6.e2 • p)).val + 0 = (E2CubeCarrier.x1 (M := M) z2.val).val + 0
    rw [sub_x1, act1]; simp [A6.e2]
  · change (E2CubeCarrier.x2 (M := M) (MulOpposite.op A6.e2 • p)).val + 0 = (pr3 z2).val + 0
    rw [act2, p0, p1, p2]; simp [A6.e2]

def twE : TW e2Cube where
  dl := deltaMap
  mu := muMap
  io := ioMap
  pr := prMap
  ndl f := deltaNT.naturality f
  nmu f := muNT.naturality f
  nio f := modHom_ext fun a => by
    apply cube_ext <;> apply cube_ext <;> first | rfl | exact (map_zero (ConcreteCategory.hom f)).symm
  npr f := modHom_ext fun a => rfl
  h1 := tw_h1
  h1' := tw_h1'
  h2 := tw_h2
  h2' := tw_h2'
  h3 := tw_h3
  h4 := tw_h4
  h4' := tw_h4'

lemma pacE : Pac e2Cube := fun _ h => e2Cube_acyclic h

def zact (a : A6) (ha : ∀ b, a * b = b * a) (M : RightModA6) : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun m => MulOpposite.op a • m
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r m => by
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective r
        simp only [RingHom.id_apply, ← mul_smul, ← MulOpposite.op_mul, ha b] }

lemma zact_nat (a : A6) (ha : ∀ b, a * b = b * a) {M N : RightModA6} (f : M ⟶ N) :
    f ≫ zact a ha N = zact a ha M ≫ f :=
  modHom_ext fun x => (map_smul (ConcreteCategory.hom f) (MulOpposite.op a) x).symm

def zmap (a : A6) (ha : ∀ b, a * b = b * a) (X : CochainComplex RightModA6 ℤ) : X ⟶ X where
  f n := zact a ha (X.X n)
  comm' n m _ := (zact_nat a ha (X.d n m)).symm

lemma zact_h1 (M : RightModA6) : deltaMap M ≫ muMap M =
    zact A6.dh dh_central M + zact (A6.hd + A6.dh) hd_add_dh_central M := by
  refine modHom_ext fun m => ?_
  change MulOpposite.op A6.dh • m + MulOpposite.op A6.d • MulOpposite.op A6.h • m +
    MulOpposite.op A6.dh • MulOpposite.op A6.e2 • m =
    MulOpposite.op A6.dh • m + MulOpposite.op (A6.hd + A6.dh) • m
  rw [opm, opm, A6.h_mul_d, A6.e2_mul_dh, MulOpposite.op_add, add_smul, add_assoc]

lemma zact_h2 (M : RightModA6) : muMap M ≫ deltaMap M =
    e2Cube.map (zact A6.dh dh_central M) + zact (A6.hd + A6.dh) hd_add_dh_central (e2Cube.obj M) := by
  refine modHom_ext fun a => ?_
  apply cube_ext
  · change MulOpposite.op A6.dh • ((E2CubeCarrier.x0 (M := M) a).val + MulOpposite.op A6.d • (E2CubeCarrier.x1 (M := M) a).val +
      MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := M) a).val) = MulOpposite.op A6.dh • (E2CubeCarrier.x0 (M := M) a).val +
      (E2CubeCarrier.x0 (M := M) (MulOpposite.op (A6.hd + A6.dh) • a)).val
    rw [mdv0, act0]; simp [A6.hd, A6.dh]
  · change MulOpposite.op A6.h • ((E2CubeCarrier.x0 (M := M) a).val + MulOpposite.op A6.d • (E2CubeCarrier.x1 (M := M) a).val +
      MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := M) a).val) = MulOpposite.op A6.dh • (E2CubeCarrier.x1 (M := M) a).val +
      (E2CubeCarrier.x1 (M := M) (MulOpposite.op (A6.hd + A6.dh) • a)).val
    rw [mdv1, act1]; simp [A6.hd, A6.dh]
  · change MulOpposite.op A6.e2 • ((E2CubeCarrier.x0 (M := M) a).val + MulOpposite.op A6.d • (E2CubeCarrier.x1 (M := M) a).val +
      MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := M) a).val) = MulOpposite.op A6.dh • (E2CubeCarrier.x2 (M := M) a).val +
      (E2CubeCarrier.x2 (M := M) (MulOpposite.op (A6.hd + A6.dh) • a)).val
    rw [mdv2, act2]; simp [A6.hd, A6.dh]; exact add_comm _ _

lemma con_zmap (X : CochainComplex RightModA6 ℤ) :
    Nonempty (Homotopy ((con twE.δ).map (zmap A6.dh dh_central X))
      (zmap (A6.hd + A6.dh) hd_add_dh_central ((con twE.δ).obj X))) := by
  refine mkHtpy _ _ (fun n => twE.sL (X.X n) (X.X (n + 1)) (X.X (n + 1 + 1))) (fun n => ?_)
  rw [Phi_d, Phi_d]
  exact twE.L_h (zact A6.dh dh_central) (zact (A6.hd + A6.dh) hd_add_dh_central)
    (fun f => zact_nat _ _ f) zact_h1 zact_h2 (X.d n (n + 1)) (X.d (n + 1) (n + 1 + 1))
    (X.d (n + 1 + 1) (n + 1 + 1 + 1))

end Gen7
end OMA.P_mo_230079

/-! Section G8 -/

namespace OMA.P_mo_230079

noncomputable instance : HasDerivedCategory RightModA6 :=
  HasDerivedCategory.standard RightModA6

noncomputable instance : HasDerivedCategory (RightMod R_ring) :=
  HasDerivedCategory.standard (RightMod R_ring)

noncomputable instance : HasDerivedCategory (RightMod S_ring) :=
  HasDerivedCategory.standard (RightMod S_ring)

/-! Part 4: Derived equivalence between R_ring and S_ring over K2 -/

noncomputable def eqR : RightMod R_ring ≌ RightModA6 :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ringEquivRA6.symm.op

noncomputable def eqS : RightModA6 ≌ RightMod S_ring :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ringEquivSA6.op

instance : eqR.functor.Additive :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive ringEquivRA6.symm.op

instance : eqS.functor.Additive :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive ringEquivSA6.op

instance : eqR.inverse.Additive :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive ringEquivRA6.op

instance : eqS.inverse.Additive :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive ringEquivSA6.symm.op

noncomputable abbrev phiA6 : CochainComplex RightModA6 ℤ ⥤ CochainComplex RightModA6 ℤ :=
  con twE.δ

noncomputable abbrev phiDA6 : DerivedCategory RightModA6 ⥤ DerivedCategory RightModA6 :=
  conDer twE.δ pac_id pacE

instance : phiDA6.IsEquivalence := conDer_equiv twE pacE

noncomputable abbrev equivDerivedOfEquiv {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (E : C ≌ D) [E.functor.Additive] [E.inverse.Additive] :
    DerivedCategory C ≌ DerivedCategory D :=
  Localization.equivalence DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ))
    (E.functor.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) E.functor.mapDerivedCategory
    (E.inverse.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) E.inverse.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E.mapHomologicalComplex (.up ℤ)).unitIso.symm DerivedCategory.Q ≪≫
      Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E.mapHomologicalComplex (.up ℤ)).counitIso DerivedCategory.Q ≪≫
      Functor.leftUnitor _)

instance : eqR.functor.mapDerivedCategory.IsEquivalence :=
  (equivDerivedOfEquiv eqR).isEquivalence_functor

instance : eqS.functor.mapDerivedCategory.IsEquivalence :=
  (equivDerivedOfEquiv eqS).isEquivalence_functor

noncomputable abbrev fRS :
    DerivedCategory (RightMod R_ring) ⥤ DerivedCategory (RightMod S_ring) :=
  eqR.functor.mapDerivedCategory ⋙ phiDA6 ⋙ eqS.functor.mapDerivedCategory

noncomputable abbrev derivedEquivRS :
    DerivedCategory (RightMod R_ring) ≌ DerivedCategory (RightMod S_ring) :=
  fRS.asEquivalence

noncomputable instance : derivedEquivRS.functor.CommShift ℤ :=
  inferInstanceAs (fRS.CommShift ℤ)

instance : derivedEquivRS.functor.IsTriangulated :=
  inferInstanceAs (fRS.IsTriangulated)

instance : derivedEquivRS.functor.Additive :=
  inferInstanceAs (fRS.Additive)

lemma derivedEquivRS_linear : derivedEquivRS.functor.Linear K2 := by
  rw [Functor.linear_iff]
  intro X r
  let C := DerivedCategory.Q.objPreimage X
  have he : X ≅ DerivedCategory.Q.obj C := (DerivedCategory.Q.objObjPreimageIso X).symm
  have hr : r • 𝟙 X = he.hom ≫ (r • 𝟙 (DerivedCategory.Q.obj C)) ≫ he.inv := by simp
  rw [hr, Functor.map_comp, Functor.map_comp]
  suffices hQ : derivedEquivRS.functor.map (r • 𝟙 (DerivedCategory.Q.obj C)) =
      r • 𝟙 (derivedEquivRS.functor.obj (DerivedCategory.Q.obj C)) by
    rw [hQ, ← Category.assoc, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      ← Functor.map_comp, he.hom_inv_id, CategoryTheory.Functor.map_id]
  have h_one : derivedEquivRS.functor.map ((1 : K2) • 𝟙 (DerivedCategory.Q.obj C)) =
      (1 : K2) • 𝟙 (derivedEquivRS.functor.obj (DerivedCategory.Q.obj C)) := by
    simp
  have h_t : derivedEquivRS.functor.map (K2.t • 𝟙 (DerivedCategory.Q.obj C)) =
      K2.t • 𝟙 (derivedEquivRS.functor.obj (DerivedCategory.Q.obj C)) := by
    have hsmul_R : K2.t • (𝟙 (DerivedCategory.Q.obj C)) =
        DerivedCategory.Q.map (K2.t • (𝟙 C)) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [hsmul_R]
    change eqS.functor.mapDerivedCategory.map (phiDA6.map
      (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)))) = _
    have h1 : (eqR.functor.mapHomologicalComplex (.up ℤ)).map (K2.t • 𝟙 C) =
        zmap A6.dh dh_central ((eqR.functor.mapHomologicalComplex (.up ℤ)).obj C) := by
      ext n x
      simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
        eqR, ModuleCat.restrictScalarsEquivalenceOfRingEquiv_functor]
      change MulOpposite.op (ringEquivRA6 (algebraMap K2 R_ring K2.t)) • x =
        MulOpposite.op A6.dh • x
      have hkt : ringEquivRA6 (algebraMap K2 R_ring K2.t) = A6.dh := by
        apply A6.ext <;> simp [ringEquivRA6, A6.dh]
      rw [hkt]
    have h2 : DerivedCategory.Q.map (phiA6.map
          (zmap A6.dh dh_central ((eqR.functor.mapHomologicalComplex (.up ℤ)).obj C))) =
        DerivedCategory.Q.map
          (zmap (A6.hd + A6.dh) hd_add_dh_central
            (phiA6.obj ((eqR.functor.mapHomologicalComplex (.up ℤ)).obj C))) :=
      DerivedCategory.Q_map_eq_of_homotopy _ (con_zmap _).some
    have h3 : (eqS.functor.mapHomologicalComplex (.up ℤ)).map
          (zmap (A6.hd + A6.dh) hd_add_dh_central
            (phiA6.obj ((eqR.functor.mapHomologicalComplex (.up ℤ)).obj C))) =
        K2.t • 𝟙 ((eqS.functor.mapHomologicalComplex (.up ℤ)).obj
          (phiA6.obj ((eqR.functor.mapHomologicalComplex (.up ℤ)).obj C))) := by
      ext n x
      simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
        eqS, ModuleCat.restrictScalarsEquivalenceOfRingEquiv_functor]
      change MulOpposite.op (ringEquivSA6.symm (A6.hd + A6.dh)) • x =
        K2.t • x
      have hkt : ringEquivSA6.symm (A6.hd + A6.dh) = algebraMap K2 S_ring K2.t := by
        apply S_ring.ext; apply A6.ext <;> simp [ringEquivSA6, A6.hd, A6.dh]
      rw [hkt]
      rfl
    let eR := eqR.functor.mapDerivedCategoryFactors
    let eP : DerivedCategory.Q ⋙ phiDA6 ≅ phiA6 ⋙ DerivedCategory.Q :=
      conFac twE.δ pac_id pacE
    let eS := eqS.functor.mapDerivedCategoryFactors
    let C_A := (eqR.functor.mapHomologicalComplex (.up ℤ)).obj C
    let C_S := (eqS.functor.mapHomologicalComplex (.up ℤ)).obj (phiA6.obj C_A)
    let iso1 : eqR.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj C) ≅
        DerivedCategory.Q.obj C_A := eR.app C
    let iso2 : phiDA6.obj (DerivedCategory.Q.obj C_A) ≅
        DerivedCategory.Q.obj (phiA6.obj C_A) :=
      eP.app C_A
    let iso3 : eqS.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj (phiA6.obj C_A)) ≅
        DerivedCategory.Q.obj C_S := eS.app (phiA6.obj C_A)
    have h_step1 : eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)) ≫
        iso1.hom = iso1.hom ≫ DerivedCategory.Q.map (zmap A6.dh dh_central C_A) := by
      have hnatR := eR.hom.naturality (K2.t • 𝟙 C)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnatR
      rw [h1] at hnatR
      exact hnatR
    have h_step2 : phiDA6.map (DerivedCategory.Q.map (zmap A6.dh dh_central C_A)) ≫ iso2.hom =
        iso2.hom ≫ DerivedCategory.Q.map (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A)) := by
      have hnatP := eP.hom.naturality
        (zmap A6.dh dh_central C_A)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnatP
      rw [h2] at hnatP
      exact hnatP
    have h_step3 : eqS.functor.mapDerivedCategory.map
          (DerivedCategory.Q.map (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A))) ≫
        iso3.hom = iso3.hom ≫ DerivedCategory.Q.map (K2.t • 𝟙 C_S) := by
      have hnatS := eS.hom.naturality
        (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A))
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnatS
      rw [h3] at hnatS
      exact hnatS
    let totalIso : eqS.functor.mapDerivedCategory.obj
        (phiDA6.obj (eqR.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj C))) ≅
        DerivedCategory.Q.obj C_S :=
      eqS.functor.mapDerivedCategory.mapIso (phiDA6.mapIso iso1 ≪≫ iso2) ≪≫ iso3
    have h_step12 : phiDA6.map
          (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C))) ≫
        (phiDA6.map iso1.hom ≫ iso2.hom) =
        (phiDA6.map iso1.hom ≫ iso2.hom) ≫
          DerivedCategory.Q.map (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A)) := by
      calc phiDA6.map (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C))) ≫
            (phiDA6.map iso1.hom ≫ iso2.hom)
          = (phiDA6.map (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C))) ≫
              phiDA6.map iso1.hom) ≫ iso2.hom := (Category.assoc _ _ _).symm
        _ = phiDA6.map (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)) ≫
              iso1.hom) ≫ iso2.hom := by rw [← phiDA6.map_comp]
        _ = phiDA6.map (iso1.hom ≫ DerivedCategory.Q.map (zmap A6.dh dh_central C_A)) ≫
              iso2.hom := by rw [h_step1]
        _ = (phiDA6.map iso1.hom ≫
              phiDA6.map (DerivedCategory.Q.map (zmap A6.dh dh_central C_A))) ≫
              iso2.hom := by rw [phiDA6.map_comp]
        _ = phiDA6.map iso1.hom ≫
              (phiDA6.map (DerivedCategory.Q.map (zmap A6.dh dh_central C_A)) ≫ iso2.hom) :=
            Category.assoc _ _ _
        _ = phiDA6.map iso1.hom ≫
              (iso2.hom ≫ DerivedCategory.Q.map
                (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A))) := by rw [h_step2]
        _ = (phiDA6.map iso1.hom ≫ iso2.hom) ≫
              DerivedCategory.Q.map
                (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A)) :=
            (Category.assoc _ _ _).symm
    have h_conj : eqS.functor.mapDerivedCategory.map (phiDA6.map
          (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)))) ≫
        totalIso.hom = totalIso.hom ≫ DerivedCategory.Q.map (K2.t • 𝟙 C_S) := by
      let m12 := phiDA6.map iso1.hom ≫ iso2.hom
      let u12 := phiDA6.map (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)))
      let v12 := DerivedCategory.Q.map (zmap (A6.hd + A6.dh) hd_add_dh_central (phiA6.obj C_A))
      change eqS.functor.mapDerivedCategory.map u12 ≫
          (eqS.functor.mapDerivedCategory.map m12 ≫ iso3.hom) =
        (eqS.functor.mapDerivedCategory.map m12 ≫ iso3.hom) ≫
          DerivedCategory.Q.map (K2.t • 𝟙 C_S)
      calc eqS.functor.mapDerivedCategory.map u12 ≫
            (eqS.functor.mapDerivedCategory.map m12 ≫ iso3.hom)
          = (eqS.functor.mapDerivedCategory.map u12 ≫
              eqS.functor.mapDerivedCategory.map m12) ≫ iso3.hom := (Category.assoc _ _ _).symm
        _ = eqS.functor.mapDerivedCategory.map (u12 ≫ m12) ≫ iso3.hom := by
            rw [← eqS.functor.mapDerivedCategory.map_comp]
        _ = eqS.functor.mapDerivedCategory.map (m12 ≫ v12) ≫ iso3.hom := by
            rw [show u12 ≫ m12 = m12 ≫ v12 from h_step12]
        _ = (eqS.functor.mapDerivedCategory.map m12 ≫
              eqS.functor.mapDerivedCategory.map v12) ≫ iso3.hom := by
            rw [eqS.functor.mapDerivedCategory.map_comp]
        _ = eqS.functor.mapDerivedCategory.map m12 ≫
              (eqS.functor.mapDerivedCategory.map v12 ≫ iso3.hom) := Category.assoc _ _ _
        _ = eqS.functor.mapDerivedCategory.map m12 ≫
              (iso3.hom ≫ DerivedCategory.Q.map (K2.t • 𝟙 C_S)) := by rw [h_step3]
        _ = (eqS.functor.mapDerivedCategory.map m12 ≫ iso3.hom) ≫
              DerivedCategory.Q.map (K2.t • 𝟙 C_S) := (Category.assoc _ _ _).symm
    change eqS.functor.mapDerivedCategory.map (phiDA6.map
        (eqR.functor.mapDerivedCategory.map (DerivedCategory.Q.map (K2.t • 𝟙 C)))) =
      K2.t • 𝟙 (eqS.functor.mapDerivedCategory.obj
        (phiDA6.obj (eqR.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj C))))
    rw [← cancel_mono totalIso.hom, h_conj, Functor.map_smul, CategoryTheory.Functor.map_id,
      Linear.comp_smul, Linear.smul_comp]
    exact congrArg (fun f => K2.t • f) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hr_cases : r = 0 ∨ r = 1 ∨ r = K2.t ∨ r = 1 + K2.t := by
    have h0 : r.c0 = 0 ∨ r.c0 = 1 := zmod2_cases r.c0
    have h1 : r.c1 = 0 ∨ r.c1 = 1 := zmod2_cases r.c1
    rcases h0 with hc0 | hc0 <;> rcases h1 with hc1 | hc1
    · left; apply K2.ext <;> simp [hc0, hc1]
    · right; right; left; apply K2.ext <;> simp [hc0, hc1, K2.t]
    · right; left; apply K2.ext <;> simp [hc0, hc1]
    · right; right; right; apply K2.ext <;> simp [hc0, hc1, K2.t]
  rcases hr_cases with rfl | rfl | rfl | rfl
  · simp
  · simp [h_one]
  · exact h_t
  · rw [add_smul, Functor.map_add, h_one, h_t, add_smul]

lemma derived_equivalent_RS : DerivedEquivalent K2 R_ring S_ring :=
  ⟨derivedEquivRS, inferInstance, derivedEquivRS_linear, inferInstance⟩

end OMA.P_mo_230079

/-! Section G9 -/

namespace OMA.P_mo_230079

/-! Part 5: Impossibility of a standard/tensor derived equivalence over K2 -/

-- Direct summands P1 and P2 of S_ring
abbrev P1_mod : Type := { s : S_ring // S_ring.e1 * s = s }
abbrev P2_mod : Type := { s : S_ring // S_ring.e2 * s = s }

namespace P1_mod

instance : Zero P1_mod := ⟨⟨0, by simp [mul_zero]⟩⟩
instance : Add P1_mod := ⟨fun a b => ⟨a.1 + b.1, by simp [mul_add, a.2, b.2]⟩⟩
instance : Neg P1_mod := ⟨fun a => ⟨-a.1, by
  have hna : -a.1 = a.1 := S_ring.ext (A6.neg_eq_self a.1.val)
  rw [hna, a.2]⟩⟩

@[simp] lemma zero_val : (0 : P1_mod).1 = 0 := rfl
@[simp] lemma add_val (a b : P1_mod) : (a + b).1 = a.1 + b.1 := rfl
@[simp] lemma neg_val (a : P1_mod) : (-a).1 = -a.1 := rfl

instance : AddCommGroup P1_mod where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul S_ringᵐᵒᵖ P1_mod := ⟨fun r x => ⟨x.1 * r.unop, by rw [← mul_assoc, x.2]⟩⟩

@[simp] lemma smul_val' (r : S_ringᵐᵒᵖ) (x : P1_mod) :
    (r • x).1 = x.1 * r.unop := rfl

@[simp] lemma smul_val (r : S_ring) (x : P1_mod) :
    (MulOpposite.op r • x).1 = x.1 * r := rfl

instance : Module S_ringᵐᵒᵖ P1_mod where
  one_smul x := Subtype.ext (by simp [MulOpposite.unop_one])
  mul_smul r s x := Subtype.ext (by simp [MulOpposite.unop_mul, mul_assoc])
  smul_zero r := Subtype.ext (by simp)
  smul_add r x y := Subtype.ext (by simp [add_mul])
  add_smul r s x := Subtype.ext (by simp [mul_add])
  zero_smul x := Subtype.ext (by simp)

lemma finite : Finite P1_mod := by
  haveI : Finite A6 := A6.finite_A6
  haveI : Finite S_ring := Finite.of_injective S_ring.val (fun a b h => S_ring.ext h)
  exact Subtype.finite

end P1_mod

namespace P2_mod

instance : Zero P2_mod := ⟨⟨0, by simp [mul_zero]⟩⟩
instance : Add P2_mod := ⟨fun a b => ⟨a.1 + b.1, by simp [mul_add, a.2, b.2]⟩⟩
instance : Neg P2_mod := ⟨fun a => ⟨-a.1, by
  have hna : -a.1 = a.1 := S_ring.ext (A6.neg_eq_self a.1.val)
  rw [hna, a.2]⟩⟩

@[simp] lemma zero_val : (0 : P2_mod).1 = 0 := rfl
@[simp] lemma add_val (a b : P2_mod) : (a + b).1 = a.1 + b.1 := rfl
@[simp] lemma neg_val (a : P2_mod) : (-a).1 = -a.1 := rfl

instance : AddCommGroup P2_mod where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul S_ringᵐᵒᵖ P2_mod := ⟨fun r x => ⟨x.1 * r.unop, by rw [← mul_assoc, x.2]⟩⟩

@[simp] lemma smul_val' (r : S_ringᵐᵒᵖ) (x : P2_mod) :
    (r • x).1 = x.1 * r.unop := rfl

@[simp] lemma smul_val (r : S_ring) (x : P2_mod) :
    (MulOpposite.op r • x).1 = x.1 * r := rfl

instance : Module S_ringᵐᵒᵖ P2_mod where
  one_smul x := Subtype.ext (by simp [MulOpposite.unop_one])
  mul_smul r s x := Subtype.ext (by simp [MulOpposite.unop_mul, mul_assoc])
  smul_zero r := Subtype.ext (by simp)
  smul_add r x y := Subtype.ext (by simp [add_mul])
  add_smul r s x := Subtype.ext (by simp [mul_add])
  zero_smul x := Subtype.ext (by simp)

lemma finite : Finite P2_mod := by
  haveI : Finite A6 := A6.finite_A6
  haveI : Finite S_ring := Finite.of_injective S_ring.val (fun a b h => S_ring.ext h)
  exact Subtype.finite

end P2_mod

lemma S_ring_finite : Finite S_ring := by
  haveI : Finite A6 := A6.finite_A6
  exact Finite.of_injective S_ring.val (fun a b h => S_ring.ext h)

lemma R_ring_finite : Finite R_ring := by
  haveI : Finite A6 := A6.finite_A6
  exact Finite.of_injective R_ring.val (fun a b h => R_ring.ext h)

def ProjModule (a b : ℕ) : RightMod S_ring :=
  ModuleCat.of S_ringᵐᵒᵖ ((Fin a → P1_mod) × (Fin b → P2_mod))

@[simp] lemma ProjModule_zero_fst {a b : ℕ} : (0 : ProjModule a b).1 = 0 := rfl
@[simp] lemma ProjModule_zero_snd {a b : ℕ} : (0 : ProjModule a b).2 = 0 := rfl
@[simp] lemma ProjModule_add_fst {a b : ℕ} (p q : ProjModule a b) : (p + q).1 = p.1 + q.1 := rfl
@[simp] lemma ProjModule_add_snd {a b : ℕ} (p q : ProjModule a b) : (p + q).2 = p.2 + q.2 := rfl
@[simp] lemma ProjModule_smul_fst {a b : ℕ} (r : S_ringᵐᵒᵖ) (p : ProjModule a b) :
    (r • p).1 = r • p.1 := rfl
@[simp] lemma ProjModule_smul_snd {a b : ℕ} (r : S_ringᵐᵒᵖ) (p : ProjModule a b) :
    (r • p).2 = r • p.2 := rfl

lemma ProjModule.ext {a b : ℕ} {x y : ProjModule a b}
    (h1 : ∀ i, x.1 i = y.1 i) (h2 : ∀ j, x.2 j = y.2 j) : x = y :=
  Prod.ext (funext h1) (funext h2)

lemma projModule_finite (a b : ℕ) : Finite (ProjModule a b) := by
  haveI : Finite P1_mod := P1_mod.finite
  haveI : Finite P2_mod := P2_mod.finite
  change Finite ((Fin a → P1_mod) × (Fin b → P2_mod))
  infer_instance

lemma projModule_projective (a b : ℕ) : CategoryTheory.Projective (ProjModule a b) := by
  let FreeType := (Fin a ⊕ Fin b) → S_ringᵐᵒᵖ
  let bFree : Module.Basis (Fin a ⊕ Fin b) S_ringᵐᵒᵖ FreeType :=
    Pi.basisFun S_ringᵐᵒᵖ (Fin a ⊕ Fin b)
  haveI hFree : Module.Projective S_ringᵐᵒᵖ FreeType := Module.Projective.of_basis bFree
  let incl : ((Fin a → P1_mod) × (Fin b → P2_mod)) →ₗ[S_ringᵐᵒᵖ] FreeType :=
    { toFun := fun p => Sum.elim (fun i => MulOpposite.op (p.1 i).1) (fun j => MulOpposite.op (p.2 j).1)
      map_add' := fun p q => by ext x; cases x <;> rfl
      map_smul' := fun r p => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        ext x; cases x <;> rfl }
  let proj : FreeType →ₗ[S_ringᵐᵒᵖ] ((Fin a → P1_mod) × (Fin b → P2_mod)) :=
    { toFun := fun f =>
        (fun i => ⟨S_ring.e1 * (f (Sum.inl i)).unop, by
            rw [← mul_assoc]; rfl⟩,
         fun j => ⟨S_ring.e2 * (f (Sum.inr j)).unop, by
            rw [← mul_assoc]; rfl⟩)
      map_add' := fun f g => by
        apply Prod.ext
        · funext i; exact Subtype.ext (mul_add _ _ _)
        · funext j; exact Subtype.ext (mul_add _ _ _)
      map_smul' := fun r f => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        apply Prod.ext
        · funext i; exact Subtype.ext (mul_assoc _ _ _).symm
        · funext j; exact Subtype.ext (mul_assoc _ _ _).symm }
  have h_split : proj.comp incl = LinearMap.id := by
    refine LinearMap.ext fun p => ?_
    apply Prod.ext
    · funext i; exact Subtype.ext (p.1 i).2
    · funext j; exact Subtype.ext (p.2 j).2
  haveI hmod : Module.Projective S_ringᵐᵒᵖ (ProjModule a b) := by
    refine Module.Projective.of_lifting_property ?_
    intro M N _ _ _ _ f g hf
    have hf' : Function.Surjective f := hf
    obtain ⟨liftFree, hLiftFree⟩ := Module.projective_lifting_property f (g.comp proj) hf'
    refine ⟨liftFree.comp incl, ?_⟩
    refine LinearMap.ext fun x => ?_
    have h1 : f (liftFree (incl x)) = g (proj (incl x)) :=
      LinearMap.congr_fun hLiftFree (incl x)
    have h2 : proj (incl x) = x := LinearMap.congr_fun h_split x
    change f (liftFree (incl x)) = g x
    rw [h1, h2]
  exact ModuleCat.projective_of_categoryTheory_projective (ProjModule a b)

-- Jacobson radical of S_ring and right S_ring-modules
def isRadS (s : S_ring) : Prop := s.val.c0 = 0 ∧ s.val.c1 = 0

lemma isRadS_mul_right {s : S_ring} (hs : isRadS s) (r : S_ring) : isRadS (s * r) := by
  rcases hs with ⟨h0, h1⟩
  constructor <;> simp [S_ring.mul_val, h0, h1]

lemma isRadS_mul_left (r : S_ring) {s : S_ring} (hs : isRadS s) : isRadS (r * s) := by
  rcases hs with ⟨h0, h1⟩
  constructor <;> simp [S_ring.mul_val, h0, h1]

lemma isRadS_mul3 {a b c : S_ring} (ha : isRadS a) (hb : isRadS b) (hc : isRadS c) :
    a * b * c = 0 := by
  rcases ha with ⟨a0, a1⟩
  rcases hb with ⟨b0, b1⟩
  rcases hc with ⟨c0, c1⟩
  apply S_ring.ext; apply A6.ext <;> simp [a0, a1, b0, b1, c0, c1]

lemma isRadS_decomp {s : S_ring} (hs : isRadS s) :
    s = (if s.val.c2 = 0 then 0 else S_ring.dS) +
        (if s.val.c3 = 0 then 0 else S_ring.hS) +
        (if s.val.c4 = 0 then 0 else S_ring.hdS) +
        (if s.val.c5 = 0 then 0 else S_ring.dhS) := by
  rcases hs with ⟨h0, h1⟩
  apply S_ring.ext; apply A6.ext
  · simp [h0, apply_ite S_ring.val, apply_ite A6.c0, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]
  · simp [h1, apply_ite S_ring.val, apply_ite A6.c1, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]
  · rcases zmod2_cases s.val.c2 with h2 | h2 <;> simp [h2, apply_ite S_ring.val, apply_ite A6.c2, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]
  · rcases zmod2_cases s.val.c3 with h3 | h3 <;> simp [h3, apply_ite S_ring.val, apply_ite A6.c3, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]
  · rcases zmod2_cases s.val.c4 with h4 | h4 <;> simp [h4, apply_ite S_ring.val, apply_ite A6.c4, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]
  · rcases zmod2_cases s.val.c5 with h5 | h5 <;> simp [h5, apply_ite S_ring.val, apply_ite A6.c5, S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]

def radMod (V : Type) [AddCommGroup V] [Module S_ringᵐᵒᵖ V] : Submodule S_ringᵐᵒᵖ V where
  carrier := { v : V | ∃ x₁ x₂ x₃ x₄ : V,
    v = MulOpposite.op S_ring.dS • x₁ + MulOpposite.op S_ring.hS • x₂ +
        MulOpposite.op S_ring.hdS • x₃ + MulOpposite.op S_ring.dhS • x₄ }
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨x1, x2, x3, x4, rfl⟩ ⟨y1, y2, y3, y4, rfl⟩
    refine ⟨x1 + y1, x2 + y2, x3 + y3, x4 + y4, ?_⟩
    simp only [smul_add]; abel
  smul_mem' := by
    rintro r v ⟨x1, x2, x3, x4, rfl⟩
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
    have hd : S_ring.dS * s =
        (if s.val.c0 = 0 then 0 else S_ring.dS) + (if s.val.c3 = 0 then 0 else S_ring.dhS) := by
      rcases zmod2_cases s.val.c0 with h0 | h0 <;> rcases zmod2_cases s.val.c3 with h3 | h3 <;>
        (apply S_ring.ext; apply A6.ext <;> simp [h0, h3, S_ring.dS, S_ring.dhS, A6.d, A6.dh])
    have hh : S_ring.hS * s =
        (if s.val.c1 = 0 then 0 else S_ring.hS) + (if s.val.c2 = 0 then 0 else S_ring.hdS) := by
      rcases zmod2_cases s.val.c1 with h1 | h1 <;> rcases zmod2_cases s.val.c2 with h2 | h2 <;>
        (apply S_ring.ext; apply A6.ext <;> simp [h1, h2, S_ring.hS, S_ring.hdS, A6.h, A6.hd])
    have hhd : S_ring.hdS * s = (if s.val.c0 = 0 then 0 else S_ring.hdS) := by
      rcases zmod2_cases s.val.c0 with h0 | h0 <;>
        (apply S_ring.ext; apply A6.ext <;> simp [h0, S_ring.hdS, A6.hd])
    have hdh : S_ring.dhS * s = (if s.val.c1 = 0 then 0 else S_ring.dhS) := by
      rcases zmod2_cases s.val.c1 with h1 | h1 <;>
        (apply S_ring.ext; apply A6.ext <;> simp [h1, S_ring.dhS, A6.dh])
    refine ⟨if s.val.c0 = 0 then 0 else x1,
            if s.val.c1 = 0 then 0 else x2,
            (if s.val.c2 = 0 then 0 else x2) + (if s.val.c0 = 0 then 0 else x3),
            (if s.val.c3 = 0 then 0 else x1) + (if s.val.c1 = 0 then 0 else x4), ?_⟩
    simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul, hd, hh, hhd, hdh]
    by_cases h0 : s.val.c0 = 0 <;> by_cases h1 : s.val.c1 = 0 <;>
      by_cases h2 : s.val.c2 = 0 <;> by_cases h3 : s.val.c3 = 0 <;>
      (simp only [h0, h1, h2, h3, ↓reduceIte, MulOpposite.op_add, add_smul, smul_add,
        MulOpposite.op_zero, zero_smul, smul_zero, add_zero, zero_add]; try abel)

lemma op_rad_mem_radMod {V : Type} [AddCommGroup V] [Module S_ringᵐᵒᵖ V]
    {s : S_ring} (hs : isRadS s) (x : V) : MulOpposite.op s • x ∈ radMod V := by
  have hd := isRadS_decomp hs
  rw [hd]
  refine ⟨if s.val.c2 = 0 then 0 else x, if s.val.c3 = 0 then 0 else x,
          if s.val.c4 = 0 then 0 else x, if s.val.c5 = 0 then 0 else x, ?_⟩
  by_cases h2 : s.val.c2 = 0 <;> by_cases h3 : s.val.c3 = 0 <;>
    by_cases h4 : s.val.c4 = 0 <;> by_cases h5 : s.val.c5 = 0 <;>
    simp [h2, h3, h4, h5, MulOpposite.op_add, add_smul]

lemma radMod_map {M N : RightMod S_ring} (f : M ⟶ N) {v : M} (hv : v ∈ radMod M) :
    f v ∈ radMod N := by
  rcases hv with ⟨x1, x2, x3, x4, rfl⟩
  refine ⟨f x1, f x2, f x3, f x4, ?_⟩
  simp [map_add, map_smul]

lemma radMod_smul_rad_rad {V : Type} [AddCommGroup V] [Module S_ringᵐᵒᵖ V]
    {a b : S_ring} (ha : isRadS a) (hb : isRadS b) {v : V} (hv : v ∈ radMod V) :
    MulOpposite.op b • (MulOpposite.op a • v) = 0 := by
  rcases hv with ⟨x1, x2, x3, x4, rfl⟩
  have hd : isRadS S_ring.dS := ⟨rfl, rfl⟩
  have hh : isRadS S_ring.hS := ⟨rfl, rfl⟩
  have hhd : isRadS S_ring.hdS := ⟨rfl, rfl⟩
  have hdh : isRadS S_ring.dhS := ⟨rfl, rfl⟩
  simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul,
    isRadS_mul3 hd ha hb, isRadS_mul3 hh ha hb, isRadS_mul3 hhd ha hb, isRadS_mul3 hdh ha hb,
    MulOpposite.op_zero, zero_smul, add_zero]

lemma K2_t_smul_radMod {V : RightMod S_ring}
    {v : V} (hv : v ∈ radMod V) : K2.t • v = 0 := by
  change MulOpposite.op (algebraMap K2 S_ring K2.t) • v = 0
  have ht : algebraMap K2 S_ring K2.t = S_ring.hdS + S_ring.dhS := by
    apply S_ring.ext; apply A6.ext <;> simp [K2.t, S_ring.hdS, S_ring.dhS, A6.hd, A6.dh]
  rw [ht]
  rcases hv with ⟨x1, x2, x3, x4, rfl⟩
  have h1 : S_ring.dS * (S_ring.hdS + S_ring.dhS) = 0 := by
    apply S_ring.ext; apply A6.ext <;> simp [S_ring.dS, S_ring.hdS, S_ring.dhS, A6.d, A6.hd, A6.dh]
  have h2 : S_ring.hS * (S_ring.hdS + S_ring.dhS) = 0 := by
    apply S_ring.ext; apply A6.ext <;> simp [S_ring.hS, S_ring.hdS, S_ring.dhS, A6.h, A6.hd, A6.dh]
  have h3 : S_ring.hdS * (S_ring.hdS + S_ring.dhS) = 0 := by
    apply S_ring.ext; apply A6.ext <;> simp [S_ring.hdS, S_ring.dhS, A6.hd, A6.dh]
  have h4 : S_ring.dhS * (S_ring.hdS + S_ring.dhS) = 0 := by
    apply S_ring.ext; apply A6.ext <;> simp [S_ring.hdS, S_ring.dhS, A6.hd, A6.dh]
  simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul, h1, h2, h3, h4,
    MulOpposite.op_zero, zero_smul, add_zero]

lemma nakayama_S {V : Type} [AddCommGroup V] [Module S_ringᵐᵒᵖ V]
    (U : Submodule S_ringᵐᵒᵖ V)
    (hcov : ∀ v : V, ∃ u ∈ U, ∃ r ∈ radMod V, v = u + r) : U = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have hd : isRadS S_ring.dS := ⟨rfl, rfl⟩
  have hh : isRadS S_ring.hS := ⟨rfl, rfl⟩
  have hhd : isRadS S_ring.hdS := ⟨rfl, rfl⟩
  have hdh : isRadS S_ring.dhS := ⟨rfl, rfl⟩
  have step2 : ∀ (s : S_ring) (w : V), isRadS s →
      ∃ u ∈ U, ∃ z₁ z₂ z₃ z₄ : V,
        MulOpposite.op s • w = u +
          MulOpposite.op (S_ring.dS * s) • z₁ + MulOpposite.op (S_ring.hS * s) • z₂ +
          MulOpposite.op (S_ring.hdS * s) • z₃ + MulOpposite.op (S_ring.dhS * s) • z₄ := by
    intro s w hs
    obtain ⟨u, hu, r, hr, rfl⟩ := hcov w
    rcases hr with ⟨z1, z2, z3, z4, rfl⟩
    refine ⟨MulOpposite.op s • u, U.smul_mem _ hu, z1, z2, z3, z4, ?_⟩
    simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul]; abel
  have step3 : ∀ (a b : S_ring) (w : V), isRadS a → isRadS b →
      ∃ u ∈ U, MulOpposite.op (a * b) • w = u := by
    intro a b w ha hb
    obtain ⟨u, hu, r, hr, rfl⟩ := hcov w
    refine ⟨MulOpposite.op (a * b) • u, U.smul_mem _ hu, ?_⟩
    rw [smul_add, MulOpposite.op_mul, mul_smul, mul_smul, radMod_smul_rad_rad ha hb hr, add_zero]
  obtain ⟨u0, hu0, r0, hr0, rfl⟩ := hcov v
  rcases hr0 with ⟨x1, x2, x3, x4, rfl⟩
  obtain ⟨u1, hu1, a1, a2, a3, a4, hx1⟩ := step2 S_ring.dS x1 hd
  obtain ⟨u2, hu2, b1, b2, b3, b4, hx2⟩ := step2 S_ring.hS x2 hh
  obtain ⟨u3, hu3, c1, c2, c3, c4, hx3⟩ := step2 S_ring.hdS x3 hhd
  obtain ⟨u4, hu4, d1, d2, d3, d4, hx4⟩ := step2 S_ring.dhS x4 hdh
  obtain ⟨v1, hv1, e1⟩ := step3 S_ring.dS S_ring.dS a1 hd hd
  obtain ⟨v2, hv2, e2⟩ := step3 S_ring.hS S_ring.dS a2 hh hd
  obtain ⟨v3, hv3, e3⟩ := step3 S_ring.hdS S_ring.dS a3 hhd hd
  obtain ⟨v4, hv4, e4⟩ := step3 S_ring.dhS S_ring.dS a4 hdh hd
  obtain ⟨w1, hw1, f1⟩ := step3 S_ring.dS S_ring.hS b1 hd hh
  obtain ⟨w2, hw2, f2⟩ := step3 S_ring.hS S_ring.hS b2 hh hh
  obtain ⟨w3, hw3, f3⟩ := step3 S_ring.hdS S_ring.hS b3 hhd hh
  obtain ⟨w4, hw4, f4⟩ := step3 S_ring.dhS S_ring.hS b4 hdh hh
  obtain ⟨p1, hp1, g1⟩ := step3 S_ring.dS S_ring.hdS c1 hd hhd
  obtain ⟨p2, hp2, g2⟩ := step3 S_ring.hS S_ring.hdS c2 hh hhd
  obtain ⟨p3, hp3, g3⟩ := step3 S_ring.hdS S_ring.hdS c3 hhd hhd
  obtain ⟨p4, hp4, g4⟩ := step3 S_ring.dhS S_ring.hdS c4 hdh hhd
  obtain ⟨q1, hq1, k1⟩ := step3 S_ring.dS S_ring.dhS d1 hd hdh
  obtain ⟨q2, hq2, k2⟩ := step3 S_ring.hS S_ring.dhS d2 hh hdh
  obtain ⟨q3, hq3, k3⟩ := step3 S_ring.hdS S_ring.dhS d3 hhd hdh
  obtain ⟨q4, hq4, k4⟩ := step3 S_ring.dhS S_ring.dhS d4 hdh hdh
  rw [hx1, hx2, hx3, hx4, e1, e2, e3, e4, f1, f2, f3, f4,
    g1, g2, g3, g4, k1, k2, k3, k4]
  repeat' apply U.add_mem
  all_goals assumption

-- Minimal projective cover of any finite RightMod S_ring
lemma zmod2_smul_eq {M : Type} [AddCommGroup M] [Module S_ringᵐᵒᵖ M] (c : ZMod 2) (m : M) :
    (if c = 0 then (0 : M) else m) = MulOpposite.op (⟨⟨c, c, 0, 0, 0, 0⟩⟩ : S_ring) • m := by
  rcases zmod2_cases c with rfl | rfl <;> simp
  · rw [show (⟨⟨0, 0, 0, 0, 0, 0⟩⟩ : S_ring) = 0 from rfl, MulOpposite.op_zero, zero_smul]
  · rw [show (⟨⟨1, 1, 0, 0, 0, 0⟩⟩ : S_ring) = 1 from rfl, MulOpposite.op_one, one_smul]

lemma proj1_elem_rad {s : P1_mod} (hs : s.1.val.c0 = 0) :
    s ∈ radMod P1_mod := by
  have he1 := s.2
  have hc1 : s.1.val.c1 = 0 := by
    have := congrArg (fun x => x.val.c1) he1; simpa [S_ring.e1, A6.e1] using this.symm
  have hrad : isRadS s.1 := ⟨hs, hc1⟩
  have h_eq' : MulOpposite.op s.1 •
      (⟨S_ring.e1, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e1, A6.e1]⟩ : P1_mod) = s :=
    Subtype.ext he1
  rw [← h_eq']
  exact op_rad_mem_radMod hrad _

lemma proj2_elem_rad {s : P2_mod} (hs : s.1.val.c1 = 0) :
    s ∈ radMod P2_mod := by
  have he2 := s.2
  have hc0 : s.1.val.c0 = 0 := by
    have := congrArg (fun x => x.val.c0) he2; simpa [S_ring.e2, A6.e2] using this.symm
  have hrad : isRadS s.1 := ⟨hc0, hs⟩
  have h_eq : MulOpposite.op s.1 •
      (⟨S_ring.e2, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e2, A6.e2]⟩ : P2_mod) = s :=
    Subtype.ext he2
  rw [← h_eq]
  exact op_rad_mem_radMod hrad _

def zmod2ToSOp : ZMod 2 →+* S_ringᵐᵒᵖ where
  toFun c := MulOpposite.op ⟨⟨c, c, 0, 0, 0, 0⟩⟩
  map_one' := by apply MulOpposite.unop_injective; apply S_ring.ext; apply A6.ext <;> rfl
  map_mul' a b := by apply MulOpposite.unop_injective; apply S_ring.ext; apply A6.ext <;> simp [mul_comm]
  map_zero' := by apply MulOpposite.unop_injective; apply S_ring.ext; apply A6.ext <;> rfl
  map_add' a b := by apply MulOpposite.unop_injective; apply S_ring.ext; apply A6.ext <;> simp

lemma exists_minimal_proj_cover (V : RightMod S_ring) [Finite V] :
    ∃ (a b : ℕ) (π : ProjModule a b ⟶ V),
      Function.Surjective π ∧ LinearMap.ker π.hom ≤ radMod (ProjModule a b) := by
  let Q := V ⧸ radMod V
  let mkQ : V →ₗ[S_ringᵐᵒᵖ] Q := (radMod V).mkQ
  have hQ_rad : ∀ {s : S_ring} (hs : isRadS s) (q : Q), MulOpposite.op s • q = 0 := by
    intro s hs q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      exact (Submodule.Quotient.mk_eq_zero (radMod V)).mpr (op_rad_mem_radMod hs v)
  letI : Module (ZMod 2) Q := Module.compHom Q zmod2ToSOp
  let Q1 : Submodule (ZMod 2) Q :=
    { carrier := { q : Q | MulOpposite.op S_ring.e1 • q = q }
      zero_mem' := by simp
      add_mem' := by intro a b ha hb; change MulOpposite.op S_ring.e1 • (a + b) = a + b; rw [smul_add, ha, hb]
      smul_mem' := fun c q hq => by rcases zmod2_cases c with rfl | rfl <;> simp_all }
  let Q2 : Submodule (ZMod 2) Q :=
    { carrier := { q : Q | MulOpposite.op S_ring.e2 • q = q }
      zero_mem' := by simp
      add_mem' := by intro a b ha hb; change MulOpposite.op S_ring.e2 • (a + b) = a + b; rw [smul_add, ha, hb]
      smul_mem' := fun c q hq => by rcases zmod2_cases c with rfl | rfl <;> simp_all }
  haveI : Finite Q := Finite.of_surjective (radMod V).mkQ (radMod V).mkQ_surjective
  haveI : Finite Q1 := inferInstance
  haveI : Finite Q2 := inferInstance
  haveI : Module.Finite (ZMod 2) Q1 := Module.Finite.of_finite
  haveI : Module.Finite (ZMod 2) Q2 := Module.Finite.of_finite
  let B1 := Module.Free.chooseBasis (ZMod 2) Q1
  let B2 := Module.Free.chooseBasis (ZMod 2) Q2
  let eq1 := Fintype.equivFin (Module.Free.ChooseBasisIndex (ZMod 2) Q1)
  let eq2 := Fintype.equivFin (Module.Free.ChooseBasisIndex (ZMod 2) Q2)
  let a := Fintype.card (Module.Free.ChooseBasisIndex (ZMod 2) Q1)
  let b := Fintype.card (Module.Free.ChooseBasisIndex (ZMod 2) Q2)
  let b1 : Module.Basis (Fin a) (ZMod 2) Q1 := B1.reindex eq1
  let b2 : Module.Basis (Fin b) (ZMod 2) Q2 := B2.reindex eq2
  let liftQ1 : Fin a → V := fun i =>
    MulOpposite.op S_ring.e1 • Classical.choose (Submodule.Quotient.mk_surjective (radMod V) (b1 i).1)
  let liftQ2 : Fin b → V := fun j =>
    MulOpposite.op S_ring.e2 • Classical.choose (Submodule.Quotient.mk_surjective (radMod V) (b2 j).1)
  have hl1 : ∀ i, mkQ (liftQ1 i) = (b1 i).1 := by
    intro i
    dsimp [liftQ1, mkQ]
    have hs := Classical.choose_spec (Submodule.Quotient.mk_surjective (radMod V) (b1 i).1)
    change MulOpposite.op S_ring.e1 • (radMod V).mkQ _ = (b1 i).1
    rw [Submodule.mkQ_apply, hs]
    exact (b1 i).2
  have hl2 : ∀ j, mkQ (liftQ2 j) = (b2 j).1 := by
    intro j
    dsimp [liftQ2, mkQ]
    have hs := Classical.choose_spec (Submodule.Quotient.mk_surjective (radMod V) (b2 j).1)
    change MulOpposite.op S_ring.e2 • (radMod V).mkQ _ = (b2 j).1
    rw [Submodule.mkQ_apply, hs]
    exact (b2 j).2
  have he1_l1 : ∀ i, MulOpposite.op S_ring.e1 • liftQ1 i = liftQ1 i := by
    intro i; dsimp [liftQ1]
    rw [← mul_smul, ← MulOpposite.op_mul,
      show S_ring.e1 * S_ring.e1 = S_ring.e1 from rfl]
  have he2_l2 : ∀ j, MulOpposite.op S_ring.e2 • liftQ2 j = liftQ2 j := by
    intro j; dsimp [liftQ2]
    rw [← mul_smul, ← MulOpposite.op_mul,
      show S_ring.e2 * S_ring.e2 = S_ring.e2 from rfl]
  let π : ProjModule a b ⟶ V := ModuleCat.ofHom
    { toFun := fun p =>
        (∑ i : Fin a, MulOpposite.op (p.1 i).1 • liftQ1 i) +
        (∑ j : Fin b, MulOpposite.op (p.2 j).1 • liftQ2 j)
      map_add' := fun p q => by
        simp only [ProjModule_add_fst, ProjModule_add_snd, prod_add_fst', prod_add_snd',
          Pi.add_apply, P1_mod.add_val, P2_mod.add_val, MulOpposite.op_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
        simp only [RingHom.id_apply, ProjModule_smul_fst, ProjModule_smul_snd,
          prod_smul_fst', prod_smul_snd', Pi.smul_apply, P1_mod.smul_val, P2_mod.smul_val,
          MulOpposite.op_mul, mul_smul, Finset.smul_sum, smul_add] }
  refine ⟨a, b, π, ?_, ?_⟩
  · -- Surjectivity via Nakayama
    have h_range : LinearMap.range π.hom = ⊤ := by
      refine nakayama_S (LinearMap.range π.hom) ?_
      intro v
      let q : Q := mkQ v
      let q1 : Q1 := ⟨MulOpposite.op S_ring.e1 • q, by
        simp [Q1, ← mul_smul, ← MulOpposite.op_mul,
          show S_ring.e1 * S_ring.e1 = S_ring.e1 from rfl]⟩
      let q2 : Q2 := ⟨MulOpposite.op S_ring.e2 • q, by
        simp [Q2, ← mul_smul, ← MulOpposite.op_mul,
          show S_ring.e2 * S_ring.e2 = S_ring.e2 from rfl]⟩
      have hq_split : q = q1.1 + q2.1 := by
        have h12 : S_ring.e1 + S_ring.e2 = 1 := rfl
        rw [← add_smul, ← MulOpposite.op_add, h12, MulOpposite.op_one, one_smul]
      let p : ProjModule a b :=
        (fun i => ⟨if b1.repr q1 i = 0 then 0 else S_ring.e1, by
            by_cases h : b1.repr q1 i = 0
            · simp [h]
            · simp only [h, ↓reduceIte]; rfl⟩,
         fun j => ⟨if b2.repr q2 j = 0 then 0 else S_ring.e2, by
            by_cases h : b2.repr q2 j = 0
            · simp [h]
            · simp only [h, ↓reduceIte]; rfl⟩)
      have h_mkQ_π : mkQ (π p) = q := by
        have h_term1 : ∀ i : Fin a, mkQ (MulOpposite.op (p.1 i).1 • liftQ1 i) =
            (b1.repr q1 i) • (b1 i).1 := by
          intro i
          by_cases h : b1.repr q1 i = 0
          · simp [p, h]
          · have hc : b1.repr q1 i = 1 :=
              (zmod2_cases (b1.repr q1 i)).resolve_left h
            simp [p, h, hc, map_smul, hl1 i, he1_l1 i]
        have h_term2 : ∀ j : Fin b, mkQ (MulOpposite.op (p.2 j).1 • liftQ2 j) =
            (b2.repr q2 j) • (b2 j).1 := by
          intro j
          by_cases h : b2.repr q2 j = 0
          · simp [p, h]
          · have hc : b2.repr q2 j = 1 :=
              (zmod2_cases (b2.repr q2 j)).resolve_left h
            simp [p, h, hc, map_smul, hl2 j, he2_l2 j]
        have hs1 : (∑ i : Fin a, (b1.repr q1 i) • (b1 i).1) = q1.1 := by
          have h := congrArg (Submodule.subtype Q1) (b1.sum_repr q1)
          rw [map_sum] at h
          exact h
        have hs2 : (∑ j : Fin b, (b2.repr q2 j) • (b2 j).1) = q2.1 := by
          have h := congrArg (Submodule.subtype Q2) (b2.sum_repr q2)
          rw [map_sum] at h
          exact h
        change mkQ ((∑ i, _) + (∑ j, _)) = q
        rw [map_add, map_sum, map_sum]
        simp only [h_term1, h_term2, hs1, hs2, ← hq_split]
      have h_diff : v - π p ∈ radMod V := by
        apply (Submodule.Quotient.mk_eq_zero (radMod V)).mp
        change mkQ (v - π p) = 0
        rw [map_sub, h_mkQ_π]
        exact sub_self q
      refine ⟨π p, ⟨p, rfl⟩, v - π p, h_diff, by abel⟩
    intro v
    have hv : v ∈ LinearMap.range π.hom := h_range.symm ▸ Submodule.mem_top
    exact hv
  · -- ker π ≤ radMod
    intro p hp
    have h0 : mkQ (π p) = 0 := by rw [LinearMap.mem_ker.mp hp, map_zero]
    have hnegS : ∀ x : S_ring, -x = x := fun x => S_ring.ext (A6.neg_eq_self x.val)
    have h_decomp1 : ∀ (s : P1_mod),
        ∃ r : S_ring, isRadS r ∧ s.1 = (if s.1.val.c0 = 0 then 0 else S_ring.e1) + r := by
      intro s
      have he1 := s.2
      have hc1 : s.1.val.c1 = 0 := by
        have := congrArg (fun x => x.val.c1) he1; simpa [S_ring.e1, A6.e1] using this.symm
      let r : S_ring := s.1 + (if s.1.val.c0 = 0 then 0 else S_ring.e1)
      refine ⟨r, ⟨?_, ?_⟩, ?_⟩
      · rcases zmod2_cases s.1.val.c0 with h | h <;>
          simp [r, h, S_ring.e1, A6.e1, show (1 + 1 : ZMod 2) = 0 from rfl]
      · rcases zmod2_cases s.1.val.c0 with h | h <;> simp [r, h, hc1, S_ring.e1, A6.e1]
      · dsimp only [r]
        have hself : ∀ y : S_ring, y + (s.1 + y) = s.1 := fun y => by
          have hyy : y + y = 0 := S_ring.ext (A6.add_self y.val)
          calc y + (s.1 + y) = s.1 + (y + y) := by abel
            _ = s.1 := by rw [hyy, add_zero]
        exact (hself _).symm
    have h_decomp2 : ∀ (s : P2_mod),
        ∃ r : S_ring, isRadS r ∧ s.1 = (if s.1.val.c1 = 0 then 0 else S_ring.e2) + r := by
      intro s
      have he2 := s.2
      have hc0 : s.1.val.c0 = 0 := by
        have := congrArg (fun x => x.val.c0) he2; simpa [S_ring.e2, A6.e2] using this.symm
      let r : S_ring := s.1 + (if s.1.val.c1 = 0 then 0 else S_ring.e2)
      refine ⟨r, ⟨?_, ?_⟩, ?_⟩
      · rcases zmod2_cases s.1.val.c1 with h | h <;> simp [r, h, hc0, S_ring.e2, A6.e2]
      · rcases zmod2_cases s.1.val.c1 with h | h <;>
          simp [r, h, S_ring.e2, A6.e2, show (1 + 1 : ZMod 2) = 0 from rfl]
      · dsimp only [r]
        have hself : ∀ y : S_ring, y + (s.1 + y) = s.1 := fun y => by
          have hyy : y + y = 0 := S_ring.ext (A6.add_self y.val)
          calc y + (s.1 + y) = s.1 + (y + y) := by abel
            _ = s.1 := by rw [hyy, add_zero]
        exact (hself _).symm
    have hmk1 : ∀ i, mkQ (MulOpposite.op (p.1 i).1 • liftQ1 i) =
        (p.1 i).1.val.c0 • (b1 i).1 := by
      intro i
      obtain ⟨r, hr, hsr⟩ := h_decomp1 (p.1 i)
      conv_lhs => rw [hsr]
      rw [MulOpposite.op_add, add_smul, map_add,
        mkQ.map_smul _ (liftQ1 i), mkQ.map_smul (MulOpposite.op r) (liftQ1 i)]
      have hz := hQ_rad hr (mkQ (liftQ1 i))
      rw [hz, add_zero]
      by_cases h : (p.1 i).1.val.c0 = 0
      · rw [if_pos h, h, MulOpposite.op_zero, zero_smul, zero_smul]
      · have hc : (p.1 i).1.val.c0 = 1 :=
          (zmod2_cases (p.1 i).1.val.c0).resolve_left h
        rw [if_neg h, hc, one_smul, hl1 i]
        exact (b1 i).2
    have hmk2 : ∀ j, mkQ (MulOpposite.op (p.2 j).1 • liftQ2 j) =
        (p.2 j).1.val.c1 • (b2 j).1 := by
      intro j
      obtain ⟨r, hr, hsr⟩ := h_decomp2 (p.2 j)
      conv_lhs => rw [hsr]
      rw [MulOpposite.op_add, add_smul, map_add,
        mkQ.map_smul _ (liftQ2 j), mkQ.map_smul (MulOpposite.op r) (liftQ2 j)]
      have hz := hQ_rad hr (mkQ (liftQ2 j))
      rw [hz, add_zero]
      by_cases h : (p.2 j).1.val.c1 = 0
      · rw [if_pos h, h, MulOpposite.op_zero, zero_smul, zero_smul]
      · have hc : (p.2 j).1.val.c1 = 1 :=
          (zmod2_cases (p.2 j).1.val.c1).resolve_left h
        rw [if_neg h, hc, one_smul, hl2 j]
        exact (b2 j).2
    have hsum : (∑ i : Fin a, (p.1 i).1.val.c0 • (b1 i).1) +
        (∑ j : Fin b, (p.2 j).1.val.c1 • (b2 j).1) = 0 := by
      change mkQ ((∑ i, _) + (∑ j, _)) = 0 at h0
      rwa [map_add, map_sum, map_sum, Finset.sum_congr rfl (fun i _ => hmk1 i),
        Finset.sum_congr rfl (fun j _ => hmk2 j)] at h0
    have hsum1 : (∑ i : Fin a, (p.1 i).1.val.c0 • b1 i) = 0 := by
      have he := congrArg (fun q => MulOpposite.op S_ring.e1 • q) hsum
      have he1_b1 : ∀ i : Fin a, MulOpposite.op S_ring.e1 • ((p.1 i).1.val.c0 • (b1 i).1) =
          (p.1 i).1.val.c0 • (b1 i).1 := by
        intro i
        have hb1 : MulOpposite.op S_ring.e1 • (b1 i).1 = (b1 i).1 := (b1 i).2
        rcases zmod2_cases (p.1 i).1.val.c0 with h | h <;> simp [h, hb1]
      have he1_b2 : ∀ j : Fin b, MulOpposite.op S_ring.e1 • ((p.2 j).1.val.c1 • (b2 j).1) = 0 := by
        intro j
        have hb2 : MulOpposite.op S_ring.e2 • (b2 j).1 = (b2 j).1 := (b2 j).2
        rcases zmod2_cases (p.2 j).1.val.c1 with h | h
        · simp [h]
        · simp only [h, one_smul]
          rw [← hb2, ← mul_smul, ← MulOpposite.op_mul,
            show S_ring.e2 * S_ring.e1 = 0 from rfl, MulOpposite.op_zero, zero_smul]
      rw [smul_add, smul_zero, Finset.smul_sum, Finset.smul_sum,
        Finset.sum_congr rfl (fun i _ => he1_b1 i),
        Finset.sum_congr rfl (fun j _ => he1_b2 j), Finset.sum_const_zero, add_zero] at he
      ext
      simpa [AddSubmonoidClass.coe_finset_sum] using he
    have hsum2 : (∑ j : Fin b, (p.2 j).1.val.c1 • b2 j) = 0 := by
      have he := congrArg (fun q => MulOpposite.op S_ring.e2 • q) hsum
      have he2_b1 : ∀ i : Fin a, MulOpposite.op S_ring.e2 • ((p.1 i).1.val.c0 • (b1 i).1) = 0 := by
        intro i
        have hb1 : MulOpposite.op S_ring.e1 • (b1 i).1 = (b1 i).1 := (b1 i).2
        rcases zmod2_cases (p.1 i).1.val.c0 with h | h
        · simp [h]
        · simp only [h, one_smul]
          rw [← hb1, ← mul_smul, ← MulOpposite.op_mul,
            show S_ring.e1 * S_ring.e2 = 0 from rfl, MulOpposite.op_zero, zero_smul]
      have he2_b2 : ∀ j : Fin b, MulOpposite.op S_ring.e2 • ((p.2 j).1.val.c1 • (b2 j).1) =
          (p.2 j).1.val.c1 • (b2 j).1 := by
        intro j
        have hb2 : MulOpposite.op S_ring.e2 • (b2 j).1 = (b2 j).1 := (b2 j).2
        rcases zmod2_cases (p.2 j).1.val.c1 with h | h <;> simp [h, hb2]
      rw [smul_add, smul_zero, Finset.smul_sum, Finset.smul_sum,
        Finset.sum_congr rfl (fun i _ => he2_b1 i),
        Finset.sum_congr rfl (fun j _ => he2_b2 j), Finset.sum_const_zero, zero_add] at he
      ext
      simpa [AddSubmonoidClass.coe_finset_sum] using he
    have hc0 : ∀ i : Fin a, (p.1 i).1.val.c0 = 0 := fun i =>
      Fintype.linearIndependent_iff.mp b1.linearIndependent (fun k => (p.1 k).1.val.c0) hsum1 i
    have hc1 : ∀ j : Fin b, (p.2 j).1.val.c1 = 0 := fun j =>
      Fintype.linearIndependent_iff.mp b2.linearIndependent (fun k => (p.2 k).1.val.c1) hsum2 j
    have hr1 : ∀ i : Fin a, p.1 i ∈ radMod P1_mod := fun i => proj1_elem_rad (hc0 i)
    have hr2 : ∀ j : Fin b, p.2 j ∈ radMod P2_mod := fun j => proj2_elem_rad (hc1 j)
    choose x1_1 x1_2 x1_3 x1_4 hx1 using hr1
    choose x2_1 x2_2 x2_3 x2_4 hx2 using hr2
    refine ⟨(fun i => x1_1 i, fun j => x2_1 j),
            (fun i => x1_2 i, fun j => x2_2 j),
            (fun i => x1_3 i, fun j => x2_3 j),
            (fun i => x1_4 i, fun j => x2_4 j), ?_⟩
    apply ProjModule.ext
    · intro i; exact hx1 i
    · intro j; exact hx2 j

-- Semisimple S_ring-module S_ss := S_top × S_bot
structure S_ss_type where
  fst : ZMod 2
  snd : ZMod 2

namespace S_ss_type

lemma ext {x y : S_ss_type} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

instance : Zero S_ss_type := ⟨⟨0, 0⟩⟩
instance : Add S_ss_type := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg S_ss_type := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩

@[simp] lemma zero_fst : (0 : S_ss_type).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : S_ss_type).snd = 0 := rfl
@[simp] lemma add_fst (x y : S_ss_type) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : S_ss_type) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : S_ss_type) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : S_ss_type) : (-x).snd = -x.snd := rfl

instance : AddCommGroup S_ss_type where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul S_ringᵐᵒᵖ S_ss_type :=
  ⟨fun r z => ⟨r.unop.val.c0 * z.fst, r.unop.val.c1 * z.snd⟩⟩

@[simp] lemma smul_fst (r : S_ringᵐᵒᵖ) (z : S_ss_type) :
    (r • z).fst = r.unop.val.c0 * z.fst := rfl
@[simp] lemma smul_snd (r : S_ringᵐᵒᵖ) (z : S_ss_type) :
    (r • z).snd = r.unop.val.c1 * z.snd := rfl

instance : Module S_ringᵐᵒᵖ S_ss_type where
  one_smul z := ext (by simp [MulOpposite.unop_one]) (by simp [MulOpposite.unop_one])
  mul_smul r s z := ext
    (by simp [MulOpposite.unop_mul]; ring)
    (by simp [MulOpposite.unop_mul]; ring)
  smul_zero r := ext (by simp) (by simp)
  smul_add r z w := ext (by simp [mul_add]) (by simp [mul_add])
  add_smul r s z := ext (by simp [add_mul]) (by simp [add_mul])
  zero_smul z := ext (by simp) (by simp)

instance : Finite S_ss_type :=
  Finite.of_injective (fun z : S_ss_type => (z.fst, z.snd))
    (fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end S_ss_type

abbrev S_ss : RightMod S_ring :=
  ModuleCat.of S_ringᵐᵒᵖ S_ss_type

lemma S_ss_finite : Finite S_ss := inferInstance

lemma S_ss_kills_rad {V : Type} [AddCommGroup V] [Module S_ringᵐᵒᵖ V]
    (g : ModuleCat.of S_ringᵐᵒᵖ V ⟶ S_ss) {v : V} (hv : v ∈ radMod V) : g v = 0 := by
  rcases hv with ⟨x1, x2, x3, x4, rfl⟩
  simp only [map_add, map_smul]
  apply S_ss_type.ext <;>
    simp [S_ring.dS, S_ring.hS, S_ring.hdS, S_ring.dhS, A6.d, A6.h, A6.hd, A6.dh]

lemma projModule_nonzero_map_S_ss {a b : ℕ} (h : ¬ Subsingleton (ProjModule a b)) :
    ∃ g : ProjModule a b ⟶ S_ss, g ≠ 0 := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push_neg at h0
    apply h
    refine ⟨fun x y => ?_⟩
    apply ProjModule.ext <;> intro i
    · exact Fin.elim0 (h0.1 ▸ i)
    · exact Fin.elim0 (h0.2 ▸ i)
  rcases hab with ha | hb
  · have ha0 : 0 < a := Nat.pos_of_ne_zero ha
    let i0 : Fin a := ⟨0, ha0⟩
    let g : ProjModule a b ⟶ S_ss := ModuleCat.ofHom
      { toFun := fun p => ⟨(p.1 i0).1.val.c0, 0⟩
        map_add' := fun p q => by apply S_ss_type.ext <;> simp
        map_smul' := fun r p => by
          obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
          apply S_ss_type.ext
          · simp only [RingHom.id_apply, S_ss_type.smul_fst, MulOpposite.unop_op,
              ProjModule_smul_fst, prod_smul_fst', Pi.smul_apply, P1_mod.smul_val,
              S_ring.mul_val, A6.mul_c0]
            exact mul_comm _ _
          · simp }
    refine ⟨g, fun hg => ?_⟩
    let x : ProjModule a b :=
      (fun i => if i = i0 then ⟨S_ring.e1, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e1, A6.e1]⟩ else 0, fun _ => 0)
    have hx := congrArg (fun f : ProjModule a b ⟶ S_ss => (f x).fst) hg
    change (x.1 i0).1.val.c0 = 0 at hx
    simp [x, S_ring.e1, A6.e1] at hx
  · have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    let j0 : Fin b := ⟨0, hb0⟩
    let g : ProjModule a b ⟶ S_ss := ModuleCat.ofHom
      { toFun := fun p => ⟨0, (p.2 j0).1.val.c1⟩
        map_add' := fun p q => by apply S_ss_type.ext <;> simp
        map_smul' := fun r p => by
          obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
          apply S_ss_type.ext
          · simp
          · simp only [RingHom.id_apply, S_ss_type.smul_snd, MulOpposite.unop_op,
              ProjModule_smul_snd, prod_smul_snd', Pi.smul_apply, P2_mod.smul_val,
              S_ring.mul_val, A6.mul_c1]
            exact mul_comm _ _ }
    refine ⟨g, fun hg => ?_⟩
    let x : ProjModule a b :=
      (fun _ => 0, fun j => if j = j0 then ⟨S_ring.e2, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e2, A6.e2]⟩ else 0)
    have hx := congrArg (fun f : ProjModule a b ⟶ S_ss => (f x).snd) hg
    change (x.2 j0).1.val.c1 = 0 at hx
    simp [x, S_ring.e2, A6.e2] at hx

lemma projModule_nonzero_t_smul {a b : ℕ} (h : ¬ Subsingleton (ProjModule a b)) :
    ∃ x : ProjModule a b, K2.t • x ≠ 0 := by
  have ht : algebraMap K2 S_ring K2.t = S_ring.hdS + S_ring.dhS := by
    apply S_ring.ext; apply A6.ext <;> simp [K2.t, S_ring.hdS, S_ring.dhS, A6.hd, A6.dh]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push_neg at h0
    apply h
    refine ⟨fun x y => ?_⟩
    apply ProjModule.ext <;> intro i
    · exact Fin.elim0 (h0.1 ▸ i)
    · exact Fin.elim0 (h0.2 ▸ i)
  rcases hab with ha | hb
  · have ha0 : 0 < a := Nat.pos_of_ne_zero ha
    let i0 : Fin a := ⟨0, ha0⟩
    let x : ProjModule a b :=
      (fun i => if i = i0 then ⟨S_ring.e1, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e1, A6.e1]⟩ else 0, fun _ => 0)
    refine ⟨x, fun hx => ?_⟩
    have h4 : ((MulOpposite.op (algebraMap K2 S_ring K2.t) • x).1 i0).1.val.c4 =
        ((0 : ProjModule a b).1 i0).1.val.c4 :=
      congrArg (fun p => (p.1 i0).1.val.c4) hx
    rw [ht] at h4
    change ((MulOpposite.op (S_ring.hdS + S_ring.dhS) • x).1 i0).1.val.c4 = 0 at h4
    have hxi : (x.1 i0).1 = S_ring.e1 := congrArg Subtype.val (if_pos rfl)
    change ((x.1 i0).1 * (S_ring.hdS + S_ring.dhS)).val.c4 = 0 at h4
    rw [hxi] at h4
    exact absurd h4 (by decide)
  · have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    let j0 : Fin b := ⟨0, hb0⟩
    let x : ProjModule a b :=
      (fun _ => 0, fun j => if j = j0 then ⟨S_ring.e2, by apply S_ring.ext; apply A6.ext <;> simp [S_ring.e2, A6.e2]⟩ else 0)
    refine ⟨x, fun hx => ?_⟩
    have h5 : ((MulOpposite.op (algebraMap K2 S_ring K2.t) • x).2 j0).1.val.c5 =
        ((0 : ProjModule a b).2 j0).1.val.c5 :=
      congrArg (fun p => (p.2 j0).1.val.c5) hx
    rw [ht] at h5
    change ((MulOpposite.op (S_ring.hdS + S_ring.dhS) • x).2 j0).1.val.c5 = 0 at h5
    have hxj : (x.2 j0).1 = S_ring.e2 := congrArg Subtype.val (if_pos rfl)
    change ((x.2 j0).1 * (S_ring.hdS + S_ring.dhS)).val.c5 = 0 at h5
    rw [hxj] at h5
    exact absurd h5 (by decide)

-- Property P characterizing thick subcategory generated by S_ring
noncomputable def perfectFinExtProp :
    ObjectProperty (DerivedCategory (RightMod S_ring)) :=
  letI := HasDerivedCategory.standard (RightMod S_ring)
  fun V =>
    (∃ a b : ℤ,
      (∀ n < a, IsZero ((DerivedCategory.homologyFunctor (RightMod S_ring) n).obj V)) ∧
      (∀ n > b, IsZero ((DerivedCategory.homologyFunctor (RightMod S_ring) n).obj V))) ∧
    (∀ n : ℤ, Finite ((DerivedCategory.homologyFunctor (RightMod S_ring) n).obj V)) ∧
    (∃ B : ℤ, ∀ (M : RightMod S_ring), Finite M → ∀ n : ℤ, B < n →
      ∀ (f : V ⟶ ((DerivedCategory.singleFunctor (RightMod S_ring) 0).obj M)⟦n⟧), f = 0)

lemma finite_homology_retract {A B : RightMod S_ring} (i : A ⟶ B) (p : B ⟶ A)
    (hip : i ≫ p = 𝟙 A) [Finite B] : Finite A := by
  have hinj : Function.Injective i := by
    intro x y h
    have := congrArg p h
    have hx := congrArg (fun f => f x) hip
    have hy := congrArg (fun f => f y) hip
    dsimp at hx hy
    rwa [hx, hy] at this
  exact Finite.of_injective i hinj

lemma finite_of_exact_moduleCat {A B C : RightMod S_ring} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) [Finite A] [Finite C] :
    Finite B := by
  rw [ShortComplex.moduleCat_exact_iff] at hex
  let imG := Set.range g
  haveI : Finite imG := inferInstance
  haveI : Finite A := inferInstance
  let mapF : A × imG → B := fun p => f p.1 + Classical.choose p.2.2
  have hsurj : Function.Surjective mapF := by
    intro b
    have hgb : g b ∈ imG := ⟨b, rfl⟩
    let b0 := Classical.choose hgb
    have hb0 : g b0 = g b := Classical.choose_spec hgb
    have hdiff : g (b - b0) = 0 := by simp [map_sub, hb0]
    obtain ⟨a, ha⟩ := hex (b - b0) hdiff
    refine ⟨(a, ⟨g b, hgb⟩), ?_⟩
    dsimp [mapF]
    change f a + b0 = b
    rw [show f a = (ShortComplex.mk f g hfg).f a from rfl, ha]
    abel
  exact Finite.of_surjective mapF hsurj

lemma perfectFinExtProp_closedIso :
    letI := HasDerivedCategory.standard (RightMod S_ring)
    perfectFinExtProp.IsClosedUnderIsomorphisms := by
  letI := HasDerivedCategory.standard (RightMod S_ring)
  refine ⟨fun {V W} e hV => ?_⟩
  rcases hV with ⟨⟨a, b, ha, hb⟩, hfin, ⟨B, hB⟩⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ?_, ⟨B, ?_⟩⟩
  · intro n hn
    exact IsZero.of_iso (ha n hn) ((DerivedCategory.homologyFunctor _ n).mapIso e.symm)
  · intro n hn
    exact IsZero.of_iso (hb n hn) ((DerivedCategory.homologyFunctor _ n).mapIso e.symm)
  · intro n
    have hfinV := hfin n
    have eH := (DerivedCategory.homologyFunctor _ n).mapIso e.symm
    exact finite_homology_retract eH.hom eH.inv eH.hom_inv_id
  · intro M hM n hn f
    rw [← Category.id_comp f, ← e.inv_hom_id, Category.assoc, hB M hM n hn (e.hom ≫ f),
      Limits.comp_zero]

lemma perfectFinExtProp_retract :
    letI := HasDerivedCategory.standard (RightMod S_ring)
    perfectFinExtProp.IsStableUnderRetracts := by
  letI := HasDerivedCategory.standard (RightMod S_ring)
  refine ⟨fun {V W} r hW => ?_⟩
  rcases hW with ⟨⟨a, b, ha, hb⟩, hfin, ⟨B, hB⟩⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ?_, ⟨B, ?_⟩⟩
  · intro n hn
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    have hip : (DerivedCategory.homologyFunctor _ n).map r.i ≫
        (DerivedCategory.homologyFunctor _ n).map r.r = 𝟙 _ := by
      rw [← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
    have hi0 : (DerivedCategory.homologyFunctor _ n).map r.i = 0 :=
      (ha n hn).eq_of_tgt ((DerivedCategory.homologyFunctor _ n).map r.i) 0
    rw [← hip, hi0, Limits.zero_comp]
  · intro n hn
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    have hip : (DerivedCategory.homologyFunctor _ n).map r.i ≫
        (DerivedCategory.homologyFunctor _ n).map r.r = 𝟙 _ := by
      rw [← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
    have hi0 : (DerivedCategory.homologyFunctor _ n).map r.i = 0 :=
      (hb n hn).eq_of_tgt ((DerivedCategory.homologyFunctor _ n).map r.i) 0
    rw [← hip, hi0, Limits.zero_comp]
  · intro n
    haveI := hfin n
    exact finite_homology_retract ((DerivedCategory.homologyFunctor _ n).map r.i)
      ((DerivedCategory.homologyFunctor _ n).map r.r)
      (by rw [← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id])
  · intro M hM n hn f
    rw [← Category.id_comp f, ← r.retract, Category.assoc, hB M hM n hn (r.r ≫ f),
      Limits.comp_zero]

lemma perfectFinExtProp_triangulated :
    perfectFinExtProp.IsTriangulated := by
  let zMod : RightMod S_ring := ModuleCat.of S_ringᵐᵒᵖ PUnit
  let zC : CochainComplex (RightMod S_ring) ℤ :=
    (HomologicalComplex.single (RightMod S_ring) (.up ℤ) 0).obj zMod
  have hzC : IsZero zC :=
    (HomologicalComplex.single (RightMod S_ring) (.up ℤ) 0).map_isZero
      (ModuleCat.isZero_of_subsingleton zMod)
  have hzD : IsZero (DerivedCategory.Q.obj zC) :=
    DerivedCategory.Q.map_isZero hzC
  refine
    { exists_zero := ⟨DerivedCategory.Q.obj zC, hzD,
        ⟨⟨0, 0, fun n _ => (DerivedCategory.homologyFunctor _ n).map_isZero hzD,
          fun n _ => (DerivedCategory.homologyFunctor _ n).map_isZero hzD⟩,
          fun n => by
            have hz := (DerivedCategory.homologyFunctor _ n).map_isZero hzD
            exact @Finite.of_subsingleton _ (ModuleCat.subsingleton_of_isZero hz),
          ⟨0, fun M _ n _ f => hzD.eq_of_src f 0⟩⟩⟩
      isStableUnderShiftBy := fun k => ⟨fun V hV => by
        change perfectFinExtProp (V⟦k⟧)
        rcases hV with ⟨⟨a, b, ha, hb⟩, hfin, ⟨B, hB⟩⟩
        have hIso : ∀ n : ℤ,
            (DerivedCategory.homologyFunctor (RightMod S_ring) n).obj (V⟦k⟧) ≅
              (DerivedCategory.homologyFunctor (RightMod S_ring) (k + n)).obj V := by
          intro n
          exact ((DerivedCategory.homologyFunctor (RightMod S_ring) 0).shiftIso k n (k + n) rfl).app V
        refine ⟨⟨a - k, b - k, ?_, ?_⟩, ?_, ⟨B + k, ?_⟩⟩
        · intro n hn
          exact IsZero.of_iso (ha (k + n) (by lia)) (hIso n)
        · intro n hn
          exact IsZero.of_iso (hb (k + n) (by lia)) (hIso n)
        · intro n
          haveI := hfin (k + n)
          exact finite_homology_retract (hIso n).hom (hIso n).inv (hIso n).hom_inv_id
        · intro M hM n hn f
          let S0M := (DerivedCategory.singleFunctor (RightMod S_ring) 0).obj M
          let e1 := (CategoryTheory.shiftEquiv (DerivedCategory (RightMod S_ring)) k).unitIso.app V
          let e2 := (CategoryTheory.shiftFunctorAdd (DerivedCategory (RightMod S_ring)) n (-k)).inv.app S0M
          let g : V ⟶ S0M⟦n + (-k)⟧ :=
            e1.hom ≫ (CategoryTheory.shiftFunctor (DerivedCategory (RightMod S_ring)) (-k)).map f ≫ e2
          have hg0 : g = 0 := hB M hM (n + (-k)) (by lia) g
          have hf_sh : (CategoryTheory.shiftFunctor (DerivedCategory (RightMod S_ring)) (-k)).map f =
              (CategoryTheory.shiftFunctor (DerivedCategory (RightMod S_ring)) (-k)).map 0 := by
            rw [Functor.map_zero]
            have h1 : (CategoryTheory.shiftFunctor (DerivedCategory (RightMod S_ring)) (-k)).map f ≫ e2 = 0 :=
              (cancel_epi e1.hom).mp (hg0.trans Limits.comp_zero.symm)
            exact (cancel_mono e2).mp (h1.trans Limits.zero_comp.symm)
          exact (CategoryTheory.shiftFunctor (DerivedCategory (RightMod S_ring)) (-k)).map_injective hf_sh⟩
      ext₂' := fun T hT h1 h3 => ObjectProperty.le_isoClosure _ _ (by
        rcases h1 with ⟨⟨a1, b1, ha1, hb1⟩, hfin1, ⟨B1, hB1⟩⟩
        rcases h3 with ⟨⟨a3, b3, ha3, hb3⟩, hfin3, ⟨B3, hB3⟩⟩
        refine ⟨⟨min a1 a3, max b1 b3, ?_, ?_⟩, ?_, ⟨max B1 B3, ?_⟩⟩
        · intro n hn
          have hex := DerivedCategory.HomologySequence.exact₂ T hT n
          rw [ShortComplex.moduleCat_exact_iff] at hex
          have hz1 := ha1 n (by lia)
          have hz3 := ha3 n (by lia)
          refine (IsZero.iff_id_eq_zero _).mpr ?_
          ext x
          have hx0 : ((DerivedCategory.homologyFunctor _ n).map T.mor₂) x = 0 :=
            @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz3) _ 0
          obtain ⟨y, hy⟩ := hex x hx0
          have hy0 : y = 0 :=
            @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz1) y 0
          simpa [hy0] using hy.symm
        · intro n hn
          have hex := DerivedCategory.HomologySequence.exact₂ T hT n
          rw [ShortComplex.moduleCat_exact_iff] at hex
          have hz1 := hb1 n (by lia)
          have hz3 := hb3 n (by lia)
          refine (IsZero.iff_id_eq_zero _).mpr ?_
          ext x
          have hx0 : ((DerivedCategory.homologyFunctor _ n).map T.mor₂) x = 0 :=
            @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz3) _ 0
          obtain ⟨y, hy⟩ := hex x hx0
          have hy0 : y = 0 :=
            @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz1) y 0
          simpa [hy0] using hy.symm
        · intro n
          haveI := hfin1 n
          haveI := hfin3 n
          have hex := DerivedCategory.HomologySequence.exact₂ T hT n
          exact finite_of_exact_moduleCat _ _ _ hex
        · intro M hM n hn f
          have hf1 : T.mor₁ ≫ f = 0 := hB1 M hM n (by lia) (T.mor₁ ≫ f)
          obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₂ T hT f hf1
          have hg0 : g = 0 := hB3 M hM n (by lia) g
          rw [hg, hg0, Limits.comp_zero]) }

lemma perfectFinExtProp_regular :
    perfectFinExtProp ((DerivedCategory.singleFunctor (RightMod S_ring) 0).obj
      (ModuleCat.of S_ringᵐᵒᵖ S_ring)) := by
  let S_mod := ModuleCat.of S_ringᵐᵒᵖ S_ring
  let singleS : CochainComplex (RightMod S_ring) ℤ :=
    (HomologicalComplex.single (RightMod S_ring) (.up ℤ) 0).obj S_mod
  have eReg : DerivedCategory.Q.obj singleS ≅
      (DerivedCategory.singleFunctor (RightMod S_ring) 0).obj S_mod :=
    Iso.refl _
  have hS_proj : CategoryTheory.Projective S_mod := by
    let eLin : S_ringᵐᵒᵖ ≃ₗ[S_ringᵐᵒᵖ] S_ring :=
      { toFun := MulOpposite.unop
        invFun := MulOpposite.op
        left_inv := MulOpposite.op_unop
        right_inv := MulOpposite.unop_op
        map_add' := MulOpposite.unop_add
        map_smul' := fun r x => by simp [MulOpposite.unop_mul] }
    let b : Module.Basis Unit S_ringᵐᵒᵖ S_mod :=
      (Module.Basis.singleton Unit S_ringᵐᵒᵖ).map eLin
    exact ModuleCat.projective_of_free b
  haveI : singleS.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 S_mod i (by lia)
  haveI : ∀ i : ℤ, CategoryTheory.Projective (singleS.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S_mod).symm hS_proj
    · exact IsZero.projective (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 S_mod i hi)
  haveI hKProj : CochainComplex.IsKProjective singleS :=
    CochainComplex.isKProjective_of_projective singleS 0
  refine ⟨⟨0, 0, ?_, ?_⟩, ?_, ⟨0, ?_⟩⟩
  · intro n hn
    exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 S_mod n (by lia))
      ((DerivedCategory.homologyFunctorFactors (RightMod S_ring) n).app singleS)
  · intro n hn
    exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 S_mod n (by lia))
      ((DerivedCategory.homologyFunctorFactors (RightMod S_ring) n).app singleS)
  · intro n
    haveI : Finite S_mod := S_ring_finite
    by_cases hn : n = 0
    · subst hn
      have e : (DerivedCategory.homologyFunctor (RightMod S_ring) 0).obj (DerivedCategory.Q.obj singleS) ≅ S_mod :=
        (DerivedCategory.homologyFunctorFactors (RightMod S_ring) 0).app singleS ≪≫
          HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 S_mod
      exact finite_homology_retract e.hom e.inv e.hom_inv_id
    · have hz : IsZero ((DerivedCategory.homologyFunctor (RightMod S_ring) n).obj (DerivedCategory.Q.obj singleS)) :=
        IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 S_mod n hn)
          ((DerivedCategory.homologyFunctorFactors (RightMod S_ring) n).app singleS)
      exact @Finite.of_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)
  · intro M _ n hn f
    let singleM := (HomologicalComplex.single (RightMod S_ring) (.up ℤ) 0).obj M
    let eSh := (DerivedCategory.Q.commShiftIso n).symm.app singleM
    let hf' : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj singleS) ⟶
        DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (singleM⟦n⟧)) :=
      f ≫ eSh.hom
    obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective singleS
      ((HomotopyCategory.quotient _ _).obj (singleM⟦n⟧))).surjective hf'
    obtain ⟨g_cc, rfl⟩ := (HomotopyCategory.quotient (RightMod S_ring) (.up ℤ)).map_surjective g
    have hg0 : g_cc = 0 := by
      refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      by_cases hi : i = 0
      · subst hi
        have hz : IsZero ((singleM⟦n⟧).X 0) :=
          HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M (0 + n) (by lia)
        exact hz.eq_of_tgt _ 0
      · have hz : IsZero (singleS.X i) :=
          HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 S_mod i hi
        exact hz.eq_of_src _ 0
    rw [hg0, Functor.map_zero, Functor.map_zero] at hg
    have hfg : f ≫ eSh.hom = 0 := hg.symm
    exact (cancel_mono eSh.hom).mp (hfg.trans Limits.zero_comp.symm)

lemma exact_homology_deg_zero {X1 : CochainComplex (RightMod S_ring) ℤ} (m : ℤ)
    (c : X1.cycles m) (h : X1.homologyπ m c = 0) :
    (X1.iCycles m c : X1.X m) ∈ LinearMap.range (X1.d (m - 1) m).hom := by
  have h1 : (X1.sc m).homologyι (X1.homologyπ m c) = 0 := by
    rw [h]
    exact ((X1.sc m).homologyι).hom.map_zero
  have h2 : (X1.sc m).homologyι (X1.homologyπ m c) =
      (X1.sc m).pOpcycles ((X1.iCycles m) c) :=
    congrArg (fun f => f c) (X1.sc m).homology_π_ι
  have h3 : (X1.sc m).pOpcycles ((X1.iCycles m) c) = 0 := by rw [← h2]; exact h1
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_pOpcycles_eq_zero_iff (X1.sc m) _).mp h3
  have hprev : (ComplexShape.up ℤ).prev m = m - 1 := by simp
  refine ⟨(X1.XIsoOfEq hprev).hom y, ?_⟩
  change ((X1.XIsoOfEq hprev).hom ≫ X1.d (m - 1) m) y = _
  rw [HomologicalComplex.XIsoOfEq_hom_comp_d]
  exact hy

lemma pOpcycles_eq_zero_of_mem_range_d {X1 : CochainComplex (RightMod S_ring) ℤ} (m : ℤ)
    {x : X1.X m} (hx : x ∈ LinearMap.range (X1.d (m - 1) m).hom) :
    (X1.sc m).pOpcycles x = 0 := by
  apply (ShortComplex.moduleCat_pOpcycles_eq_zero_iff (X1.sc m) x).mpr
  rcases hx with ⟨y, rfl⟩
  have hprev : m - 1 = (ComplexShape.up ℤ).prev m := by simp
  refine ⟨(X1.XIsoOfEq hprev).hom y, ?_⟩
  change ((X1.XIsoOfEq hprev).hom ≫ X1.d ((ComplexShape.up ℤ).prev m) m) y = _
  rw [HomologicalComplex.XIsoOfEq_hom_comp_d]

lemma homologyπ_iCycles_eq {K : CochainComplex (RightMod S_ring) ℤ} (m : ℤ)
    (c1 c2 : K.cycles m) (heq : K.iCycles m c1 = K.iCycles m c2) : c1 = c2 :=
  (ModuleCat.mono_iff_injective (K.iCycles m)).mp inferInstance heq

end OMA.P_mo_230079

/-! Section G11 -/

namespace OMA.P_mo_230079

lemma cyc_lift {P : CochainComplex (RightMod S_ring) ℤ} (n : ℤ) (y : P.X n)
    (hy : P.d n (n + 1) y = 0) : ∃ c : P.cycles n, P.iCycles n c = y := by
  have hy_sc : (P.sc n).g y = 0 := by
    change P.d n ((ComplexShape.up ℤ).next n) y = 0
    rw [show (ComplexShape.up ℤ).next n = n + 1 by simp]
    exact hy
  exact ⟨(P.sc n).moduleCatCyclesIso.inv ⟨y, hy_sc⟩,
    congrArg (fun f => f ⟨y, hy_sc⟩) ((P.sc n).moduleCatCyclesIso_inv_iCycles)⟩

lemma pi_zero_of_range {P : CochainComplex (RightMod S_ring) ℤ} (n : ℤ) (c : P.cycles n)
    (h : (P.iCycles n c : P.X n) ∈ LinearMap.range (P.d (n - 1) n).hom) :
    P.homologyπ n c = 0 := by
  have h_pop := pOpcycles_eq_zero_of_mem_range_d n h
  have h_iota : (P.sc n).homologyι (P.homologyπ n c) = 0 :=
    (congrArg (fun f => f c) (P.sc n).homology_π_ι).trans h_pop
  exact (ModuleCat.mono_iff_injective (P.sc n).homologyι).mp inferInstance
    (h_iota.trans (map_zero _).symm)

lemma pi_nat {P Y : CochainComplex (RightMod S_ring) ℤ} (f : P ⟶ Y) (n : ℤ) (c : P.cycles n) :
    HomologicalComplex.homologyMap f n (P.homologyπ n c) =
      Y.homologyπ n (HomologicalComplex.cyclesMap f n c) :=
  congrArg (fun g => g c) (HomologicalComplex.homologyπ_naturality f n)

lemma cyc_nat {P Y : CochainComplex (RightMod S_ring) ℤ} (f : P ⟶ Y) (n : ℤ) (c : P.cycles n) :
    Y.iCycles n (HomologicalComplex.cyclesMap f n c) = f.f n (P.iCycles n c) :=
  congrArg (fun g => g c) (HomologicalComplex.cyclesMap_i f n)

lemma qis_of {P Y : CochainComplex (RightMod S_ring) ℤ} (f : P ⟶ Y)
    (hi : ∀ m n : ℤ, m + 1 = n → ∀ y : P.X n, P.d n (n + 1) y = 0 →
      f.f n y ∈ LinearMap.range (Y.d m n).hom → y ∈ LinearMap.range (P.d m n).hom)
    (hs : ∀ m n : ℤ, m + 1 = n → ∀ x : Y.X n, Y.d n (n + 1) x = 0 →
      ∃ y, P.d n (n + 1) y = 0 ∧ f.f n y - x ∈ LinearMap.range (Y.d m n).hom) :
    QuasiIso f := by
  rw [_root_.quasiIso_iff]
  intro n
  have hbij : Function.Bijective (HomologicalComplex.homologyMap f n) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance h
      have hh' := (pi_nat f n c).symm.trans hh
      have hmem := exact_homology_deg_zero n _ hh'
      rw [cyc_nat] at hmem
      apply pi_zero_of_range
      exact hi (n - 1) n (by lia) _ (congrArg (fun g => g c) (P.iCycles_d n (n + 1))) hmem
    · intro h
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (Y.homologyπ n)).mp inferInstance h
      obtain ⟨y, hy, hr⟩ := hs (n - 1) n (by lia) (Y.iCycles n c)
        (congrArg (fun g => g c) (Y.iCycles_d n (n + 1)))
      obtain ⟨c', hc'⟩ := cyc_lift n y hy
      refine ⟨P.homologyπ n c', (pi_nat f n c').trans ?_⟩
      rw [← sub_eq_zero, ← map_sub]
      apply pi_zero_of_range
      rw [map_sub, cyc_nat, hc']
      exact hr
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

lemma neg_zero_of {P : CochainComplex (RightMod S_ring) ℤ} [P.IsKProjective]
    (hmin : ∀ (m n : ℤ) (p : P.X m), P.d m n p ∈ radMod (P.X n))
    (hs : ∀ n, ¬ Subsingleton (P.X n) → ∃ g : P.X n ⟶ S_ss, g ≠ 0)
    {B : ℤ} (hB : ∀ n : ℤ, B < n → ∀ f : DerivedCategory.Q.obj P ⟶
      ((DerivedCategory.singleFunctor (RightMod S_ring) 0).obj S_ss)⟦n⟧, f = 0)
    (n : ℤ) (hn : B < n) : Subsingleton (P.X (-n)) := by
  by_contra hns
  obtain ⟨g0, hg0⟩ := hs (-n) hns
  let T : CochainComplex (RightMod S_ring) ℤ :=
    (HomologicalComplex.single (RightMod S_ring) (.up ℤ) (-n)).obj S_ss
  let g : P ⟶ T := HomologicalComplex.mkHomToSingle g0
    (fun i _ => modHom_ext fun p => S_ss_kills_rad g0 (hmin i (-n) p))
  have hgf : g.f (-n) = g0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) (-n) S_ss).inv :=
    HomologicalComplex.mkHomToSingle_f _ _
  have hQ : DerivedCategory.Q.map g = 0 := by
    let i1 := (DerivedCategory.singleFunctorIsoCompQ (RightMod S_ring) (-n)).symm.app S_ss
    let i2 := ((DerivedCategory.singleFunctors (RightMod S_ring)).shiftIso n (-n) 0
      (by lia)).symm.app S_ss
    have h0 := hB n hn (DerivedCategory.Q.map g ≫ i1.hom ≫ i2.hom)
    exact (cancel_mono (i1.hom ≫ i2.hom)).mp (h0.trans Limits.zero_comp.symm)
  have hh : Nonempty (Homotopy g 0) := by
    rw [← HomotopyCategory.quotient_map_eq_zero_iff]
    apply (CochainComplex.IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient _ _).obj T)).injective
    rw [Functor.map_zero]
    exact hQ
  obtain ⟨ht⟩ := hh
  have hcomm := ht.comm (-n)
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-n) (-n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-n - 1) (-n) by simp),
    HomologicalComplex.single_obj_d, Limits.comp_zero, add_zero,
    HomologicalComplex.zero_f, add_zero, hgf] at hcomm
  apply hg0
  have e : g0 = P.d (-n) (-n + 1) ≫ ht.hom (-n + 1) (-n) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) (-n) S_ss).hom := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e]
  let u : ModuleCat.of S_ringᵐᵒᵖ (P.X (-n + 1)) ⟶ S_ss := ht.hom (-n + 1) (-n) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) (-n) S_ss).hom
  exact modHom_ext fun p => S_ss_kills_rad u (hmin (-n) (-n + 1) p)

lemma t_map {M N : RightMod S_ring} (f : M ⟶ N) (x : M) : f (K2.t • x) = K2.t • f x :=
  map_smul (ConcreteCategory.hom f) (MulOpposite.op (algebraMap K2 S_ring K2.t)) x

lemma no_min {P Y : CochainComplex (RightMod S_ring) ℤ} (f : P ⟶ Y) (hf : QuasiIso f)
    (hmin : ∀ (m n : ℤ) (p : P.X m), P.d m n p ∈ radMod (P.X n))
    (htt : ∀ n, ¬ Subsingleton (P.X n) → ∃ x : P.X n, K2.t • x ≠ 0)
    (hY : ∀ n (y : Y.X n), K2.t • y = 0)
    {B : ℤ} (hneg : ∀ n, B < n → Subsingleton (P.X (-n))) :
    IsZero (DerivedCategory.Q.obj Y) := by
  by_cases h_all : ∀ n, Subsingleton (P.X n)
  · have h_zero : IsZero P := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      refine HomologicalComplex.Hom.ext (funext fun n => modHom_ext fun x => ?_)
      exact @Subsingleton.elim _ (h_all n) _ _
    have h1 : IsZero (DerivedCategory.Q.obj P) := DerivedCategory.Q.map_isZero h_zero
    haveI : IsIso (DerivedCategory.Q.map f) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) f hf
    exact IsZero.of_iso h1 (asIso (DerivedCategory.Q.map f)).symm
  · exfalso
    obtain ⟨n1, hn1⟩ := not_forall.mp h_all
    obtain ⟨n0, hn0, hlb⟩ := Int.exists_least_of_bdd (P := fun n => ¬ Subsingleton (P.X n))
      ⟨-B, fun z hz => by
        by_contra hlt
        apply hz
        have := hneg (-z) (by lia)
        rwa [neg_neg] at this⟩ ⟨n1, hn1⟩
    have hprev : Subsingleton (P.X (n0 - 1)) := by
      by_contra h
      have := hlb _ h
      lia
    obtain ⟨x0, hx0⟩ := htt n0 hn0
    obtain ⟨c, hc⟩ := cyc_lift n0 (K2.t • x0)
      ((t_map _ _).trans (K2_t_smul_radMod (hmin n0 (n0 + 1) x0)))
    have hz : HomologicalComplex.cyclesMap f n0 c = 0 := by
      apply homologyπ_iCycles_eq n0
      rw [map_zero, cyc_nat, hc, t_map, hY]
    haveI : IsIso (HomologicalComplex.homologyMap f n0) :=
      (quasiIsoAt_iff_isIso_homologyMap f n0).mp (hf.quasiIsoAt n0)
    have hinj := (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap f n0)).mp
      inferInstance
    have hp : P.homologyπ n0 c = 0 := hinj (by rw [pi_nat, hz, map_zero, map_zero])
    have hmem := exact_homology_deg_zero n0 c hp
    rw [hc] at hmem
    obtain ⟨z, hz'⟩ := hmem
    apply hx0
    rw [← hz', Subsingleton.elim z 0, map_zero]

end OMA.P_mo_230079

/-! Section G10 -/

namespace OMA.P_mo_230079

structure RN (X1 : CochainComplex (RightMod S_ring) ℤ) (n : ℤ) where
  a : ℕ
  c : ℕ
  q : ProjModule a c ⟶ X1.X n
  K : Submodule S_ringᵐᵒᵖ (ProjModule a c)
  hK_q : ∀ z ∈ K, ∀ m : ℤ, m + 1 = n → q z ∈ LinearMap.range (X1.d m n).hom
  hK_rad : K ≤ radMod (ProjModule a c)

structure RLink {X1 : CochainComplex (RightMod S_ring) ℤ} {n : ℤ}
    (cur : RN X1 n) (prev : RN X1 (n + 1)) where
  d : ProjModule cur.a cur.c ⟶ ProjModule prev.a prev.c
  hd_range : ∀ p, d p ∈ prev.K
  hd_surj : ∀ z ∈ prev.K, ∃ p, d p = z
  h_comm : d ≫ prev.q = cur.q ≫ X1.d n (n + 1)
  h_ker : ∀ m : ℤ, m + 1 = n → ∀ p, p ∈ cur.K ↔
    d p = 0 ∧ cur.q p ∈ LinearMap.range (X1.d m n).hom
  h_cov : ∀ m : ℤ, m + 1 = n → ∀ x : X1.X n, X1.d n (n + 1) x = 0 →
    ∃ p, d p = 0 ∧ cur.q p - x ∈ LinearMap.range (X1.d m n).hom

structure RExt (X1 : CochainComplex (RightMod S_ring) ℤ) (n : ℤ) (prev : RN X1 (n + 1)) where
  cur : RN X1 n
  lk : RLink cur prev

def rZero (X1 : CochainComplex (RightMod S_ring) ℤ) (n : ℤ) : RN X1 n where
  a := 0
  c := 0
  q := 0
  K := ⊥
  hK_q := fun z hz m _ => by
    rw [Submodule.mem_bot] at hz
    subst hz
    exact ⟨0, by simp⟩
  hK_rad := fun z hz => by
    rw [Submodule.mem_bot] at hz
    subst hz
    exact (radMod _).zero_mem

lemma step_core {A B : RightMod S_ring} {a c : ℕ} (q0 : ProjModule a c ⟶ A)
    (K0 : Submodule S_ringᵐᵒᵖ (ProjModule a c)) (d : B ⟶ A) (I : Submodule S_ringᵐᵒᵖ B)
    (hI : ∀ x ∈ I, d x = 0) (hq : ∀ z ∈ K0, ∃ x, d x = q0 z)
    {ι : Type} [Finite ι] (t : ι → B) (ht : ∀ i, d (t i) = 0)
    (htI : ∀ x, d x = 0 → ∃ i, x - t i ∈ I) :
    ∃ (a' c' : ℕ) (d' : ProjModule a' c' ⟶ ProjModule a c) (q' : ProjModule a' c' ⟶ B)
      (K' : Submodule S_ringᵐᵒᵖ (ProjModule a' c')), K' ≤ radMod (ProjModule a' c') ∧
      (∀ p, d' p ∈ K0) ∧ (∀ z ∈ K0, ∃ p, d' p = z) ∧ (d' ≫ q0 = q' ≫ d) ∧
      (∀ p, p ∈ K' ↔ d' p = 0 ∧ q' p ∈ I) ∧
      (∀ x, d x = 0 → ∃ p, d' p = 0 ∧ q' p - x ∈ I) := by
  let M : Submodule S_ringᵐᵒᵖ (ProjModule a c × B) :=
    { carrier := { p | p.1 ∈ K0 ∧ q0 p.1 = d p.2 }
      zero_mem' := ⟨K0.zero_mem, (map_zero (ConcreteCategory.hom q0)).trans
        (map_zero (ConcreteCategory.hom d)).symm⟩
      add_mem' := fun {x y} hx hy => ⟨K0.add_mem hx.1 hy.1,
        (map_add (ConcreteCategory.hom q0) x.1 y.1).trans ((congrArg₂ (· + ·) hx.2 hy.2).trans
          (map_add (ConcreteCategory.hom d) x.2 y.2).symm)⟩
      smul_mem' := fun r x hx => ⟨K0.smul_mem r hx.1,
        (map_smul (ConcreteCategory.hom q0) r x.1).trans ((congrArg (r • ·) hx.2).trans
          (map_smul (ConcreteCategory.hom d) r x.2).symm)⟩ }
  let N : Submodule S_ringᵐᵒᵖ M :=
    { carrier := { p | p.1.1 = 0 ∧ p.1.2 ∈ I }
      zero_mem' := ⟨rfl, I.zero_mem⟩
      add_mem' := fun {x y} hx hy => ⟨(congrArg₂ (· + ·) hx.1 hy.1).trans (add_zero _),
        I.add_mem hx.2 hy.2⟩
      smul_mem' := fun r x hx => ⟨(congrArg (r • ·) hx.1).trans (smul_zero _),
        I.smul_mem r hx.2⟩ }
  have hNmem : ∀ x : M, x ∈ N ↔ x.1.1 = 0 ∧ x.1.2 ∈ I := fun _ => Iff.rfl
  choose! xz hxz using hq
  haveI : Finite (ProjModule a c) := projModule_finite a c
  haveI : Finite (M ⧸ N) := by
    let f : K0 × ι → M ⧸ N := fun p => N.mkQ ⟨(p.1.1, xz p.1.1 + t p.2), p.1.2, by
      change q0 p.1.1 = d (xz p.1.1 + t p.2)
      rw [map_add, ht, add_zero, hxz _ p.1.2]⟩
    refine Finite.of_surjective f fun w => ?_
    obtain ⟨⟨⟨z, x⟩, hz, hx⟩, rfl⟩ := N.mkQ_surjective w
    change q0 z = d x at hx
    obtain ⟨i, hi⟩ := htI (x - xz z) (by rw [map_sub, hxz z hz, hx, sub_self])
    refine ⟨(⟨z, hz⟩, i), ?_⟩
    refine ((Submodule.Quotient.eq N).mpr ?_).symm
    refine (hNmem _).mpr ⟨sub_self z, ?_⟩
    change x - (xz z + t i) ∈ I
    rwa [← sub_sub]
  obtain ⟨a', c', π, hπ, hrad⟩ := exists_minimal_proj_cover (ModuleCat.of S_ringᵐᵒᵖ (M ⧸ N))
  let pr : ModuleCat.of S_ringᵐᵒᵖ M ⟶ ModuleCat.of S_ringᵐᵒᵖ (M ⧸ N) := ModuleCat.ofHom N.mkQ
  haveI : Epi pr := (ModuleCat.epi_iff_surjective _).mpr N.mkQ_surjective
  haveI : CategoryTheory.Projective (ProjModule a' c') := projModule_projective a' c'
  obtain ⟨l, hl⟩ : ∃ l : ProjModule a' c' ⟶ ModuleCat.of S_ringᵐᵒᵖ M, l ≫ pr = π :=
    ⟨CategoryTheory.Projective.factorThru π pr, CategoryTheory.Projective.factorThru_comp π pr⟩
  have hl' : ∀ p, N.mkQ (l p) = π p := fun p => congrArg (fun f => f p) hl
  let d' : ProjModule a' c' ⟶ ProjModule a c :=
    l ≫ ModuleCat.ofHom ((LinearMap.fst S_ringᵐᵒᵖ (ProjModule a c) B).comp M.subtype)
  let q' : ProjModule a' c' ⟶ B :=
    l ≫ ModuleCat.ofHom ((LinearMap.snd S_ringᵐᵒᵖ (ProjModule a c) B).comp M.subtype)
  have hd' : ∀ p, d' p = (l p).1.1 := fun _ => rfl
  have hq' : ∀ p, q' p = (l p).1.2 := fun _ => rfl
  have hcov : ∀ m : M, ∃ p, d' p = m.1.1 ∧ q' p - m.1.2 ∈ I := fun m => by
    obtain ⟨p, hp⟩ := hπ (N.mkQ m)
    have h1 := (Submodule.Quotient.eq N).mp ((hl' p).trans hp)
    have h2 := (hNmem _).mp h1
    exact ⟨p, sub_eq_zero.mp h2.1, h2.2⟩
  refine ⟨a', c', d', q', LinearMap.ker π.hom, hrad, fun p => (l p).2.1, fun z hz => ?_,
    modHom_ext fun p => (l p).2.2, fun p => ?_, fun x hx => ?_⟩
  · obtain ⟨p, hp, _⟩ := hcov ⟨(z, xz z), hz, (hxz z hz).symm⟩
    exact ⟨p, hp⟩
  · rw [LinearMap.mem_ker]
    change π p = 0 ↔ _
    rw [← hl' p, hd', hq']
    exact (Submodule.Quotient.mk_eq_zero N).trans (hNmem _)
  · obtain ⟨p, hp, h2⟩ := hcov ⟨(0, x), K0.zero_mem,
      (map_zero (ConcreteCategory.hom q0)).trans hx.symm⟩
    exact ⟨p, hp, h2⟩

lemma rStep_ex (X1 : CochainComplex (RightMod S_ring) ℤ)
    (hX1_fin : ∀ m : ℤ, Finite (X1.homology m)) {r : ℤ}
    (prev : RN X1 (r + 1)) : Nonempty (RExt X1 r prev) := by
  haveI := hX1_fin r
  have hs : ∀ h : X1.homology r, ∃ c : X1.cycles r, X1.homologyπ r c = h :=
    (ModuleCat.epi_iff_surjective (X1.homologyπ r)).mp inferInstance
  choose s hs using hs
  obtain ⟨a', c', d', q', K', h1, h2, h3, h4, h5, h6⟩ := step_core prev.q prev.K
    (X1.d r (r + 1)) (LinearMap.range (X1.d (r - 1) r).hom)
    (by
      rintro x ⟨y, rfl⟩
      exact congrArg (fun f => f y) (X1.d_comp_d (r - 1) r (r + 1)))
    (fun z hz => prev.hK_q z hz r rfl)
    (fun h => X1.iCycles r (s h))
    (fun h => congrArg (fun g => g (s h)) (X1.iCycles_d r (r + 1)))
    (fun x hx => by
      obtain ⟨c, hc⟩ := cyc_lift r x hx
      refine ⟨X1.homologyπ r c, ?_⟩
      have := exact_homology_deg_zero r (c - s (X1.homologyπ r c))
        (by rw [map_sub, hs, sub_self])
      rwa [map_sub, hc] at this)
  refine ⟨⟨⟨a', c', q', K', fun z hz m hm => ?_, h1⟩, ⟨d', h2, h3, h4, fun m hm p => ?_,
    fun m hm x hx => ?_⟩⟩⟩
  · obtain rfl : m = r - 1 := by lia
    exact ((h5 z).mp hz).2
  · obtain rfl : m = r - 1 := by lia
    exact h5 p
  · obtain rfl : m = r - 1 := by lia
    exact h6 x hx

noncomputable def rStep (X1 : CochainComplex (RightMod S_ring) ℤ)
    (hX1_fin : ∀ m : ℤ, Finite (X1.homology m)) {r : ℤ}
    (prev : RN X1 (r + 1)) : RExt X1 r prev :=
  (rStep_ex X1 hX1_fin prev).some

end OMA.P_mo_230079

/-! Section G12 -/

namespace OMA.P_mo_230079

noncomputable def rFam (X1 : CochainComplex (RightMod S_ring) ℤ)
    (hX1_fin : ∀ m : ℤ, Finite (X1.homology m)) (b : ℤ) (n : ℤ) : RN X1 n :=
  if _h : n ≤ b then (rStep X1 hX1_fin (rFam X1 hX1_fin b (n + 1))).cur else rZero X1 n
termination_by (b + 1 - n).toNat
decreasing_by lia

def rLinkZero (X1 : CochainComplex (RightMod S_ring) ℤ) (n : ℤ) (hz : IsZero (X1.homology n)) :
    RLink (rZero X1 n) (rZero X1 (n + 1)) where
  d := 0
  hd_range := fun _ => Submodule.zero_mem (⊥ : Submodule S_ringᵐᵒᵖ (ProjModule 0 0))
  hd_surj := fun z hz => ⟨0, Eq.symm (show z = 0 from hz)⟩
  h_comm := Limits.zero_comp.trans Limits.zero_comp.symm
  h_ker := fun m _ p => by
    have hp : p = 0 := by apply ProjModule.ext <;> intro i <;> exact Fin.elim0 i
    subst hp
    exact ⟨fun _ => ⟨rfl, Submodule.zero_mem _⟩, fun _ => Submodule.zero_mem _⟩
  h_cov := fun m hm x hx => by
    obtain rfl : m = n - 1 := by lia
    obtain ⟨c, hc⟩ := cyc_lift n x hx
    have h0 : X1.homologyπ n c = 0 :=
      @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) _ _
    have hmem := exact_homology_deg_zero n c h0
    rw [hc] at hmem
    refine ⟨0, rfl, ?_⟩
    rw [map_zero, zero_sub]
    exact Submodule.neg_mem _ hmem

lemma exists_res (X1 : CochainComplex (RightMod S_ring) ℤ)
    (hX1_fin : ∀ m : ℤ, Finite (X1.homology m)) (b : ℤ)
    (hb : ∀ n, b < n → IsZero (X1.homology n)) :
    ∃ N : ∀ n, RN X1 n, (∀ n, Nonempty (RLink (N n) (N (n + 1)))) ∧
      ∀ n, b < n → Subsingleton (ProjModule (N n).a (N n).c) := by
  have h1 : ∀ n, b < n → rFam X1 hX1_fin b n = rZero X1 n := fun n hn => by
    rw [rFam, dif_neg (by lia)]
  have h2 : ∀ n, n ≤ b → rFam X1 hX1_fin b n =
      (rStep X1 hX1_fin (rFam X1 hX1_fin b (n + 1))).cur := fun n hn => by
    rw [rFam, dif_pos hn]
  refine ⟨rFam X1 hX1_fin b, fun n => ?_, fun n hn => ?_⟩
  · by_cases hn : n ≤ b
    · exact (congrArg (fun c => Nonempty (RLink c (rFam X1 hX1_fin b (n + 1)))) (h2 n hn)).mpr
        ⟨(rStep X1 hX1_fin (rFam X1 hX1_fin b (n + 1))).lk⟩
    · rw [h1 n (by lia), h1 (n + 1) (by lia)]
      exact ⟨rLinkZero X1 n (hb n (by lia))⟩
  · rw [h1 n hn]
    refine ⟨fun x y => ?_⟩
    apply ProjModule.ext <;> intro i <;> exact Fin.elim0 i

section Res
variable {X1 : CochainComplex (RightMod S_ring) ℤ} (N : ∀ n, RN X1 n)
  (L : ∀ n, RLink (N n) (N (n + 1)))

noncomputable def rCx : CochainComplex (RightMod S_ring) ℤ :=
  CochainComplex.of (fun n => ProjModule (N n).a (N n).c) (fun n => (L n).d)
    (fun n => modHom_ext fun p =>
      (((L (n + 1)).h_ker n rfl _).mp ((L n).hd_range p)).1)

lemma rCx_d (n : ℤ) : (rCx N L).d n (n + 1) = (L n).d :=
  CochainComplex.of_d (fun n => ProjModule (N n).a (N n).c) (fun n => (L n).d) n

noncomputable def rMap : rCx N L ⟶ X1 where
  f n := (N n).q
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    rw [rCx_d]
    exact (L n).h_comm.symm

lemma rCx_min (m n : ℤ) (p : (rCx N L).X m) : (rCx N L).d m n p ∈ radMod ((rCx N L).X n) := by
  by_cases h : m + 1 = n
  · subst h
    rw [rCx_d]
    exact (N (m + 1)).hK_rad ((L m).hd_range p)
  · rw [(rCx N L).shape m n h]
    exact (radMod _).zero_mem

lemma rMap_qis : QuasiIso (rMap N L) := by
  refine qis_of _ (fun m n hm y hy hr => ?_) (fun m n hm x hx => ?_)
  · rw [rCx_d] at hy
    have hK : y ∈ (N n).K := ((L n).h_ker m hm y).mpr ⟨hy, hr⟩
    subst hm
    obtain ⟨p, hp⟩ := (L m).hd_surj y hK
    refine ⟨p, ?_⟩
    rw [rCx_d]
    exact hp
  · obtain ⟨p, hp, hr⟩ := (L n).h_cov m hm x hx
    refine ⟨p, ?_, hr⟩
    rw [rCx_d]
    exact hp

lemma res_zero (L : ∀ n, RLink (N n) (N (n + 1))) {b : ℤ} (hNz : ∀ n, b < n → Subsingleton (ProjModule (N n).a (N n).c))
    (hY : ∀ n (y : X1.X n), K2.t • y = 0) {B : ℤ}
    (hB : ∀ n : ℤ, B < n → ∀ f : DerivedCategory.Q.obj X1 ⟶
      ((DerivedCategory.singleFunctor (RightMod S_ring) 0).obj S_ss)⟦n⟧, f = 0) :
    IsZero (DerivedCategory.Q.obj X1) := by
  have hq := rMap_qis N L
  haveI : (rCx N L).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    haveI := hNz i hi
    exact ModuleCat.isZero_of_subsingleton (ProjModule (N i).a (N i).c)
  haveI : ∀ i : ℤ, CategoryTheory.Projective ((rCx N L).X i) :=
    fun i => projModule_projective (N i).a (N i).c
  haveI : CochainComplex.IsKProjective (rCx N L) :=
    CochainComplex.isKProjective_of_projective (rCx N L) b
  haveI : IsIso (DerivedCategory.Q.map (rMap N L)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ hq
  refine no_min (rMap N L) hq (rCx_min N L)
    (fun n h => projModule_nonzero_t_smul (a := (N n).a) (b := (N n).c) h) hY (B := B)
    (neg_zero_of (rCx_min N L)
      (fun n h => projModule_nonzero_map_S_ss (a := (N n).a) (b := (N n).c) h) ?_)
  intro n hn f
  have h0 := hB n hn (inv (DerivedCategory.Q.map (rMap N L)) ≫ f)
  exact (cancel_epi (inv (DerivedCategory.Q.map (rMap N L)))).mp (h0.trans Limits.comp_zero.symm)

end Res

set_option maxHeartbeats 4000000 in
theorem not_hasTensorEquivalence : ¬ HasTensorEquivalence K2 R_ring S_ring := by
  letI := HasDerivedCategory.standard (RightMod S_ring)
  rintro ⟨X, ρ, hbij, hneg, hgen⟩
  -- Explicit idempotent summand X₁ = im(ρ e1)
  let e1Sub (n : ℤ) : Submodule S_ringᵐᵒᵖ (X.X n) :=
    { carrier := { x : X.X n | (ρ R_ring.e1).f n x = x }
      zero_mem' := by change (ρ R_ring.e1).f n 0 = 0; exact map_zero _
      add_mem' := by
        intro a b ha hb
        change (ρ R_ring.e1).f n (a + b) = a + b
        rw [map_add]
        exact congrArg₂ (· + ·) ha hb
      smul_mem' := fun r x hx => by
        change (ρ R_ring.e1).f n (r • x) = r • x
        rw [map_smul, hx] }
  let X1 : CochainComplex (RightMod S_ring) ℤ :=
    { X := fun n => ModuleCat.of S_ringᵐᵒᵖ (e1Sub n)
      d := fun n m => ModuleCat.ofHom
        { toFun := fun ⟨x, hx⟩ => ⟨X.d n m x, by
            have hcomm := congrArg (fun f => f x) ((ρ R_ring.e1).comm n m)
            dsimp at hcomm
            change (ρ R_ring.e1).f m (X.d n m x) = X.d n m x
            rw [← hcomm, hx]⟩
          map_add' := fun a b => by ext; simp [map_add]
          map_smul' := fun r a => by ext; simp [map_smul] }
      shape := fun n m hnm => by ext ⟨x, _⟩; exact congrArg (fun f => f x) (X.shape n m hnm)
      d_comp_d' := fun n m k _ _ => by
        ext ⟨x, _⟩; exact congrArg (fun f => f x) (X.d_comp_d n m k) }
  let ι1 : X1 ⟶ X :=
    { f := fun n => ModuleCat.ofHom (e1Sub n).subtype
      comm' := fun _ _ _ => rfl }
  let π1 : X ⟶ X1 :=
    { f := fun n => ModuleCat.ofHom
        { toFun := fun x => ⟨(ρ R_ring.e1).f n x, by
            have hid : R_ring.e1 * R_ring.e1 = R_ring.e1 := by
              apply R_ring.ext; apply A6.ext <;> simp [R_ring.e1, A6.e1]
            have hρ : (ρ R_ring.e1) ≫ (ρ R_ring.e1) = ρ R_ring.e1 := by
              have h := ρ.map_mul R_ring.e1 R_ring.e1
              rw [hid] at h
              exact h.symm
            exact congrArg (fun g => g.f n x) hρ⟩
          map_add' := fun a b => by ext; simp [map_add]
          map_smul' := fun r a => by ext; simp [map_smul] }
      comm' := fun n m _ => by
        refine modHom_ext fun x => Subtype.ext ?_
        exact congrArg (fun f => f x) ((ρ R_ring.e1).comm n m) }
  have h_retract : ι1 ≫ π1 = 𝟙 X1 := by
    ext n ⟨x, hx⟩
    exact hx
  have h_proj : π1 ≫ ι1 = ρ R_ring.e1 := by
    ext n x
    rfl
  have h_t_X1 : K2.t • (𝟙 X1 : X1 ⟶ X1) = 0 := by
    ext n ⟨x, hx⟩
    have hsm : ρ (K2.t • R_ring.e1) = K2.t • ρ R_ring.e1 := map_smul ρ K2.t R_ring.e1
    rw [R_ring.t_smul_e1, map_zero] at hsm
    have hx' : (K2.t • (ρ R_ring.e1).f n) x = 0 := by
      have h0 := congrArg (fun f => (f : X ⟶ X).f n x) hsm
      exact h0.symm
    change K2.t • x = 0
    rw [← hx]
    exact hx'
  have h_not_zero_X1 : ¬ IsZero (DerivedCategory.Q.obj X1) := by
    intro hz
    have hid0 : DerivedCategory.Q.map (𝟙 X1) = 0 := hz.eq_of_src _ 0
    have hρ0 : DerivedCategory.Q.map (ρ R_ring.e1) = DerivedCategory.Q.map (ρ 0) := by
      rw [← h_proj, Functor.map_comp, ← Category.id_comp (DerivedCategory.Q.map ι1),
        ← DerivedCategory.Q.map_id, hid0, Limits.zero_comp, Limits.comp_zero, map_zero,
        Functor.map_zero]
    exact R_ring.e1_ne_zero (hbij.injective hρ0)
  have hP_T : perfectFinExtProp (DerivedCategory.Q.obj X) :=
    (hgen perfectFinExtProp perfectFinExtProp_triangulated perfectFinExtProp_retract
      perfectFinExtProp_closedIso).mpr perfectFinExtProp_regular
  have hP_X1 : perfectFinExtProp (DerivedCategory.Q.obj X1) :=
    perfectFinExtProp_retract.of_retract
      { i := DerivedCategory.Q.map ι1
        r := DerivedCategory.Q.map π1
        retract := by rw [← Functor.map_comp, h_retract, CategoryTheory.Functor.map_id] } hP_T
  rcases hP_X1 with ⟨⟨aBound, bBound, _, hb⟩, hfinX1, ⟨B_ext, hB_ext⟩⟩
  have hX1_hom_zero : ∀ n : ℤ, bBound < n → IsZero (X1.homology n) := fun n hn =>
    IsZero.of_iso (hb n hn) ((DerivedCategory.homologyFunctorFactors (RightMod S_ring) n).app X1).symm
  have hX1_hom_fin : ∀ n : ℤ, Finite (X1.homology n) := fun n => by
    haveI : Finite ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (RightMod S_ring) n).obj X1) :=
      hfinX1 n
    let eH := ((DerivedCategory.homologyFunctorFactors (RightMod S_ring) n).app X1).symm
    exact finite_homology_retract eH.hom eH.inv eH.hom_inv_id
  obtain ⟨N, hL, hNz⟩ := exists_res X1 hX1_hom_fin bBound hX1_hom_zero
  refine h_not_zero_X1 (res_zero N (fun n => (hL n).some) hNz (fun n y => ?_) (B := B_ext)
    (hB_ext S_ss S_ss_finite))
  exact congrArg (fun f => (f : X1 ⟶ X1).f n y) h_t_X1

lemma solution :
    ∃ (k R S : Type) (_ : CommRing k) (_ : Ring R) (_ : Ring S)
      (_ : Algebra k R) (_ : Algebra k S),
      ¬ Module.Flat k R ∧ ¬ Module.Flat k S ∧
      DerivedEquivalent k R S ∧ ¬ HasTensorEquivalence k R S :=
  ⟨K2, R_ring, S_ring, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, not_flat_R, not_flat_S,
   derived_equivalent_RS, not_hasTensorEquivalence⟩

end OMA.P_mo_230079

theorem OMA.solution : type_of% @OMA.S_mo_230079.main :=
  OMA.P_mo_230079.solution
