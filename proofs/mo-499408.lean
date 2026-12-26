import OMAStatements.S_mo_499408

namespace Mo499408

open scoped TensorProduct DirectSum
open OMA.S_mo_499408

/-! ### Section 1: The finite counterexample ring `R = (ℤ/4ℤ)[x] / (2x, x²)` of order `8` -/

def mod2 (a : ZMod 4) : ZMod 2 :=
  (a.val : ZMod 2)

lemma mod2_zero : mod2 0 = 0 := rfl
lemma mod2_one : mod2 1 = 1 := rfl
lemma mod2_two : mod2 2 = 0 := rfl

lemma mod2_add (a b : ZMod 4) : mod2 (a + b) = mod2 a + mod2 b := by
  unfold mod2
  rw [ZMod.val_add]
  have h : (((a.val + b.val) % 4 : ℕ) : ZMod 2) = ((a.val + b.val : ℕ) : ZMod 2) := by
    have hdiv := (Nat.mod_add_div (a.val + b.val) 4).symm
    have hcast : ((a.val + b.val : ℕ) : ZMod 2) =
        (((a.val + b.val) % 4 + 4 * ((a.val + b.val) / 4) : ℕ) : ZMod 2) :=
      congrArg Nat.cast hdiv
    have h4 : ((4 : ℕ) : ZMod 2) = 0 := rfl
    rw [hcast, Nat.cast_add, Nat.cast_mul, h4, zero_mul, add_zero]
  rw [h, Nat.cast_add]

lemma mod2_mul (a b : ZMod 4) : mod2 (a * b) = mod2 a * mod2 b := by
  unfold mod2
  rw [ZMod.val_mul]
  have h : (((a.val * b.val) % 4 : ℕ) : ZMod 2) = ((a.val * b.val : ℕ) : ZMod 2) := by
    have hdiv := (Nat.mod_add_div (a.val * b.val) 4).symm
    have hcast : ((a.val * b.val : ℕ) : ZMod 2) =
        (((a.val * b.val) % 4 + 4 * ((a.val * b.val) / 4) : ℕ) : ZMod 2) :=
      congrArg Nat.cast hdiv
    have h4 : ((4 : ℕ) : ZMod 2) = 0 := rfl
    rw [hcast, Nat.cast_add, Nat.cast_mul, h4, zero_mul, add_zero]
  rw [h, Nat.cast_mul]

lemma mod2_neg (a : ZMod 4) : mod2 (-a) = -mod2 a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mod2_add, neg_add_cancel, mod2_zero]

lemma zmod2_add_self (s : ZMod 2) : s + s = 0 := by
  fin_cases s <;> rfl

lemma zmod2_eq_of_add_eq_zero {s t : ZMod 2} (h : s + t = 0) : t = s := by
  fin_cases s <;> fin_cases t <;> first | rfl | cases h

def lift2 : ZMod 2 →+ ZMod 4 where
  toFun s := if s = 0 then 0 else 2
  map_zero' := rfl
  map_add' s t := by fin_cases s <;> fin_cases t <;> rfl

lemma lift2_mod2_mul (a b : ZMod 4) : lift2 (mod2 a * mod2 b) = 2 * (a * b) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma mod2_eq_zero_of_two_mul {a : ZMod 4} (h : 2 * a = 0) : mod2 a = 0 := by
  fin_cases a <;> first | rfl | cases h

lemma exists_two_mul_of_mod2_eq_zero {a : ZMod 4} (h : mod2 a = 0) : ∃ d : ZMod 4, 2 * d = a := by
  fin_cases a
  · exact ⟨0, rfl⟩
  · cases h
  · exact ⟨1, rfl⟩
  · cases h

lemma mod2_eq_one_of_two_mul_eq {a b : ZMod 4} (hb : mod2 b = 1) (h : 2 * a = b + b) :
    mod2 a = 1 := by
  have h2b : b + b = 2 := by fin_cases b <;> first | rfl | cases hb
  rw [h2b] at h
  fin_cases a <;> first | rfl | cases h

def liftZ (s : ZMod 2) : ZMod 4 :=
  if s = 0 then 0 else 1

lemma mod2_liftZ (s : ZMod 2) : mod2 (liftZ s) = s := by
  fin_cases s <;> rfl

/-- Underlying type of `R = (ℤ/4ℤ)[x] / (2x, x²)`. -/
structure R0 where
  a : ZMod 4
  b : ZMod 2

instance : CommRing R0 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  mul x y := ⟨x.a * y.a, mod2 x.a * y.b + x.b * mod2 y.a⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc x y z := by
    change R0.mk ((x.a + y.a) + z.a) ((x.b + y.b) + z.b) =
      R0.mk (x.a + (y.a + z.a)) (x.b + (y.b + z.b))
    simp [add_assoc]
  zero_add x := by cases x; change R0.mk (0 + _) (0 + _) = _; simp
  add_zero x := by cases x; change R0.mk (_ + 0) (_ + 0) = _; simp
  add_comm x y := by change R0.mk _ _ = R0.mk _ _; simp [add_comm]
  neg_add_cancel x := by
    change R0.mk (-x.a + x.a) (-x.b + x.b) = R0.mk 0 0
    simp only [neg_add_cancel]
  nsmul_zero x := by change R0.mk (0 • x.a) (0 • x.b) = R0.mk 0 0; simp
  nsmul_succ n x := by
    change R0.mk ((n + 1) • x.a) ((n + 1) • x.b) = R0.mk (n • x.a + x.a) (n • x.b + x.b)
    exact congrArg₂ R0.mk (succ_nsmul x.a n) (succ_nsmul x.b n)
  zsmul_zero' x := by change R0.mk ((0 : ℤ) • x.a) ((0 : ℤ) • x.b) = R0.mk 0 0; simp
  zsmul_succ' n x := by
    change R0.mk (((n.succ : ℕ) : ℤ) • x.a) (((n.succ : ℕ) : ℤ) • x.b) =
      R0.mk (((n : ℤ) • x.a) + x.a) (((n : ℤ) • x.b) + x.b)
    exact congrArg₂ R0.mk (by simp; ring) (by simp; ring)
  zsmul_neg' n x := by
    change R0.mk (Int.negSucc n • x.a) (Int.negSucc n • x.b) =
      R0.mk (-(((n.succ : ℕ) : ℤ) • x.a)) (-(((n.succ : ℕ) : ℤ) • x.b))
    exact congrArg₂ R0.mk (negSucc_zsmul x.a n) (negSucc_zsmul x.b n)
  mul_assoc x y z := by
    change R0.mk ((x.a * y.a) * z.a)
        (mod2 (x.a * y.a) * z.b + (mod2 x.a * y.b + x.b * mod2 y.a) * mod2 z.a) =
      R0.mk (x.a * (y.a * z.a))
        (mod2 x.a * (mod2 y.a * z.b + y.b * mod2 z.a) + x.b * mod2 (y.a * z.a))
    simp only [R0.mk.injEq, mod2_mul]; exact ⟨by ring, by ring⟩
  one_mul x := by
    cases x; change R0.mk (1 * _) (mod2 1 * _ + 0 * _) = _; simp [mod2_one]
  mul_one x := by
    cases x; change R0.mk (_ * 1) (_ * 0 + _ * mod2 1) = _; simp [mod2_one]
  zero_mul x := by
    change R0.mk (0 * x.a) (mod2 0 * x.b + 0 * mod2 x.a) = R0.mk 0 0; simp [mod2_zero]
  mul_zero x := by
    change R0.mk (x.a * 0) (mod2 x.a * 0 + x.b * mod2 0) = R0.mk 0 0; simp [mod2_zero]
  left_distrib x y z := by
    change R0.mk (x.a * (y.a + z.a)) (mod2 x.a * (y.b + z.b) + x.b * mod2 (y.a + z.a)) =
      R0.mk (x.a * y.a + x.a * z.a)
        ((mod2 x.a * y.b + x.b * mod2 y.a) + (mod2 x.a * z.b + x.b * mod2 z.a))
    simp only [R0.mk.injEq, mod2_add]; exact ⟨by ring, by ring⟩
  right_distrib x y z := by
    change R0.mk ((x.a + y.a) * z.a) (mod2 (x.a + y.a) * z.b + (x.b + y.b) * mod2 z.a) =
      R0.mk (x.a * z.a + y.a * z.a)
        ((mod2 x.a * z.b + x.b * mod2 z.a) + (mod2 y.a * z.b + y.b * mod2 z.a))
    simp only [R0.mk.injEq, mod2_add]; exact ⟨by ring, by ring⟩
  mul_comm x y := by
    change R0.mk (x.a * y.a) (mod2 x.a * y.b + x.b * mod2 y.a) =
      R0.mk (y.a * x.a) (mod2 y.a * x.b + y.b * mod2 x.a)
    simp only [R0.mk.injEq]; exact ⟨by ring, by ring⟩
  natCast_zero := by change R0.mk ((0 : ℕ) : ZMod 4) 0 = R0.mk 0 0; simp
  natCast_succ n := by
    change R0.mk ((n + 1 : ℕ) : ZMod 4) 0 = R0.mk ((n : ZMod 4) + 1) (0 + 0); simp
  intCast_ofNat n := by change R0.mk ((n : ℤ) : ZMod 4) 0 = R0.mk (n : ZMod 4) 0; simp
  intCast_negSucc n := by
    change R0.mk (Int.cast (Int.negSucc n)) 0 = R0.mk (-((n + 1 : ℕ) : ZMod 4)) (-0)
    simp [Int.cast_negSucc]

def xGen : R0 := ⟨0, 1⟩

lemma xGen_add_self : xGen + xGen = 0 := by
  change R0.mk (0 + 0) (1 + 1) = R0.mk 0 0
  exact congrArg (R0.mk 0) rfl

/-! ### Section 2: Enveloping `R0`-bimodule `E0 ≅ (ℤ/4ℤ)[u, v] / (2u, 2v, u², v²)` and truncated
resolution `E0 × E0 → E0 → E0 → R0` -/

abbrev E0 : Type := ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2

def e0Left (r : R0) (c : E0) : E0 :=
  (r.a * c.1,
   mod2 r.a * c.2.1 + r.b * mod2 c.1,
   mod2 r.a * c.2.2.1,
   mod2 r.a * c.2.2.2 + r.b * c.2.2.1)

def e0Right (c : E0) (r : R0) : E0 :=
  (c.1 * r.a,
   c.2.1 * mod2 r.a,
   c.2.2.1 * mod2 r.a + mod2 c.1 * r.b,
   c.2.2.2 * mod2 r.a + c.2.1 * r.b)

def e0LeftHom : R0 →+* Module.End ℤ E0 where
  toFun r := AddMonoidHom.toIntLinearMap
    { toFun := e0Left r
      map_zero' := by simp [e0Left, mod2_zero]
      map_add' := fun c d => by
        rcases c with ⟨c1, cu, cv, cuv⟩; rcases d with ⟨d1, du, dv, duv⟩
        simp only [e0Left, mod2_add, Prod.mk_add_mk, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩ }
  map_one' := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Left ⟨1, 0⟩ (c1, cu, cv, cuv) = (c1, cu, cv, cuv)
    simp [e0Left, mod2_one]
  map_mul' r s := LinearMap.ext fun c => by
    rcases r with ⟨ra, rb⟩; rcases s with ⟨sa, sb⟩; rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Left ⟨ra * sa, mod2 ra * sb + rb * mod2 sa⟩ (c1, cu, cv, cuv) =
      e0Left ⟨ra, rb⟩ (e0Left ⟨sa, sb⟩ (c1, cu, cv, cuv))
    simp only [e0Left, mod2_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  map_zero' := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Left ⟨0, 0⟩ (c1, cu, cv, cuv) = 0
    simp [e0Left, mod2_zero]
  map_add' r s := LinearMap.ext fun c => by
    rcases r with ⟨ra, rb⟩; rcases s with ⟨sa, sb⟩; rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Left ⟨ra + sa, rb + sb⟩ (c1, cu, cv, cuv) =
      e0Left ⟨ra, rb⟩ (c1, cu, cv, cuv) + e0Left ⟨sa, sb⟩ (c1, cu, cv, cuv)
    simp only [e0Left, mod2_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

def e0RightHom : R0ᵐᵒᵖ →+* Module.End ℤ E0 where
  toFun s := AddMonoidHom.toIntLinearMap
    { toFun := fun c => e0Right c s.unop
      map_zero' := by simp [e0Right, mod2_zero]
      map_add' := fun c d => by
        rcases c with ⟨c1, cu, cv, cuv⟩; rcases d with ⟨d1, du, dv, duv⟩
        simp only [e0Right, mod2_add, Prod.mk_add_mk, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩ }
  map_one' := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Right (c1, cu, cv, cuv) ⟨1, 0⟩ = (c1, cu, cv, cuv)
    simp [e0Right, mod2_one]
  map_mul' r s := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    let ra := r.unop.a; let rb := r.unop.b; let sa := s.unop.a; let sb := s.unop.b
    change e0Right (c1, cu, cv, cuv) ⟨sa * ra, mod2 sa * rb + sb * mod2 ra⟩ =
      e0Right (e0Right (c1, cu, cv, cuv) ⟨sa, sb⟩) ⟨ra, rb⟩
    simp only [e0Right, mod2_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  map_zero' := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    change e0Right (c1, cu, cv, cuv) ⟨0, 0⟩ = 0
    simp [e0Right, mod2_zero]
  map_add' r s := LinearMap.ext fun c => by
    rcases c with ⟨c1, cu, cv, cuv⟩
    let ra := r.unop.a; let rb := r.unop.b; let sa := s.unop.a; let sb := s.unop.b
    change e0Right (c1, cu, cv, cuv) ⟨ra + sa, rb + sb⟩ =
      e0Right (c1, cu, cv, cuv) ⟨ra, rb⟩ + e0Right (c1, cu, cv, cuv) ⟨sa, sb⟩
    simp only [e0Right, mod2_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

lemma mod2_intCast (k : ℤ) : mod2 (k : ZMod 4) = (k : ZMod 2) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [Int.cast_add, mod2_add, ih, Int.cast_one, mod2_one, Int.cast_add, Int.cast_one]
  | pred m ih =>
    rw [Int.cast_sub, sub_eq_add_neg, mod2_add, mod2_neg, ih, Int.cast_one, mod2_one,
      Int.cast_sub, Int.cast_one, sub_eq_add_neg]

def e0EnvelHom : EnvelRing R0 →+* Module.End ℤ E0 :=
  (Algebra.TensorProduct.lift
    (A := R0) (B := R0ᵐᵒᵖ) (C := Module.End ℤ E0) (R := ℤ)
    { toRingHom := e0LeftHom
      commutes' := fun (k : ℤ) => LinearMap.ext fun c => by
        rcases c with ⟨c1, cu, cv, cuv⟩
        change ((k : ZMod 4) * c1, mod2 (k : ZMod 4) * cu + 0 * mod2 c1,
          mod2 (k : ZMod 4) * cv, mod2 (k : ZMod 4) * cuv + 0 * cv) =
          (k • c1, k • cu, k • cv, k • cuv)
        simp [mod2_intCast, zsmul_eq_mul] }
    { toRingHom := e0RightHom
      commutes' := fun (k : ℤ) => LinearMap.ext fun c => by
        rcases c with ⟨c1, cu, cv, cuv⟩
        change (c1 * (k : ZMod 4), cu * mod2 (k : ZMod 4),
          cv * mod2 (k : ZMod 4) + mod2 c1 * 0, cuv * mod2 (k : ZMod 4) + cu * 0) =
          (k • c1, k • cu, k • cv, k • cuv)
        simp [mod2_intCast, zsmul_eq_mul, mul_comm] }
    (fun r s => LinearMap.ext fun c => by
      rcases r with ⟨ra, rb⟩; rcases c with ⟨c1, cu, cv, cuv⟩
      let sa := s.unop.a; let sb := s.unop.b
      change e0Left ⟨ra, rb⟩ (e0Right (c1, cu, cv, cuv) ⟨sa, sb⟩) =
        e0Right (e0Left ⟨ra, rb⟩ (c1, cu, cv, cuv)) ⟨sa, sb⟩
      simp only [e0Left, e0Right, mod2_mul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩)).toRingHom

instance instModuleEnvelE0 : Module (EnvelRing R0) E0 :=
  Module.compHom E0 e0EnvelHom

lemma bimodLeft_e0 (r : R0) (c : E0) : bimodLeft r c = e0Left r c :=
  congrArg (e0Left r) (LinearMap.congr_fun e0RightHom.map_one c)

lemma bimodRight_e0 (c : E0) (r : R0) : bimodRight c r = e0Right c r :=
  LinearMap.congr_fun e0LeftHom.map_one (e0Right c r)

def r0EnvelHom : EnvelRing R0 →+* Module.End ℤ R0 :=
  (Algebra.TensorProduct.lift
    (A := R0) (B := R0ᵐᵒᵖ) (C := Module.End ℤ R0) (R := ℤ)
    (Algebra.lmul ℤ R0)
    { toRingHom :=
        { toFun := fun s => AddMonoidHom.toIntLinearMap (AddMonoidHom.mulRight s.unop)
          map_one' := LinearMap.ext fun x => mul_one x
          map_mul' := fun r s => LinearMap.ext fun x => by
            change x * (s.unop * r.unop) = (x * s.unop) * r.unop; ring
          map_zero' := LinearMap.ext fun x => mul_zero x
          map_add' := fun r s => LinearMap.ext fun x => mul_add x r.unop s.unop }
      commutes' := fun (k : ℤ) => LinearMap.ext fun x => by
        change x * (k : R0) = k • x; rw [mul_comm, zsmul_eq_mul] }
    (fun r s => LinearMap.ext fun x => by
      change r * (x * s.unop) = (r * x) * s.unop; ring)).toRingHom

instance instModuleEnvelR0 : Module (EnvelRing R0) R0 :=
  Module.compHom R0 r0EnvelHom

lemma bimodLeft_r0 (r x : R0) : bimodLeft r x = r * x :=
  congrArg (r * ·) (mul_one x)

lemma bimodRight_r0 (x r : R0) : bimodRight x r = x * r :=
  one_mul (x * r)

lemma envel_linear_of_bimod {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (EnvelRing R0) M] [Module (EnvelRing R0) N] (f : M →+ N)
    (hl : ∀ (r : R0) (m : M), f (bimodLeft r m) = bimodLeft r (f m))
    (hr : ∀ (m : M) (r : R0), f (bimodRight m r) = bimodRight (f m) r) :
    ∃ g : M →ₗ[EnvelRing R0] N, ∀ m, g m = f m := by
  refine ⟨{ toFun := f, map_add' := f.map_add, map_smul' := fun e m => ?_ }, fun _ => rfl⟩
  dsimp only [RingHom.id_apply]
  induction e using TensorProduct.induction_on with
  | zero => rw [zero_smul (EnvelRing R0) m, map_zero, zero_smul (EnvelRing R0) (f m)]
  | tmul r s =>
    have hmul : (r ⊗ₜ[ℤ] s : EnvelRing R0) =
        (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) * ((1 : R0) ⊗ₜ[ℤ] s) := by simp
    rw [hmul, mul_smul, mul_smul]
    exact (hl r (bimodRight m s.unop)).trans (congrArg (bimodLeft r) (hr m s.unop))
  | add e₁ e₂ ih₁ ih₂ => simp [add_smul, ih₁, ih₂]

def epsQ : E0 →ₗ[EnvelRing R0] R0 where
  toFun c := ⟨c.1, c.2.1 + c.2.2.1⟩
  map_add' c d := by
    rcases c with ⟨c1, cu, cv, cuv⟩; rcases d with ⟨d1, du, dv, duv⟩
    exact congrArg₂ R0.mk rfl (by dsimp; ring)
  map_smul' e c := by
    dsimp only [RingHom.id_apply]
    let f : E0 → R0 := fun z => ⟨z.1, z.2.1 + z.2.2.1⟩
    change f (e • c) = e • f c
    induction e using TensorProduct.induction_on with
    | zero => rw [zero_smul (EnvelRing R0) c, zero_smul (EnvelRing R0) (f c)]; rfl
    | tmul r s =>
      have hmul : (r ⊗ₜ[ℤ] s : EnvelRing R0) =
          (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) * ((1 : R0) ⊗ₜ[ℤ] s) := by simp
      rw [hmul, mul_smul, mul_smul]
      change f (bimodLeft r (bimodRight c s.unop)) = bimodLeft r (bimodRight (f c) s.unop)
      rw [bimodRight_e0, bimodLeft_e0, bimodRight_r0, bimodLeft_r0]
      rcases r with ⟨ra, rb⟩; rcases c with ⟨c1, cu, cv, cuv⟩
      let sa := s.unop.a; let sb := s.unop.b
      change R0.mk (ra * (c1 * sa))
          ((mod2 ra * (cu * mod2 sa) + rb * mod2 (c1 * sa)) +
            mod2 ra * (cv * mod2 sa + mod2 c1 * sb)) =
        R0.mk (ra * (c1 * sa))
          (mod2 ra * (mod2 c1 * sb + (cu + cv) * mod2 sa) + rb * mod2 (c1 * sa))
      simp only [R0.mk.injEq, mod2_mul]; exact ⟨trivial, by ring⟩
    | add e₁ e₂ ih₁ ih₂ =>
      have hadd : ∀ u v : E0, f (u + v) = f u + f v := fun u v =>
        congrArg₂ R0.mk rfl (by dsimp; ring)
      rw [add_smul, hadd, ih₁, ih₂, add_smul]

lemma epsQ_surjective : Function.Surjective epsQ := fun r =>
  ⟨(r.a, r.b, 0, 0), by cases r; simp [epsQ]⟩

def dQ1 : E0 →ₗ[EnvelRing R0] E0 where
  toFun c := (0, mod2 c.1, mod2 c.1, c.2.1 + c.2.2.1)
  map_add' c d := by
    rcases c with ⟨c1, cu, cv, cuv⟩; rcases d with ⟨d1, du, dv, duv⟩
    change (0, mod2 (c1 + d1), mod2 (c1 + d1), (cu + du) + (cv + dv)) =
      (0 + 0, mod2 c1 + mod2 d1, mod2 c1 + mod2 d1, (cu + cv) + (du + dv))
    simp only [mod2_add, Prod.mk.injEq]; exact ⟨by ring, trivial, trivial, by ring⟩
  map_smul' e c := by
    dsimp only [RingHom.id_apply]
    let f : E0 → E0 := fun z => (0, mod2 z.1, mod2 z.1, z.2.1 + z.2.2.1)
    change f (e • c) = e • f c
    induction e using TensorProduct.induction_on with
    | zero => rw [zero_smul (EnvelRing R0) c, zero_smul (EnvelRing R0) (f c)]; rfl
    | tmul r s =>
      have hmul : (r ⊗ₜ[ℤ] s : EnvelRing R0) =
          (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) * ((1 : R0) ⊗ₜ[ℤ] s) := by simp
      rw [hmul, mul_smul, mul_smul]
      change f (bimodLeft r (bimodRight c s.unop)) = bimodLeft r (bimodRight (f c) s.unop)
      rw [bimodRight_e0, bimodLeft_e0, bimodRight_e0, bimodLeft_e0]
      simp only [f, e0Left, e0Right, mod2_mul, mod2_zero, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    | add e₁ e₂ ih₁ ih₂ =>
      have hadd : ∀ u v : E0, f (u + v) = f u + f v := fun u v => by
        rcases u with ⟨u1, uu, uv, uuv⟩; rcases v with ⟨v1, vu, vv, vuv⟩
        change (0, mod2 (u1 + v1), mod2 (u1 + v1), (uu + vu) + (uv + vv)) =
          (0 + 0, mod2 u1 + mod2 v1, mod2 u1 + mod2 v1, (uu + uv) + (vu + vv))
        simp only [mod2_add, Prod.mk.injEq]; exact ⟨by ring, trivial, trivial, by ring⟩
      rw [add_smul, hadd, ih₁, ih₂, add_smul]

lemma exact_dQ1 {c : E0} (h : epsQ c = 0) : ∃ a : E0, dQ1 a = c := by
  rcases c with ⟨c1, cu, cv, cuv⟩
  have h1 : c1 = 0 := congrArg R0.a h
  have h2 : cv = cu := zmod2_eq_of_add_eq_zero (congrArg R0.b h)
  rw [h1, h2]
  exact ⟨(liftZ cu, cuv, 0, 0), by simp [dQ1, mod2_liftZ]⟩

def dQ2 : (E0 × E0) →ₗ[EnvelRing R0] E0 :=
  ((2 : ℕ) • (LinearMap.id : E0 →ₗ[EnvelRing R0] E0)).comp (LinearMap.fst _ E0 E0) +
    dQ1.comp (LinearMap.snd _ E0 E0)

lemma dQ2_fst (p : E0 × E0) : (dQ2 p).1 = 2 * p.1.1 := by
  simp [dQ2, dQ1, two_smul, two_mul]

lemma exact_dQ2 {c : E0} (h : dQ1 c = 0) : ∃ p : E0 × E0, dQ2 p = c := by
  rcases c with ⟨c1, cu, cv, cuv⟩
  have hm : mod2 c1 = 0 := by simpa [dQ1] using congrArg (fun z : E0 => z.2.1) h
  have huv : cv = cu :=
    zmod2_eq_of_add_eq_zero (by simpa [dQ1] using congrArg (fun z : E0 => z.2.2.2) h)
  obtain ⟨d1, hd1⟩ := exists_two_mul_of_mod2_eq_zero hm
  rw [huv]
  refine ⟨((d1, 0, 0, 0), (liftZ cu, cuv, 0, 0)), ?_⟩
  have h2 : (2 : ℕ) • ((d1, 0, 0, 0) : E0) = (c1, 0, 0, 0) := by
    rw [← hd1]; simp [two_smul, two_mul]
  simp [dQ2, h2, dQ1, mod2_liftZ]

lemma proj_lift_onto {P A B : Type} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    [Module (EnvelRing R0) P] [Module (EnvelRing R0) A] [Module (EnvelRing R0) B]
    [Module.Projective (EnvelRing R0) P]
    (π : A →ₗ[EnvelRing R0] B) (f : P →ₗ[EnvelRing R0] B)
    (hsub : ∀ x : P, ∃ a : A, π a = f x) :
    ∃ g : P →ₗ[EnvelRing R0] A, π.comp g = f := by
  let S : Submodule (EnvelRing R0) B := LinearMap.range π
  let π' : A →ₗ[EnvelRing R0] S := π.rangeRestrict
  let f' : P →ₗ[EnvelRing R0] S := f.codRestrict S fun x => hsub x
  obtain ⟨g, hg⟩ := Module.projective_lifting_property π' f' π.surjective_rangeRestrict
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg x)

/-! ### Section 3: The balanced degree-`2` Bockstein functional `Φ : (P ⊗_{R0} P)_2 →+ ℤ/4ℤ` -/

def liftBimod {M N A : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
    [Module (EnvelRing R0) M] [Module (EnvelRing R0) N]
    (f : M → N → A)
    (hadd₁ : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hadd₂ : ∀ m n₁ n₂, f m (n₁ + n₂) = f m n₁ + f m n₂)
    (hbal : ∀ (m : M) (r : R0) (n : N), f (bimodRight m r) n = f m (bimodLeft r n)) :
    BimodTensor R0 M N →+ A :=
  let B : M →ₗ[ℤ] N →ₗ[ℤ] A :=
    AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun m => AddMonoidHom.toIntLinearMap
        (AddMonoidHom.mk' (f m) (hadd₂ m)))
        (fun m₁ m₂ => LinearMap.ext fun n => hadd₁ m₁ m₂ n))
  (Submodule.liftQ _ (TensorProduct.lift B)
    (Submodule.span_le.mpr (by
      rintro z ⟨m, r, n, rfl⟩
      change TensorProduct.lift B (bimodRight m r ⊗ₜ[ℤ] n - m ⊗ₜ[ℤ] bimodLeft r n) = 0
      simp [B, hbal m r n]))).toAddMonoidHom

def mkPhi (P : BimodComplex R0)
    (β₀ : P.X 0 →ₗ[EnvelRing R0] E0)
    (β₁ : P.X 1 →ₗ[EnvelRing R0] E0)
    (β₂ : P.X 2 →ₗ[EnvelRing R0] E0 × E0) :
    TensorDeg P 2 →+ ZMod 4 :=
  DirectSum.toAddMonoid fun pq =>
    match pq with
    | ⟨(2, 0), _⟩ =>
      liftBimod
        (fun p₂ p₀ => lift2 (mod2 (β₂ p₂).1.1 * (β₀ p₀).2.2.1))
        (fun a b p₀ => by simp [mod2_add, add_mul])
        (fun p₂ a b => by simp [mul_add])
        (fun p₂ r p₀ => by
          have hr : (β₂ (bimodRight p₂ r)).1 = e0Right (β₂ p₂).1 r :=
            (congrArg Prod.fst (β₂.map_smul ((1 : R0) ⊗ₜ[ℤ] MulOpposite.op r) p₂)).trans
              (bimodRight_e0 _ r)
          have hl : β₀ (bimodLeft r p₀) = e0Left r (β₀ p₀) :=
            (β₀.map_smul (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) p₀).trans (bimodLeft_e0 r _)
          change lift2 (mod2 (β₂ (bimodRight p₂ r)).1.1 * (β₀ p₀).2.2.1) =
            lift2 (mod2 (β₂ p₂).1.1 * (β₀ (bimodLeft r p₀)).2.2.1)
          rw [hr, hl]
          simp only [e0Right, e0Left, mod2_mul, mul_assoc])
    | ⟨(1, 1), _⟩ =>
      liftBimod
        (fun p₁ q₁ => (β₁ p₁).1 * (β₁ q₁).1)
        (fun a b q₁ => by simp [add_mul])
        (fun p₁ a b => by simp [mul_add])
        (fun p₁ r q₁ => by
          have hr : β₁ (bimodRight p₁ r) = e0Right (β₁ p₁) r :=
            (β₁.map_smul ((1 : R0) ⊗ₜ[ℤ] MulOpposite.op r) p₁).trans (bimodRight_e0 _ r)
          have hl : β₁ (bimodLeft r q₁) = e0Left r (β₁ q₁) :=
            (β₁.map_smul (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) q₁).trans (bimodLeft_e0 r _)
          change (β₁ (bimodRight p₁ r)).1 * (β₁ q₁).1 = (β₁ p₁).1 * (β₁ (bimodLeft r q₁)).1
          rw [hr, hl]
          simp only [e0Right, e0Left, mul_assoc])
    | ⟨(0, 2), _⟩ =>
      liftBimod
        (fun p₀ p₂ => lift2 ((β₀ p₀).2.1 * mod2 (β₂ p₂).1.1))
        (fun a b p₂ => by simp [add_mul])
        (fun p₀ a b => by simp [mod2_add, mul_add])
        (fun p₀ r p₂ => by
          have hr : β₀ (bimodRight p₀ r) = e0Right (β₀ p₀) r :=
            (β₀.map_smul ((1 : R0) ⊗ₜ[ℤ] MulOpposite.op r) p₀).trans (bimodRight_e0 _ r)
          have hl : (β₂ (bimodLeft r p₂)).1 = e0Left r (β₂ p₂).1 :=
            (congrArg Prod.fst (β₂.map_smul (r ⊗ₜ[ℤ] (1 : R0ᵐᵒᵖ)) p₂)).trans (bimodLeft_e0 r _)
          change lift2 ((β₀ (bimodRight p₀ r)).2.1 * mod2 (β₂ p₂).1.1) =
            lift2 ((β₀ p₀).2.1 * mod2 (β₂ (bimodLeft r p₂)).1.1)
          rw [hr, hl]
          simp only [e0Right, e0Left, mod2_mul, mul_assoc])
    | ⟨(0, 0), h⟩ => False.elim (by omega)
    | ⟨(0, 1), h⟩ => False.elim (by omega)
    | ⟨(0, _ + 3), h⟩ => False.elim (by omega)
    | ⟨(1, 0), h⟩ => False.elim (by omega)
    | ⟨(1, _ + 2), h⟩ => False.elim (by omega)
    | ⟨(2, _ + 1), h⟩ => False.elim (by omega)
    | ⟨(_ + 3, _), h⟩ => False.elim (by omega)

lemma mkPhi_20 (P : BimodComplex R0) (β₀ : P.X 0 →ₗ[EnvelRing R0] E0)
    (β₁ : P.X 1 →ₗ[EnvelRing R0] E0) (β₂ : P.X 2 →ₗ[EnvelRing R0] E0 × E0)
    (h : 2 + 0 = 2) (p₂ : P.X 2) (p₀ : P.X 0) :
    mkPhi P β₀ β₁ β₂ (pureTensor P h p₂ p₀) = lift2 (mod2 (β₂ p₂).1.1 * (β₀ p₀).2.2.1) := by
  unfold mkPhi pureTensor; rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]; rfl

lemma mkPhi_11 (P : BimodComplex R0) (β₀ : P.X 0 →ₗ[EnvelRing R0] E0)
    (β₁ : P.X 1 →ₗ[EnvelRing R0] E0) (β₂ : P.X 2 →ₗ[EnvelRing R0] E0 × E0)
    (h : 1 + 1 = 2) (p₁ q₁ : P.X 1) :
    mkPhi P β₀ β₁ β₂ (pureTensor P h p₁ q₁) = (β₁ p₁).1 * (β₁ q₁).1 := by
  unfold mkPhi pureTensor; rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]; rfl

lemma mkPhi_02 (P : BimodComplex R0) (β₀ : P.X 0 →ₗ[EnvelRing R0] E0)
    (β₁ : P.X 1 →ₗ[EnvelRing R0] E0) (β₂ : P.X 2 →ₗ[EnvelRing R0] E0 × E0)
    (h : 0 + 2 = 2) (p₀ : P.X 0) (p₂ : P.X 2) :
    mkPhi P β₀ β₁ β₂ (pureTensor P h p₀ p₂) = lift2 ((β₀ p₀).2.1 * mod2 (β₂ p₂).1.1) := by
  unfold mkPhi pureTensor; rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]; rfl

lemma addHom_eq_on_tensorDeg {P : BimodComplex R0} {n : ℕ} {A : Type} [AddCommGroup A]
    (F G : TensorDeg P n →+ A)
    (hpure : ∀ {p q : ℕ} (h : p + q = n) (a : P.X p) (b : P.X q),
      F (pureTensor P h a b) = G (pureTensor P h a b)) : F = G := by
  apply DirectSum.addHom_ext; rintro ⟨⟨p, q⟩, h⟩ z
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction t using TensorProduct.induction_on with
  | zero => simp [map_zero]
  | tmul a b => exact hpure h a b
  | add u v ihu ihv => simp only [Submodule.Quotient.mk_add, map_add, ihu, ihv]

end Mo499408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499408.main) := by
  intro hmain
  open Mo499408 OMA.S_mo_499408 in
  obtain ⟨P, ε, hres, hcom⟩ := hmain R0
  rcases hres with ⟨hproj, hεL, hεR, hεd, hεsurj, hex0, hexpos⟩
  rcases hcom with ⟨Δ, counit, tLeft, tRight, tDiff, lCounit, rCounit,
    _, _, _, _, _, htLeft, _, htDiff, hΔL, _, hΔd, _, _, _, hlCounit, _, hlId, _,
    _, _, _, _, _, hcounit, _, _⟩
  rw [hcounit] at hlCounit
  have := hproj 0
  have := hproj 1
  have := hproj 2
  obtain ⟨εLin, hεLin⟩ := envel_linear_of_bimod ε
    (fun r m => (hεL r m).trans (bimodLeft_r0 r _).symm)
    (fun m r => (hεR m r).trans (bimodRight_r0 _ r).symm)
  -- Backward comparison lifts β₀, β₁, β₂ to our explicit E0-resolution:
  obtain ⟨β₀, hβ₀⟩ := proj_lift_onto epsQ εLin fun x => epsQ_surjective (εLin x)
  have hβ₀_eps : ∀ x : P.X 0, epsQ (β₀ x) = ε x := fun x =>
    (LinearMap.congr_fun hβ₀ x).trans (hεLin x)
  obtain ⟨β₁, hβ₁⟩ := proj_lift_onto dQ1 (β₀.comp (P.d 0)) fun x =>
    exact_dQ1 (by rw [LinearMap.comp_apply, hβ₀_eps, hεd])
  have hβ₁_d : ∀ x : P.X 1, dQ1 (β₁ x) = β₀ (P.d 0 x) := LinearMap.congr_fun hβ₁
  obtain ⟨β₂, hβ₂⟩ := proj_lift_onto dQ2 (β₁.comp (P.d 1)) fun x =>
    exact_dQ2 (by rw [LinearMap.comp_apply, hβ₁_d, P.d_comp_d 0 x, map_zero])
  have hβ₂_d : ∀ x : P.X 2, dQ2 (β₂ x) = β₁ (P.d 1 x) := LinearMap.congr_fun hβ₂
  have hβ₂_d3 : ∀ x : P.X 3, mod2 (β₂ (P.d 2 x)).1.1 = 0 := fun x => by
    apply mod2_eq_zero_of_two_mul
    have := congrArg Prod.fst (hβ₂_d (P.d 2 x))
    rw [dQ2_fst, P.d_comp_d 1 x, map_zero] at this
    exact this
  -- Forward cycles/chains z₀, z₁, z₂, z₃ in P:
  obtain ⟨z₀, hz₀⟩ := hεsurj 1
  obtain ⟨z₁, hz₁⟩ := hex0 (bimodLeft xGen z₀ - bimodRight z₀ xGen) (by
    rw [map_sub, hεL, hεR, hz₀, mul_one, one_mul, sub_self])
  obtain ⟨z₂, hz₂⟩ := hexpos 0 (z₁ + z₁) (by
    have hL : bimodLeft xGen z₀ + bimodLeft xGen z₀ = 0 := by
      have : bimodLeft xGen z₀ + bimodLeft xGen z₀ = bimodLeft (xGen + xGen) z₀ := by
        unfold bimodLeft; rw [TensorProduct.add_tmul, add_smul]
      rw [this, xGen_add_self]; unfold bimodLeft; rw [TensorProduct.zero_tmul]
      exact zero_smul (EnvelRing R0) z₀
    have hR : bimodRight z₀ xGen + bimodRight z₀ xGen = 0 := by
      have : bimodRight z₀ xGen + bimodRight z₀ xGen = bimodRight z₀ (xGen + xGen) := by
        unfold bimodRight; rw [MulOpposite.op_add, TensorProduct.tmul_add, add_smul]
      rw [this, xGen_add_self]; unfold bimodRight; rw [MulOpposite.op_zero, TensorProduct.tmul_zero]
      exact zero_smul (EnvelRing R0) z₀
    rw [map_add, hz₁]
    calc (bimodLeft xGen z₀ - bimodRight z₀ xGen) + (bimodLeft xGen z₀ - bimodRight z₀ xGen)
        = (bimodLeft xGen z₀ + bimodLeft xGen z₀) - (bimodRight z₀ xGen + bimodRight z₀ xGen) := by
          abel
      _ = 0 := by rw [hL, hR, sub_self])
  obtain ⟨z₃, hz₃⟩ := hexpos 1 (bimodLeft xGen z₂) (by
    have hmap : P.d 1 (bimodLeft xGen z₂) = bimodLeft xGen (P.d 1 z₂) :=
      (P.d 1).map_smul _ z₂
    rw [hmap, hz₂]
    have : bimodLeft xGen (z₁ + z₁) = bimodLeft (xGen + xGen) z₁ := by
      unfold bimodLeft; rw [smul_add, TensorProduct.add_tmul, add_smul]
    rw [this, xGen_add_self]; unfold bimodLeft; rw [TensorProduct.zero_tmul]
    exact zero_smul (EnvelRing R0) z₁)
  -- Track mod-2 leading coordinate through z₀ → z₁ → z₂:
  have hm0 : mod2 (β₀ z₀).1 = 1 := by
    have : (β₀ z₀).1 = 1 := congrArg R0.a (hβ₀_eps z₀ |>.trans hz₀)
    rw [this]; rfl
  have hm1 : mod2 (β₁ z₁).1 = 1 := by
    have hd := congrArg (fun c : E0 => c.2.1) (hβ₁_d z₁)
    rw [hz₁, map_sub] at hd
    have hL : β₀ (bimodLeft xGen z₀) = e0Left xGen (β₀ z₀) :=
      (β₀.map_smul _ z₀).trans (bimodLeft_e0 _ _)
    have hR : β₀ (bimodRight z₀ xGen) = e0Right (β₀ z₀) xGen :=
      (β₀.map_smul _ z₀).trans (bimodRight_e0 _ _)
    rw [hL, hR] at hd
    simpa [dQ1, e0Left, e0Right, xGen, mod2_zero, hm0] using hd
  have hm2 : mod2 (β₂ z₂).1.1 = 1 := by
    apply mod2_eq_one_of_two_mul_eq hm1
    have hd := congrArg Prod.fst (hβ₂_d z₂)
    rw [dQ2_fst, hz₂, map_add] at hd
    exact hd
  -- Apply the Bockstein functional Φ : (P ⊗_R P)_2 →+ ZMod 4:
  let Φ : TensorDeg P 2 →+ ZMod 4 := mkPhi P β₀ β₁ β₂
  have hΦ_diff : Φ.comp (tDiff 2) = 0 := by
    refine addHom_eq_on_tensorDeg _ _ fun {p q} h a b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, htDiff h a b]
    match p, q, h with
    | 3, 0, h =>
      dsimp only [pureTensorDiff, Φ]
      rw [mkPhi_20, hβ₂_d3 a, zero_mul, map_zero]
    | 2, 1, h =>
      dsimp only [pureTensorDiff, Φ]
      have hpow : ((-1 : ℤ) ^ (1 + 1)) = 1 := rfl
      rw [hpow, one_zsmul, map_add, mkPhi_11, mkPhi_20]
      have h1 : (β₁ (P.d 1 a)).1 = 2 * (β₂ a).1.1 := by rw [← hβ₂_d a, dQ2_fst]
      have h2 : (β₀ (P.d 0 b)).2.2.1 = mod2 (β₁ b).1 := by rw [← hβ₁_d b]; rfl
      rw [h1, h2, lift2_mod2_mul]
      calc 2 * (β₂ a).1.1 * (β₁ b).1 + 2 * ((β₂ a).1.1 * (β₁ b).1)
          = (4 : ZMod 4) * ((β₂ a).1.1 * (β₁ b).1) := by ring
        _ = 0 := by have h4 : (4 : ZMod 4) = 0 := rfl; rw [h4, zero_mul]
    | 1, 2, h =>
      dsimp only [pureTensorDiff, Φ]
      have hpow : ((-1 : ℤ) ^ (0 + 1)) = -1 := rfl
      rw [hpow, neg_one_zsmul, map_add, map_neg, mkPhi_02, mkPhi_11]
      have h1 : (β₀ (P.d 0 a)).2.1 = mod2 (β₁ a).1 := by rw [← hβ₁_d a]; rfl
      have h2 : (β₁ (P.d 1 b)).1 = 2 * (β₂ b).1.1 := by rw [← hβ₂_d b, dQ2_fst]
      rw [h1, h2, lift2_mod2_mul]
      ring
    | 0, 3, h =>
      dsimp only [pureTensorDiff, Φ]
      rw [mkPhi_02, hβ₂_d3 b, mul_zero, map_zero]
    | 0, 0, h => omega
    | 0, 1, h => omega
    | 0, 2, h => omega
    | 0, _ + 4, h => omega
    | 1, 0, h => omega
    | 1, 1, h => omega
    | 1, _ + 3, h => omega
    | 2, 0, h => omega
    | 2, _ + 2, h => omega
    | 3, _ + 1, h => omega
    | _ + 4, _, h => omega
  let ψ : P.X 2 →+ ZMod 4 :=
    { toFun := fun y => lift2 (mod2 (β₂ y).1.1)
      map_zero' := by simp [mod2_zero]
      map_add' := fun u v => by simp [mod2_add] }
  have hΦ_xL : Φ.comp (tLeft xGen 2) = ψ.comp (lCounit 2) := by
    refine addHom_eq_on_tensorDeg _ _ fun {p q} h a b => ?_
    simp only [AddMonoidHom.comp_apply, htLeft xGen h a b, hlCounit h a b]
    match p, q, h with
    | 2, 0, h =>
      have hL : (β₂ (bimodLeft xGen a)).1 = e0Left xGen (β₂ a).1 :=
        (congrArg Prod.fst (β₂.map_smul _ a)).trans (bimodLeft_e0 _ _)
      dsimp only [Φ, pureLeftCounit]
      rw [mkPhi_20, hL, map_zero]
      simp [e0Left, xGen, mod2_zero]
    | 1, 1, h =>
      have hL : β₁ (bimodLeft xGen a) = e0Left xGen (β₁ a) :=
        (β₁.map_smul _ a).trans (bimodLeft_e0 _ _)
      dsimp only [Φ, pureLeftCounit]
      rw [mkPhi_11, hL, map_zero]
      simp [e0Left, xGen]
    | 0, 2, rfl =>
      have hLa : β₀ (bimodLeft xGen a) = e0Left xGen (β₀ a) :=
        (β₀.map_smul _ a).trans (bimodLeft_e0 _ _)
      have hLb : (β₂ (bimodLeft (ε a) b)).1 = e0Left (ε a) (β₂ b).1 :=
        (congrArg Prod.fst (β₂.map_smul _ b)).trans (bimodLeft_e0 _ _)
      have ha1 : (ε a).a = (β₀ a).1 := (congrArg R0.a (hβ₀_eps a)).symm
      dsimp only [Φ, pureLeftCounit, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [mkPhi_02, hLa, hLb]
      simp [e0Left, xGen, mod2_zero, mod2_mul, ha1]
    | 0, 0, h => omega
    | 0, 1, h => omega
    | 0, _ + 3, h => omega
    | 1, 0, h => omega
    | 1, _ + 2, h => omega
    | 2, _ + 1, h => omega
    | _ + 3, _, h => omega
  -- Contradiction: 0 = Φ(d₃(Δ₃ z₃)) = Φ(x · Δ₂ z₂) = ψ(z₂) = 2 in ZMod 4!
  have hzero : Φ (tLeft xGen 2 (Δ 2 z₂)) = 0 := by
    rw [← hΔL 2 xGen z₂, ← hz₃, hΔd 2 z₃]
    exact DFunLike.congr_fun hΦ_diff (Δ 3 z₃)
  have htwo : Φ (tLeft xGen 2 (Δ 2 z₂)) = 2 := by
    have := DFunLike.congr_fun hΦ_xL (Δ 2 z₂)
    simp only [AddMonoidHom.comp_apply, hlId 2 z₂] at this
    rw [this]
    change lift2 (mod2 (β₂ z₂).1.1) = 2
    rw [hm2]; rfl
  have h02 : (0 : ZMod 4) = 2 := hzero.symm.trans htwo
  cases h02
