import OMAStatements.S_mo_511026
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

-- Credit: @pankajarm

open OMA.S_mo_511026

namespace OMA.P_mo_511026

section gen
variable {R : Type} [Ring R]

theorem cm_ext {X Y : CochainComplex R} {f g : ChainMap X Y}
    (h : ∀ i x, f.f i x = g.f i x) : f = g := by
  cases f with
  | mk f1 c1 =>
    cases g with
    | mk g1 c2 =>
      have : f1 = g1 := funext fun i => LinearMap.ext (h i)
      subst this; rfl

theorem ch_ext {X Y : CochainComplex R} {f g : ChainMap X Y}
    {H1 H2 : ChainHomotopy f g} (h : ∀ i j hji x, H1.h i j hji x = H2.h i j hji x) :
    H1 = H2 := by
  cases H1 with
  | mk h1 c1 =>
    cases H2 with
    | mk h2 c2 =>
      have : h1 = h2 := funext fun i => funext fun j => funext fun hji =>
        LinearMap.ext (h i j hji)
      subst this; rfl

theorem cast_rfl (X : CochainComplex R) {i : ℤ} (h : i = i) (x : X.obj i) :
    castObj X h x = x := rfl

theorem cast_cast (X : CochainComplex R) {i j l : ℤ} (h1 : i = j) (h2 : j = l) (x : X.obj i) :
    castObj X h2 (castObj X h1 x) = castObj X (h1.trans h2) x := by subst h1; subst h2; rfl

theorem d_cast (X : CochainComplex R) {i j i' j' : ℤ} (h : i + 1 = j) (h' : i' + 1 = j')
    (hi : i = i') (hj : j = j') (x : X.obj i) :
    castObj X hj (X.d i j h x) = X.d i' j' h' (castObj X hi x) := by subst hi; subst hj; rfl

theorem d_cast_l (X : CochainComplex R) {i j j' : ℤ} (h : i + 1 = j) (h' : i + 1 = j')
    (hj : j = j') (x : X.obj i) : X.d i j' h' x = castObj X hj (X.d i j h x) := by
  subst hj; rfl

theorem map_cast {X Y : CochainComplex R} (g : ChainMap X Y) {i j : ℤ} (h : i = j)
    (x : X.obj i) : g.f j (castObj X h x) = castObj Y h (g.f i x) := by subst h; rfl

theorem h_cast {X Y : CochainComplex R} {f g : ChainMap X Y} (H : ChainHomotopy f g)
    {i j i' j' : ℤ} (hji : j + 1 = i) (hji' : j' + 1 = i') (hi : i = i') (hj : j = j')
    (x : X.obj i) : castObj Y hj (H.h i j hji x) = H.h i' j' hji' (castObj X hi x) := by
  subst hi; subst hj; rfl

theorem d_forall_iff (X : CochainComplex R) {j : ℤ} (P : X.obj j → Prop) {i i' : ℤ}
    (hi : i + 1 = j) (hi' : i' + 1 = j) :
    (∀ x, P (X.d i j hi x)) ↔ (∀ x, P (X.d i' j hi' x)) := by
  obtain rfl : i = i' := by omega
  exact Iff.rfl

theorem zcm_apply (X Y : CochainComplex R) (i : ℤ) (x : X.obj i) :
    (zeroChainMap X Y).f i x = 0 := rfl

theorem comp_apply' {X Y Z : CochainComplex R} (g : ChainMap Y Z) (f : ChainMap X Y) (i : ℤ)
    (x : X.obj i) : (compChainMap g f).f i x = g.f i (f.f i x) := rfl

theorem cofib_d {A B : CochainComplex R} (f : ChainMap A B) (i j : ℤ) (h : i + 1 = j)
    (p : (cofib f).obj i) :
    (cofib f).d i j h p = (B.d i j h p.1 + castObj B h (f.f (i + 1) p.2),
      -A.d (i + 1) (j + 1) (by omega) p.2) := by
  subst h; rfl

theorem fib_d {A B : CochainComplex R} (f : ChainMap A B) (i j : ℤ) (h : i + 1 = j)
    (p : (fib f).obj i) :
    (fib f).d i j h p = (-B.d (i - 1) (j - 1) (by omega) p.1 - castObj B (by omega) (f.f i p.2),
      A.d i j h p.2) := rfl

theorem shift_d (X : CochainComplex R) (m i j : ℤ) (h : i + 1 = j)
    (x : (shiftComplex X m).obj i) :
    (shiftComplex X m).d i j h x = koszulSign m • X.d (i + m) (j + m) (by omega) x := rfl

def isoPre {X X' Y : CochainComplex R} (e : ChainIso X X') : ChainMap X Y ≃ ChainMap X' Y where
  toFun g := compChainMap g e.invFun
  invFun g := compChainMap g e.toFun
  left_inv g := cm_ext fun i x => by
    show g.f i (e.invFun.f i (e.toFun.f i x)) = _
    rw [e.left_inv]
  right_inv g := cm_ext fun i x => by
    show g.f i (e.toFun.f i (e.invFun.f i x)) = _
    rw [e.right_inv]

def isoPost {X Y Y' : CochainComplex R} (e : ChainIso Y Y') :
    ChainMap X Y ≃ ChainMap X Y' where
  toFun g := compChainMap e.toFun g
  invFun g := compChainMap e.invFun g
  left_inv g := cm_ext fun i x => e.left_inv i (g.f i x)
  right_inv g := cm_ext fun i x => e.right_inv i (g.f i x)

def mkIso {X Y : CochainComplex R} (F : ChainMap X Y) (G : ∀ i, Y.obj i →ₗ[R] X.obj i)
    (hl : ∀ i x, G i (F.f i x) = x) (hr : ∀ i y, F.f i (G i y) = y) : ChainIso X Y where
  toFun := F
  invFun :=
    { f := G
      comm := fun i j h y => by
        conv_lhs => rw [← hl j (X.d i j h (G i y))]
        rw [← F.comm, hr] }
  left_inv := hl
  right_inv := hr

end gen

theorem ks_add (a b : ℤ) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign; split_ifs <;> omega

theorem ks_neg (a : ℤ) : koszulSign (-a) = koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

theorem ks_add_one (a : ℤ) : koszulSign (a + 1) = -koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

theorem ks_sub_one (a : ℤ) : koszulSign (a - 1) = -koszulSign a := by
  unfold koszulSign; split_ifs <;> omega

theorem ks_mul_self (a : ℤ) : koszulSign a * koszulSign a = 1 := by
  unfold koszulSign; split_ifs <;> simp

theorem ks_one : koszulSign 1 = -1 := by decide

theorem ks_neg_one : koszulSign (-1) = -1 := by decide

theorem ks_smul_eq_zero {M : Type} [AddCommGroup M] (a : ℤ) (x : M) :
    koszulSign a • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg (fun t => koszulSign a • t) h
    simp only [smul_smul, ks_mul_self, one_smul, smul_zero] at this
    exact this
  · intro h; rw [h, smul_zero]

section sph
variable {k : Type} [CommRing k]

theorem sph_d (m i j : ℤ) (h : i + 1 = j) (x : (sphereComplex k m).obj i) :
    (sphereComplex k m).d i j h x = 0 := rfl

theorem sph_zero {m i : ℤ} (h : ¬ (i + m = 0)) (x : (sphereComplex k m).obj i) : x = 0 :=
  funext fun p => absurd p.down h

def oneS (m i : ℤ) : (sphereComplex k m).obj i := fun _ => 1

def evS (m i : ℤ) (h : i + m = 0) : (sphereComplex k m).obj i →ₗ[k] k :=
  LinearMap.proj (R := k) (φ := fun _ : PLift (i + m = 0) => k) ⟨h⟩

theorem evS_apply {m i : ℤ} (h : i + m = 0) (x : (sphereComplex k m).obj i) :
    evS m i h x = x ⟨h⟩ := rfl

theorem evS_one {m i : ℤ} (h : i + m = 0) : evS (k := k) m i h (oneS m i) = 1 := rfl

def toS {M : Type} [AddCommGroup M] [Module k M] (m i : ℤ) (ψ : M →ₗ[k] k) :
    M →ₗ[k] (sphereComplex k m).obj i :=
  LinearMap.pi (fun _ => ψ)

theorem toS_apply {M : Type} [AddCommGroup M] [Module k M] (m i : ℤ) (ψ : M →ₗ[k] k) (x : M)
    (t : PLift (i + m = 0)) : toS m i ψ x t = ψ x := rfl

theorem sph_eq {m i : ℤ} (h : i + m = 0) (x : (sphereComplex k m).obj i) :
    x = x ⟨h⟩ • oneS m i :=
  funext fun _ => (mul_one _).symm

theorem cast_sph_one {m i j : ℤ} (h : i = j) :
    castObj (sphereComplex k m) h (oneS m i) = oneS m j := by subst h; rfl

theorem cast_sph_apply {m i j : ℤ} (h : i = j) (v : (sphereComplex k m).obj i)
    (t : PLift (j + m = 0)) (t' : PLift (i + m = 0)) :
    castObj (sphereComplex k m) h v t = v t' := by subst h; cases t; cases t'; rfl

theorem dual_d (X : CochainComplex k) (i j : ℤ) (h : i + 1 = j) (φ : (dualComplex X).obj i) :
    (dualComplex X).d i j h φ = (-koszulSign i) • φ.comp (X.d (-j) (-i) (by omega)) := rfl

theorem dualMap_f {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) (φ : (dualComplex B).obj i) :
    (dualMap f).f i φ = φ.comp (f.f (-i)) := rfl

theorem cast_dual (X : CochainComplex k) {i j : ℤ} (h : i = j) (φ : (dualComplex X).obj i) :
    castObj (dualComplex X) h φ = φ.comp (castObj X (by omega : -j = -i)) := by subst h; rfl

theorem phi_split {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : M × N →ₗ[k] k) (y : M) (x : N) : φ (y, x) = φ (y, 0) + φ (0, x) := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem phi_neg {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : M × N →ₗ[k] k) (x : N) : φ (0, -x) = -φ (0, x) := by
  rw [← map_neg, Prod.neg_mk, neg_zero]

def outSph (Y : CochainComplex k) (s p : ℤ) (hp : p + s = 0) :
    ChainMap (sphereComplex k s) Y ≃ {y : Y.obj p // ∀ q (h : p + 1 = q), Y.d p q h y = 0} where
  toFun g := ⟨g.f p (oneS _ _), fun q h => by rw [g.comm, sph_d, map_zero]⟩
  invFun y :=
    { f := fun i => if hi : i + s = 0 then
          (evS s i hi).smulRight
            (castObj Y (by omega : p = i) y.1) else 0
      comm := fun i j h x => by
        rw [sph_d, map_zero]
        by_cases hi : i + s = 0
        · rw [dif_pos hi, LinearMap.smulRight_apply, map_smul,
            ← d_cast Y (rfl : p + 1 = p + 1) h (by omega) (by omega), y.2 (p + 1) rfl, map_zero,
            smul_zero]
        · rw [dif_neg hi, LinearMap.zero_apply, map_zero] }
  left_inv g := cm_ext fun i x => by
    dsimp only
    by_cases hi : i + s = 0
    · rw [dif_pos hi, LinearMap.smulRight_apply, evS_apply, ← map_cast g, cast_sph_one]
      conv_rhs => rw [sph_eq hi x]
      rw [map_smul]
    · rw [sph_zero hi x, map_zero, map_zero]
  right_inv y := Subtype.ext (by
    simp only [dif_pos hp, LinearMap.smulRight_apply, evS_one, one_smul]
    rfl)

theorem outSph_symm_apply (Y : CochainComplex k) (s p : ℤ) (hp : p + s = 0)
    (y : {y : Y.obj p // ∀ q (h : p + 1 = q), Y.d p q h y = 0}) :
    ((outSph Y s p hp).symm y).f p (oneS _ _) = y.1 :=
  congrArg Subtype.val ((outSph Y s p hp).apply_symm_apply y)

def inSph (X : CochainComplex k) (s p q : ℤ) (hpq : p + 1 = q) (hq : q + s = 0) :
    ChainMap X (sphereComplex k s) ≃ {φ : X.obj q →ₗ[k] k // ∀ x, φ (X.d p q hpq x) = 0} where
  toFun g := ⟨(evS s q hq).comp (g.f q),
    fun x => by rw [LinearMap.comp_apply, ← g.comm, sph_d]; rfl⟩
  invFun φ :=
    { f := fun i => if hi : i + s = 0 then
          toS s i (φ.1.comp (castObj X (by omega : i = q))) else 0
      comm := fun i j h x => by
        rw [sph_d]
        by_cases hj : j + s = 0
        · rw [dif_pos hj]
          funext t
          rw [toS_apply, LinearMap.comp_apply, d_cast X h hpq (by omega) (by omega), φ.2]
          rfl
        · rw [dif_neg hj]; rfl }
  left_inv g := cm_ext fun i x => by
    dsimp only
    by_cases hi : i + s = 0
    · rw [dif_pos hi]
      funext t
      rw [toS_apply, LinearMap.comp_apply, LinearMap.comp_apply, evS_apply,
        map_cast g, cast_sph_apply _ _ _ t]
    · funext t; exact absurd t.down hi
  right_inv φ := Subtype.ext (LinearMap.ext fun x => by
    dsimp only
    rw [LinearMap.comp_apply, dif_pos hq]
    rfl)

def htpySph (Y : CochainComplex k) (s p q : ℤ) (hp : p + s = 0) (hqp : q + 1 = p)
    (g : ChainMap (sphereComplex k s) Y) :
    ChainHomotopy g (zeroChainMap _ _) ≃ {y : Y.obj q // Y.d q p hqp y = g.f p (oneS _ _)} where
  toFun H := ⟨H.h p q hqp (oneS _ _), by
    have := H.homotopy p q (p + 1) hqp rfl (oneS _ _)
    rw [sph_d, map_zero, add_zero, zcm_apply, sub_zero] at this
    exact this.symm⟩
  invFun y :=
    { h := fun i j hji => if hi : i + s = 0 then
          (evS s i hi).smulRight
            (castObj Y (by omega : q = j) y.1) else 0
      homotopy := fun i j l hji hil x => by
        rw [zcm_apply, sub_zero, sph_d, map_zero, add_zero]
        by_cases hi : i + s = 0
        · rw [dif_pos hi, LinearMap.smulRight_apply, evS_apply, map_smul,
            ← d_cast Y hqp hji (by omega) (by omega), y.2, ← map_cast g, cast_sph_one]
          conv_lhs => rw [sph_eq hi x]
          rw [map_smul]
        · rw [sph_zero hi x]; simp only [map_zero] }
  left_inv H := ch_ext fun i j hji x => by
    dsimp only
    by_cases hi : i + s = 0
    · rw [dif_pos hi, LinearMap.smulRight_apply, evS_apply,
        h_cast H hqp hji (by omega) (by omega), cast_sph_one]
      conv_rhs => rw [sph_eq hi x]
      rw [map_smul]
    · rw [sph_zero hi x, map_zero, map_zero]
  right_inv y := Subtype.ext (by
    simp only [dif_pos hp, LinearMap.smulRight_apply, evS_one, one_smul]
    rfl)

def fibMid {Y Z : CochainComplex k} (g : ChainMap Y Z) (m : ℤ) :
    {x : (fib g).obj (-m) // ∀ q (h : -m + 1 = q), (fib g).d (-m) q h x = 0} ≃
      Σ a : {y : Y.obj (-m) // ∀ q (h : -m + 1 = q), Y.d (-m) q h y = 0},
        {z : Z.obj (-m - 1) // Z.d (-m - 1) (-m) (by omega) z =
          (compChainMap g ((outSph Y m (-m) (by omega)).symm a)).f (-m) (oneS _ _)} where
  toFun x := ⟨⟨x.1.2, fun q h => congrArg Prod.snd (x.2 q h)⟩, ⟨-x.1.1, by
      rw [comp_apply', outSph_symm_apply]
      have h0 : -Z.d (-m - 1) (-m + 1 - 1) (by omega) x.1.1 -
          castObj Z (by omega) (g.f (-m) x.1.2) = 0 := congrArg Prod.fst (x.2 (-m + 1) rfl)
      have h1 := congrArg (castObj Z (by omega : -m + 1 - 1 = -m)) h0
      rw [map_sub, map_neg, map_zero,
        d_cast Z (by omega : -m - 1 + 1 = -m + 1 - 1) (by omega : -m - 1 + 1 = -m) rfl
          (by omega : -m + 1 - 1 = -m), cast_cast, cast_rfl, cast_rfl] at h1
      rw [map_neg]
      exact sub_eq_zero.mp h1⟩⟩
  invFun p := ⟨(-p.2.1, p.1.1), fun q h => by
    subst h
    have hz : Z.d (-m - 1) (-m) (by omega) p.2.1 = g.f (-m) p.1.1 :=
      p.2.2.trans (by rw [comp_apply', outSph_symm_apply])
    apply Prod.ext
    · show -Z.d (-m - 1) (-m + 1 - 1) (by omega) (-p.2.1) -
          castObj Z (by omega) (g.f (-m) p.1.1) = 0
      rw [← hz, d_cast_l Z (by omega : -m - 1 + 1 = -m) (by omega) (by omega : -m = -m + 1 - 1)]
      simp only [map_neg, neg_neg, sub_self]
    · exact p.1.2 _ rfl⟩
  left_inv x := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv p := Sigma.subtype_ext rfl (neg_neg _)

def fibSph {Y Z : CochainComplex k} (g : ChainMap Y Z) (m : ℤ) :
    ChainMap (sphereComplex k m) (fib g) ≃
      Σ ξ : ChainMap (sphereComplex k m) Y,
        ChainHomotopy (compChainMap g ξ) (zeroChainMap (sphereComplex k m) Z) :=
  (outSph (fib g) m (-m) (by omega)).trans <| (fibMid g m).trans <|
    (Equiv.sigmaCongrRight fun a =>
      (htpySph Z m (-m) (-m - 1) (by omega) (by omega) _).symm).trans
      (Equiv.sigmaCongrLeft (β := fun ξ : ChainMap (sphereComplex k m) Y =>
        ChainHomotopy (compChainMap g ξ) (zeroChainMap (sphereComplex k m) Z))
        (outSph Y m (-m) (by omega)).symm)

def cofibMid {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    {x : (cofib f).obj (-n) // ∀ q (h : -n + 1 = q), (cofib f).d (-n) q h x = 0} ≃
      Σ a : {y : A.obj (-n + 1) // ∀ q (h : -n + 1 + 1 = q), A.d (-n + 1) q h y = 0},
        {b : B.obj (-n) // B.d (-n) (-n + 1) (by omega) b =
          (compChainMap f ((outSph A (n - 1) (-n + 1) (by omega)).symm a)).f (-n + 1)
            (oneS _ _)} where
  toFun x := ⟨⟨x.1.2, fun q h => by
      subst h
      have : -A.d (-n + 1) (-n + 1 + 1) rfl x.1.2 = 0 := congrArg Prod.snd (x.2 (-n + 1) rfl)
      exact neg_eq_zero.mp this⟩, ⟨-x.1.1, by
      rw [comp_apply', outSph_symm_apply, map_neg]
      have h0 : B.d (-n) (-n + 1) rfl x.1.1 + castObj B rfl (f.f (-n + 1) x.1.2) = 0 :=
        congrArg Prod.fst (x.2 (-n + 1) rfl)
      rw [cast_rfl] at h0
      exact neg_eq_of_add_eq_zero_right h0⟩⟩
  invFun p := ⟨(-p.2.1, p.1.1), fun q h => by
    subst h
    have hb : B.d (-n) (-n + 1) (by omega) p.2.1 = f.f (-n + 1) p.1.1 :=
      p.2.2.trans (by rw [comp_apply', outSph_symm_apply])
    apply Prod.ext
    · show B.d (-n) (-n + 1) rfl (-p.2.1) + castObj B rfl (f.f (-n + 1) p.1.1) = 0
      rw [cast_rfl, ← hb, map_neg, neg_add_cancel]
    · show -A.d (-n + 1) (-n + 1 + 1) rfl p.1.1 = 0
      rw [p.1.2 _ rfl, neg_zero]⟩
  left_inv x := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv p := Sigma.subtype_ext rfl (neg_neg _)

def cofibSph {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    ChainMap (sphereComplex k n) (cofib f) ≃
      Σ η : ChainMap (sphereComplex k (n - 1)) A,
        ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B) :=
  (outSph (cofib f) n (-n) (by omega)).trans <| (cofibMid f n).trans <|
    (Equiv.sigmaCongrRight fun a =>
      (htpySph B (n - 1) (-n + 1) (-n) (by omega) (by omega) _).symm).trans
      (Equiv.sigmaCongrLeft (β := fun η : ChainMap (sphereComplex k (n - 1)) A =>
        ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B))
        (outSph A (n - 1) (-n + 1) (by omega)).symm)

def dualAdj (X : CochainComplex k) (n : ℤ) :
    ChainMap X (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex X) :=
  (inSph X (-n) (-(-n) - 1) (-(-n)) (by omega) (by omega)).trans <|
    (Equiv.subtypeEquivRight (q := fun y : X.obj (-(-n)) →ₗ[k] k =>
        ∀ q (h : -n + 1 = q), (dualComplex X).d (-n) q h y = 0) fun φ => by
      constructor
      · intro H q h
        apply LinearMap.ext; intro x
        show (-koszulSign (-n)) • φ (X.d (-q) (-(-n)) (by omega) x) = 0
        rw [show φ (X.d (-q) (-(-n)) (by omega) x) = 0 from
          (d_forall_iff X (fun y => φ y = 0) (by omega : -q + 1 = -(-n))
            (by omega : -(-n) - 1 + 1 = -(-n))).mpr H x, smul_zero]
      · intro H
        refine (d_forall_iff X (fun y => φ y = 0) (by omega : -(-n + 1) + 1 = -(-n))
          (by omega)).mp ?_
        intro x
        have h1 : (-koszulSign (-n)) • φ (X.d (-(-n + 1)) (-(-n)) (by omega) x) = 0 :=
          LinearMap.congr_fun (H (-n + 1) rfl) x
        rwa [neg_smul, neg_eq_zero, ks_smul_eq_zero] at h1).trans
      (outSph (dualComplex X) n (-n) (by omega)).symm

def shiftSph (X : CochainComplex k) (m s t : ℤ) (hst : t + m = s) :
    ChainMap (shiftComplex X m) (sphereComplex k s) ≃ ChainMap X (sphereComplex k t) :=
  (inSph (shiftComplex X m) s (-s - 1) (-s) (by omega) (by omega)).trans <|
    (Equiv.subtypeEquivRight (q := fun φ : X.obj (-s + m) →ₗ[k] k =>
        ∀ x, φ (X.d (-s - 1 + m) (-s + m) (by omega) x) = 0) fun φ =>
        forall_congr' fun x => by
          constructor
          · intro H
            have h2 : koszulSign m • φ (X.d (-s - 1 + m) (-s + m) (by omega) x) = 0 :=
              (map_zsmul φ _ _).symm.trans H
            exact (ks_smul_eq_zero _ _).mp h2
          · intro H
            exact (map_zsmul φ (koszulSign m) _).trans (by rw [H, smul_zero])).trans
      (inSph X t (-s - 1 + m) (-s + m) (by omega) (by omega)).symm

theorem cneg_fst {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) (j : ℤ)
    (p : (cofib f).obj j) : (-p).1 = -p.1 := rfl

theorem cneg_snd {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) (j : ℤ)
    (p : (cofib f).obj j) : (-p).2 = -p.2 := rfl

def F1a {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) :
    (dualComplex (cofib f)).obj i →ₗ[k] (fib (dualMap f)).obj i :=
  LinearMap.prod ((-koszulSign i) • LinearMap.lcomp k k
      ((LinearMap.inr k (B.obj (-i)) (A.obj (-i + 1))).comp
        (castObj A (by omega : -(i - 1) = -i + 1))))
    (LinearMap.lcomp k k (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1))))

def G1a {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) :
    (fib (dualMap f)).obj i →ₗ[k] (dualComplex (cofib f)).obj i :=
  (LinearMap.lcomp k k (LinearMap.fst k (B.obj (-i)) (A.obj (-i + 1)))).comp
      (LinearMap.snd k (A.obj (-(i - 1)) →ₗ[k] k) (B.obj (-i) →ₗ[k] k)) +
    (-koszulSign i) • ((LinearMap.lcomp k k ((castObj A (by omega : -i + 1 = -(i - 1))).comp
      (LinearMap.snd k (B.obj (-i)) (A.obj (-i + 1))))).comp
        (LinearMap.fst k (A.obj (-(i - 1)) →ₗ[k] k) (B.obj (-i) →ₗ[k] k)))

def iso1a {A B : CochainComplex k} (f : ChainMap A B) :
    ChainIso (dualComplex (cofib f)) (fib (dualMap f)) :=
  mkIso
    { f := F1a f
      comm := fun i j h φ => by
        subst h
        apply Prod.ext
        · rw [fib_d]
          dsimp only
          rw [cast_dual]
          apply LinearMap.ext; intro a
          change B.obj (-i) × A.obj (-i + 1) →ₗ[k] k at φ
          show -((-koszulSign (i - 1)) • ((-koszulSign i) • φ (0, castObj A
              (by omega : -(i - 1) = -i + 1) (A.d (-(i + 1 - 1)) (-(i - 1)) (by omega) a)))) -
              φ (f.f (-i) (castObj A (by omega : -(i + 1 - 1) = -i) a), 0) =
            (-koszulSign (i + 1)) • ((-koszulSign i) • φ ((cofib f).d (-(i + 1)) (-i) (by omega)
              (0, castObj A (by omega : -(i + 1 - 1) = -(i + 1) + 1) a)))
          erw [cofib_d]
          dsimp only
          rw [map_zero, zero_add,
            d_cast A (by omega : -(i + 1 - 1) + 1 = -(i - 1)) (by omega : -(i + 1) + 1 + 1 = -i + 1)
              (by omega : -(i + 1 - 1) = -(i + 1) + 1) (by omega : -(i - 1) = -i + 1),
            ← map_cast f, cast_cast, ks_sub_one, ks_add_one]
          conv_rhs => rw [phi_split φ]
          rw [phi_neg]
          simp only [neg_neg, smul_smul, mul_neg, ks_mul_self, neg_smul, one_smul, smul_add,
            smul_neg]
          abel
        · rw [fib_d]
          dsimp only
          apply LinearMap.ext; intro b
          change B.obj (-i) × A.obj (-i + 1) →ₗ[k] k at φ
          show (-koszulSign i) • φ (B.d (-(i + 1)) (-i) (by omega) b, 0) =
            (-koszulSign i) • φ ((cofib f).d (-(i + 1)) (-i) (by omega) (b, 0))
          erw [cofib_d]
          dsimp only
          simp only [map_zero, add_zero, neg_zero] }
    (G1a f)
    (fun i (φ : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) => LinearMap.ext fun x => by
      change B.obj (-i) × A.obj (-i + 1) at x
      show φ (x.1, 0) + (-koszulSign i) • ((-koszulSign i) • φ (0, castObj A
        (by omega : -(i - 1) = -i + 1) (castObj A (by omega : -i + 1 = -(i - 1)) x.2))) = φ x
      rw [cast_cast, cast_rfl, smul_smul, neg_mul_neg, ks_mul_self, one_smul, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add])
    (fun i (p : (A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k)) => Prod.ext
      (LinearMap.ext fun a => by
        change A.obj (-(i - 1)) at a
        show (-koszulSign i) • (p.2 0 + (-koszulSign i) • p.1 (castObj A
          (by omega : -i + 1 = -(i - 1)) (castObj A (by omega : -(i - 1) = -i + 1) a))) = p.1 a
        rw [map_zero, zero_add, cast_cast, cast_rfl, smul_smul, neg_mul_neg, ks_mul_self,
          one_smul])
      (LinearMap.ext fun b => by
        change B.obj (-i) at b
        show p.2 b + (-koszulSign i) • p.1 (castObj A (by omega : -i + 1 = -(i - 1)) 0) = p.2 b
        rw [map_zero, map_zero, smul_zero, add_zero]))

def F1b {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) :
    (fib f).obj i →ₗ[k] (shiftComplex (cofib f) (-1)).obj i :=
  LinearMap.prodMap (castObj B (by omega : i - 1 = i + -1)) (castObj A (by omega : i = i + -1 + 1))

def G1b {A B : CochainComplex k} (f : ChainMap A B) (i : ℤ) :
    (shiftComplex (cofib f) (-1)).obj i →ₗ[k] (fib f).obj i :=
  LinearMap.prodMap (castObj B (by omega : i + -1 = i - 1)) (castObj A (by omega : i + -1 + 1 = i))

def iso1b {A B : CochainComplex k} (f : ChainMap A B) :
    ChainIso (fib f) (shiftComplex (cofib f) (-1)) :=
  mkIso
    { f := F1b f
      comm := fun i j h x => by
        change B.obj (i - 1) × A.obj i at x
        apply Prod.ext
        · show (koszulSign (-1) • (cofib f).d (i + -1) (j + -1) (by omega)
              ((castObj B (by omega : i - 1 = i + -1) x.1, castObj A (by omega : i = i + -1 + 1) x.2) :
                (cofib f).obj (i + -1))).1 =
            castObj B (by omega : j - 1 = j + -1)
              (-B.d (i - 1) (j - 1) (by omega) x.1 - castObj B (by omega : i = j - 1) (f.f i x.2))
          rw [ks_neg_one, neg_one_zsmul, cneg_fst]; erw [cofib_d]
          dsimp only
          rw [map_sub, map_neg, d_cast B (by omega : i - 1 + 1 = j - 1)
            (by omega : i + -1 + 1 = j + -1) (by omega : i - 1 = i + -1)
            (by omega : j - 1 = j + -1), map_cast f, cast_cast, cast_cast]
          abel
        · show (koszulSign (-1) • (cofib f).d (i + -1) (j + -1) (by omega)
              ((castObj B (by omega : i - 1 = i + -1) x.1, castObj A (by omega : i = i + -1 + 1) x.2) :
                (cofib f).obj (i + -1))).2 =
            castObj A (by omega : j = j + -1 + 1) (A.d i j h x.2)
          rw [ks_neg_one, neg_one_zsmul, cneg_snd]; erw [cofib_d]
          dsimp only
          rw [neg_neg, d_cast A h (by omega : i + -1 + 1 + 1 = j + -1 + 1)
            (by omega : i = i + -1 + 1) (by omega : j = j + -1 + 1)] }
    (G1b f)
    (fun i x => by
      change B.obj (i - 1) × A.obj i at x
      show (castObj B (by omega : i + -1 = i - 1) (castObj B (by omega : i - 1 = i + -1) x.1),
        castObj A (by omega : i + -1 + 1 = i) (castObj A (by omega : i = i + -1 + 1) x.2)) = x
      rw [cast_cast, cast_cast, cast_rfl, cast_rfl])
    (fun i x => by
      change B.obj (i + -1) × A.obj (i + -1 + 1) at x
      show (castObj B (by omega : i - 1 = i + -1) (castObj B (by omega : i + -1 = i - 1) x.1),
        castObj A (by omega : i = i + -1 + 1) (castObj A (by omega : i + -1 + 1 = i) x.2)) = x
      rw [cast_cast, cast_cast, cast_rfl, cast_rfl])

def F1c (A : CochainComplex k) (m i : ℤ) :
    (dualComplex (shiftComplex A m)).obj i →ₗ[k] (shiftComplex (dualComplex A) (-m)).obj i :=
  koszulSign (m * i) • LinearMap.lcomp k k (castObj A (by omega : -(i + -m) = -i + m))

def G1c (A : CochainComplex k) (m i : ℤ) :
    (shiftComplex (dualComplex A) (-m)).obj i →ₗ[k] (dualComplex (shiftComplex A m)).obj i :=
  koszulSign (m * i) • LinearMap.lcomp k k (castObj A (by omega : -i + m = -(i + -m)))

def iso1c (A : CochainComplex k) (m : ℤ) :
    ChainIso (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) :=
  mkIso
    { f := F1c A m
      comm := fun i j h φ => by
        subst h
        change A.obj (-i + m) →ₗ[k] k at φ
        apply LinearMap.ext; intro a
        change A.obj (-(i + 1 + -m)) at a
        show koszulSign (-m) • ((-koszulSign (i + -m)) • (koszulSign (m * i) •
            φ (castObj A (by omega : -(i + -m) = -i + m)
              (A.d (-(i + 1 + -m)) (-(i + -m)) (by omega) a)))) =
          koszulSign (m * (i + 1)) • ((-koszulSign i) • φ (koszulSign m •
            A.d (-(i + 1) + m) (-i + m) (by omega)
              (castObj A (by omega : -(i + 1 + -m) = -(i + 1) + m) a)))
        rw [d_cast A (by omega) (by omega) (by omega : -(i + 1 + -m) = -(i + 1) + m)
          (by omega : -(i + -m) = -i + m), map_zsmul]
        simp only [smul_smul]
        congr 1
        rw [mul_add, mul_one, ks_add, ks_add, ks_neg]
        ring }
    (G1c A m)
    (fun i (φ : A.obj (-i + m) →ₗ[k] k) => LinearMap.ext fun x => by
      change A.obj (-i + m) at x
      show koszulSign (m * i) • (koszulSign (m * i) • φ (castObj A (by omega : -(i + -m) = -i + m)
        (castObj A (by omega : -i + m = -(i + -m)) x))) = φ x
      rw [cast_cast, cast_rfl, smul_smul, ks_mul_self, one_smul])
    (fun i (ψ : A.obj (-(i + -m)) →ₗ[k] k) => LinearMap.ext fun x => by
      change A.obj (-(i + -m)) at x
      show koszulSign (m * i) • (koszulSign (m * i) • ψ (castObj A (by omega : -i + m = -(i + -m))
        (castObj A (by omega : -(i + -m) = -i + m) x))) = ψ x
      rw [cast_cast, cast_rfl, smul_smul, ks_mul_self, one_smul])

def twoB {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    ChainMap (cofib f) (sphereComplex k (-n)) ≃
      Σ ξ : ChainMap (sphereComplex k n) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k n) (dualComplex A)) :=
  (dualAdj (cofib f) n).trans ((isoPost (iso1a f)).trans (fibSph (dualMap f) n))

def iso4a {A : CochainComplex k} (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (cofib f₀) (shiftComplex A 1) :=
  mkIso
    { f := fun i => { toFun := fun x => x.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      comm := fun i j h x => by
        change (zeroComplex k).obj i × A.obj (i + 1) at x
        show koszulSign 1 • A.d (i + 1) (j + 1) (by omega) x.2 = ((cofib f₀).d i j h x).2
        erw [cofib_d]; rw [ks_one, neg_one_zsmul] }
    (fun i => { toFun := fun a => ((0 : (zeroComplex k).obj i), a), map_add' := fun _ _ => Prod.ext (funext fun e => e.elim) rfl, map_smul' := fun _ _ => Prod.ext (funext fun e => e.elim) rfl })
    (fun i x => Prod.ext (funext fun e => e.elim) rfl)
    (fun i x => rfl)

def iso4c {A : CochainComplex k} (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (fib f₀) A :=
  mkIso
    { f := fun i => { toFun := fun x => x.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      comm := fun i j h x => rfl }
    (fun i => { toFun := fun a => ((0 : (zeroComplex k).obj (i - 1)), a), map_add' := fun _ _ => Prod.ext (funext fun e => e.elim) rfl, map_smul' := fun _ _ => Prod.ext (funext fun e => e.elim) rfl })
    (fun i x => Prod.ext (funext fun e => e.elim) rfl)
    (fun i x => rfl)

def iso5b {B : CochainComplex k} (g₀ : ChainMap (zeroComplex k) B) :
    ChainIso (cofib g₀) B :=
  mkIso
    { f := fun i => { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      comm := fun i j h x => by
        change B.obj i × (zeroComplex k).obj (i + 1) at x
        have hx : x.2 = 0 := funext fun e => e.elim
        show B.d i j h x.1 = ((cofib g₀).d i j h x).1
        erw [cofib_d]
        show B.d i j h x.1 = B.d i j h x.1 + castObj B h (g₀.f (i + 1) x.2)
        rw [hx, map_zero, map_zero, add_zero] }
    (fun i => { toFun := fun b => (b, (0 : (zeroComplex k).obj (i + 1))), map_add' := fun _ _ => Prod.ext rfl (funext fun e => e.elim), map_smul' := fun _ _ => Prod.ext rfl (funext fun e => e.elim) })
    (fun i x => Prod.ext rfl (funext fun e => e.elim))
    (fun i x => rfl)

theorem y_cast_q {R : Type} [Ring R] {M N : CochainComplex R} {c : ℤ}
    (φ : ∀ (p q : ℤ), PLift (p + c = q) → M.obj p →ₗ[R] N.obj q) (p q q' : ℤ)
    (h : PLift (p + c = q)) (h' : PLift (p + c = q')) (e : q = q') (x : M.obj p) :
    φ p q' h' x = castObj N e (φ p q h x) := by subst e; cases h; cases h'; rfl

theorem y_cast_p {R : Type} [Ring R] {M N : CochainComplex R} {c : ℤ}
    (φ : ∀ (p q : ℤ), PLift (p + c = q) → M.obj p →ₗ[R] N.obj q) (p p' q : ℤ)
    (h : PLift (p + c = q)) (h' : PLift (p' + c = q)) (e : p = p') (x : M.obj p) :
    φ p' q h' (castObj M e x) = φ p q h x := by subst e; cases h; cases h'; rfl

def homMid (k R : Type) [CommRing k] [Ring R] [Algebra k R] (M N : CochainComplex R) (m : ℤ) :
    {y : ∀ (p q : ℤ), PLift (p + -m = q) → M.obj p →ₗ[R] N.obj q //
      ∀ q (h : -m + 1 = q), (homComplex k M N).d (-m) q h y = 0} ≃
      ChainMap (shiftComplex M m) N where
  toFun y :=
    { f := fun i => y.1 (i + m) i ⟨by omega⟩
      comm := fun i j h x => by
        obtain ⟨Y, hY⟩ := y
        change M.obj (i + m) at x
        have H : N.d (i + m + -m) j (by omega) (Y (i + m) (i + m + -m) ⟨rfl⟩ x) -
            koszulSign (-m) • Y (i + m + 1) j ⟨by omega⟩ (M.d (i + m) (i + m + 1) rfl x) = 0 :=
          LinearMap.congr_fun (congrFun (congrFun (congrFun (hY (-m + 1) rfl) (i + m)) j)
            ⟨by omega⟩) x
        rw [y_cast_q Y (i + m) i (i + m + -m) ⟨by omega⟩ ⟨rfl⟩ (by omega) x,
          ← d_cast N h (by omega) (by omega) rfl, cast_rfl, ks_neg] at H
        show N.d i j h (Y (i + m) i _ x) =
          Y (j + m) j _ (koszulSign m • M.d (i + m) (j + m) (by omega) x)
        rw [map_zsmul, d_cast_l M (rfl : i + m + 1 = i + m + 1) _ (by omega : i + m + 1 = j + m),
          y_cast_p Y (i + m + 1) (j + m) j ⟨by omega⟩ ⟨by omega⟩ (by omega)]
        exact sub_eq_zero.mp H }
  invFun g := ⟨fun p q hpq =>
      (g.f q).comp (castObj M (by have := hpq.down; omega : p = q + m)), fun q h => by
    subst h
    obtain ⟨gf, gcomm⟩ := g
    change ∀ i, M.obj (i + m) →ₗ[R] N.obj i at gf
    funext p q' hpq
    apply LinearMap.ext
    intro x
    have hq := hpq.down
    have c1 : N.d (p + -m) q' (by omega) (gf (p + -m) (castObj M (by omega : p = p + -m + m) x)) =
        gf q' (koszulSign m • M.d (p + -m + m) (q' + m) (by omega)
          (castObj M (by omega : p = p + -m + m) x)) := gcomm _ _ _ _
    show N.d (p + -m) q' _ (gf (p + -m) (castObj M _ x)) -
      koszulSign (-m) • gf q' (castObj M _ (M.d p (p + 1) rfl x)) = 0
    rw [c1, map_zsmul, ks_neg, d_cast M (rfl : p + 1 = p + 1)
      (by omega : p + -m + m + 1 = q' + m) (by omega : p = p + -m + m)
      (by omega : p + 1 = q' + m), sub_self]⟩
  left_inv y := Subtype.ext (funext fun p => funext fun q => funext fun hpq =>
    LinearMap.ext fun x => y_cast_p y.1 p (q + m) q hpq _ _ x)
  right_inv g := cm_ext fun i x => rfl

def homAdj (k R : Type) [CommRing k] [Ring R] [Algebra k R] (M N : CochainComplex R) (m : ℤ) :
    ChainMap (sphereComplex k m) (homComplex k M N) ≃ ChainMap (shiftComplex M m) N :=
  (outSph (homComplex k M N) m (-m) (by omega)).trans (homMid k R M N m)

section six
variable [Nontrivial k]

theorem part6i (n : ℤ) :
    ∃ ω : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) ∧
      IsEmpty (ChainHomotopy (compChainMap ω (cofibInl _)) (zeroChainMap _ _)) := by
  refine ⟨{ f := fun i => { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, comm := fun i j h x => ?_ }, ⟨fun H => ?_⟩,
    ⟨fun H => ?_⟩⟩
  · erw [cofib_d]
    show (0 : (sphereComplex k (-n)).obj j) = (sphereComplex k (-n)).d i j h x.1 +
      castObj (sphereComplex k (-n)) h
        ((zeroChainMap (zeroComplex k) (sphereComplex k (-n))).f (i + 1) x.2)
    rw [sph_d, zcm_apply, map_zero, add_zero]
  · have hz : ∀ v : (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).obj (n + 1),
        v = 0 := fun v => Prod.ext (sph_zero (by omega) _) (funext fun e => e.elim)
    have h2 : ∀ v, H.h (n + 1) n rfl v = 0 := fun v => by rw [hz v, map_zero]
    have := H.homotopy n (n - 1) (n + 1) (by omega) rfl
      (((fun _ => (1 : k)), 0) :
        (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).obj n)
    rw [sph_d, zero_add] at this; erw [zcm_apply] at this; rw [sub_zero, h2] at this
    exact (one_ne_zero : (1 : k) ≠ 0) (congrFun this ⟨by omega⟩)
  · have := H.homotopy n (n - 1) (n + 1) (by omega) rfl
      ((fun _ => (1 : k)) : (sphereComplex k (-n)).obj n)
    rw [sph_d, zero_add] at this; erw [zcm_apply] at this; rw [sub_zero] at this; erw [sph_d] at this; rw [map_zero] at this
    exact (one_ne_zero : (1 : k) ≠ 0) (congrFun this ⟨by omega⟩)

theorem part6ii (n : ℤ) :
    ∀ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex (sphereComplex k (-n))),
      ξ = zeroChainMap _ _ := by
  intro ξ
  apply cm_ext
  intro i x
  apply LinearMap.ext
  intro v
  by_cases hi : i + (n - 1) = 0
  · rw [sph_zero (m := -n) (i := -i) (by omega) v]
    exact (LinearMap.map_zero (ξ.f i x)).trans (LinearMap.map_zero _).symm
  · rw [sph_zero hi x, map_zero, map_zero]

theorem part6iii (n : ℤ) :
    ∀ ω : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      ω = zeroChainMap _ _ := by
  intro ω
  apply cm_ext
  intro i x
  by_cases hi : i + -n = 0
  · have : x = 0 := Prod.ext (funext fun e => e.elim) (sph_zero (by omega) _)
    rw [this, map_zero, map_zero]
  · exact (sph_zero hi _).trans (sph_zero hi _).symm

theorem part6iv (n : ℤ) :
    ∃ ω : ChainMap (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) := by
  refine ⟨fibProj _, ⟨fun H => ?_⟩⟩
  have hz : ∀ v : (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k))).obj (n + 1),
      v = 0 := fun v => Prod.ext (funext fun e => e.elim) (sph_zero (by omega) _)
  have h2 : ∀ v, H.h (n + 1) n rfl v = 0 := fun v => by rw [hz v, map_zero]
  have := H.homotopy n (n - 1) (n + 1) (by omega) rfl
    (((0 : (zeroComplex k).obj (n - 1)), (fun _ => (1 : k))) :
      (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k))).obj n)
  rw [sph_d, zero_add] at this; erw [zcm_apply] at this; rw [sub_zero, h2] at this
  exact (one_ne_zero : (1 : k) ≠ 0) (congrFun this ⟨by omega⟩)

end six

end sph

end OMA.P_mo_511026

theorem OMA.solution : type_of% @OMA.S_mo_511026.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B f
    exact ⟨⟨OMA.P_mo_511026.iso1a f, fun i φ => rfl⟩, ⟨OMA.P_mo_511026.iso1b f⟩,
      fun m => ⟨OMA.P_mo_511026.iso1c A m⟩⟩
  · intro k _ n A B f
    exact ⟨⟨OMA.P_mo_511026.dualAdj A n⟩, ⟨OMA.P_mo_511026.twoB f n⟩⟩
  · intro k _ n A B f
    refine ⟨⟨(OMA.P_mo_511026.isoPre (OMA.P_mo_511026.iso1b f)).trans
      ((OMA.P_mo_511026.shiftSph (cofib f) (-1) (-n) (-(n - 1)) (by omega)).trans
        (OMA.P_mo_511026.twoB f (n - 1)))⟩, ?_⟩
    rw [show (1 : ℤ) - n = -(n - 1) by ring]
    exact ⟨OMA.P_mo_511026.twoB f (n - 1)⟩
  · intro k _ n A f₀
    exact ⟨⟨OMA.P_mo_511026.iso4a f₀⟩,
      ⟨(OMA.P_mo_511026.isoPre (OMA.P_mo_511026.iso4a f₀)).trans
        (OMA.P_mo_511026.shiftSph A 1 (-n) (-(n + 1)) (by omega))⟩,
      ⟨OMA.P_mo_511026.iso4c f₀⟩, ⟨OMA.P_mo_511026.isoPre (OMA.P_mo_511026.iso4c f₀)⟩⟩
  · intro k _ n A B f g₀
    exact ⟨⟨OMA.P_mo_511026.cofibSph f n⟩, ⟨OMA.P_mo_511026.iso5b g₀⟩⟩
  · intro k R _ _ _ M N m
    exact ⟨OMA.P_mo_511026.homAdj k R M N m⟩
  · intro k _ _ n
    exact ⟨OMA.P_mo_511026.part6i n, OMA.P_mo_511026.part6ii n, OMA.P_mo_511026.part6iii n,
      OMA.P_mo_511026.part6iv n⟩
