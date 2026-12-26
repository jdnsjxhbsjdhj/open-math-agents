import OMAStatements.S_mo_383306
import Mathlib

namespace OMA_Helpers

open CategoryTheory Opposite Polynomial

universe w u v

lemma root1 {R : Type*} [CommRing R] (l : ℕ) (hl : IsUnit (l : R)) (a : R)
    (ha : IsNilpotent (1 - a)) : ∃! r : R, IsNilpotent (1 - r) ∧ r ^ l = a := by
  have h := existsUnique_nilpotent_sub_and_aeval_eq_zero (R := R) (S := R)
    (P := X ^ l - C a) (x := 1) (by simpa using ha) (by simpa [derivative_X_pow] using hl)
  simpa [sub_eq_zero] using h

section tower
variable {O : Type*} [CommRing O] {R : ℕ → Type*} [∀ n, CommRing (R n)]
  (p : ∀ n, R (n + 1) →+* R n) (q : ∀ n, O →+* R n)
  (sq : ∀ n (x y : R (n + 1)), p n x = 0 → p n y = 0 → x * y = 0)
  (qp : ∀ n x, p n (q (n + 1) x) = q n x)
  (lim : ∀ x : ∀ n, R n, (∀ n, p n (x (n + 1)) = x n) → ∃! y : O, ∀ n, q n y = x n)

include sq qp in
lemma nil (a : O) (h : q 0 a = 0) (n : ℕ) : IsNilpotent (q n a) := by
  induction n with
  | zero => rw [h]; exact IsNilpotent.zero
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : p n (q (n + 1) a ^ k) = 0 := by rw [map_pow, qp, hk]
    exact ⟨k + k, by rw [pow_add]; exact sq n _ _ h1 h1⟩

include qp lim in
lemma inj (a b : O) (h : ∀ n, q n a = q n b) : a = b :=
  (lim (fun n => q n b) (fun n => qp n b)).unique h (fun _ => rfl)

include sq qp lim in
lemma root (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : O)) (x : Oˣ) (hx : q 0 x = 1) :
    ∃! y : Oˣ, q 0 y = 1 ∧ y ^ l = x := by
  have hun : ∀ n, IsUnit (l : R n) := fun n => by simpa using hu.map (q n)
  have hn : ∀ (y : O), q 0 y = 1 → ∀ n, IsNilpotent (1 - q n y) := fun y hy n => by
    simpa using nil p q sq qp (1 - y) (by simp [hy]) n
  have H := fun n => root1 l (hun n) (q n x) (hn x hx n)
  choose r hr hr' using H
  obtain ⟨y, hy, -⟩ := lim r (fun n => hr' n _ ⟨by
    simpa using (hr (n + 1)).1.map (p n), by
    rw [← map_pow, (hr (n + 1)).2, qp]⟩)
  have hyl : y ^ l = x := inj p q qp lim _ _ (fun n => by rw [map_pow, hy, (hr n).2])
  have hyu : IsUnit y := (isUnit_pow_iff hl.ne').1 (hyl ▸ x.isUnit)
  refine ⟨hyu.unit, ⟨?_, Units.ext (by simpa using hyl)⟩, ?_⟩
  · change q 0 y = 1
    rw [hy]
    exact (hr' 0 1 ⟨by simp, by simp [hx]⟩).symm
  · rintro z ⟨hz, hz'⟩
    refine Units.ext (inj p q qp lim _ _ (fun n => ?_))
    change q n z = q n y
    rw [hy]
    exact hr' n _ ⟨hn _ hz n, by rw [← map_pow, ← hz']; simp⟩

include sq qp lim in
lemma unit_of (a : O) (h : q 0 a = 1) : IsUnit a := by
  have hn : ∀ n, IsUnit (q n a) := fun n => by
    have := (nil p q sq qp (1 - a) (by simp [h]) n).isUnit_one_sub
    simpa using this
  choose b hb using fun n => (hn n).exists_right_inv
  obtain ⟨y, hy, -⟩ := lim b (fun n => by
    have h1 := congrArg (p n) (hb (n + 1))
    rw [map_mul, qp, map_one] at h1
    exact (hn n).mul_left_cancel (h1.trans (hb n).symm))
  exact IsUnit.of_mul_eq_one y (inj p q qp lim _ _ (fun n => by rw [map_mul, hy, hb, map_one]))

include lim in
lemma lift (hp : ∀ n, Function.Surjective (p n)) (a : R 0) : ∃ y, q 0 y = a := by
  choose s hs using hp
  obtain ⟨y, hy, -⟩ := lim (fun n => Nat.rec a (fun n x => s n x) n) (fun n => hs n _)
  exact ⟨y, hy 0⟩

include sq qp lim in
lemma liftUnit (hp : ∀ n, Function.Surjective (p n)) (a : (R 0)ˣ) :
    ∃ y : Oˣ, q 0 y = a := by
  obtain ⟨y, hy⟩ := lift p q lim hp a
  obtain ⟨z, hz⟩ := lift p q lim hp (a⁻¹ : (R 0)ˣ)
  have := unit_of p q sq qp lim (y * z) (by simp [hy, hz])
  exact ⟨(isUnit_of_mul_isUnit_left this).unit, hy⟩
end tower

section ext
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
open Abelian

lemma comp_nsmul' {X Y Z : A} {n : ℕ} (x : Ext X Y n) (f : Y ⟶ Z) (l : ℕ) :
    x.comp (Ext.mk₀ (l • f)) (add_zero n) = l • x.comp (Ext.mk₀ f) (add_zero n) := by
  induction l with
  | zero => simp
  | succ l ih => rw [succ_nsmul, succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih]

lemma nsmul_comp' {X Y Z : A} {n m k : ℕ} (x : Ext X Y n) (y : Ext Y Z m) (h : n + m = k)
    (l : ℕ) : (l • x).comp y h = l • x.comp y h :=
  map_nsmul (y.postcomp X h) l x

lemma nsmul_zero' {Q Y : A} {l : ℕ} (hQ : l • 𝟙 Q = 0) {n : ℕ} (x : Ext Q Y n) : l • x = 0 := by
  have h : l • Ext.mk₀ (𝟙 Q) = 0 := by
    have := map_nsmul (Ext.addEquiv₀ (X := Q) (Y := Q)).symm l (𝟙 Q)
    rw [hQ, map_zero] at this
    simpa using this.symm
  rw [← Ext.mk₀_id_comp x, ← nsmul_comp', h, Ext.zero_comp]

variable {S : ShortComplex A} (hS : S.ShortExact) (l : ℕ) (r : S.X₁ ⟶ S.X₁) (hr : l • r = 𝟙 _)
include hr
lemma tf {Q : A} {n : ℕ} (x : Ext Q S.X₁ n) (h : l • x = 0) : x = 0 := by
  rw [← Ext.comp_mk₀_id x, ← hr, comp_nsmul', ← nsmul_comp', h, Ext.zero_comp]

lemma dv {Q : A} {n : ℕ} (x : Ext Q S.X₁ n) : ∃ y, x = l • y :=
  ⟨x.comp (Ext.mk₀ r) (add_zero n), by rw [← comp_nsmul', hr, Ext.comp_mk₀_id]⟩

include hS
lemma bij (Q : A) (hQ : l • 𝟙 Q = 0) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ S.g).postcomp Q (add_zero n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ Q hS x hx
    rw [tf l r hr y (nsmul_zero' hQ y), Ext.zero_comp]
  · intro z
    exact Ext.covariant_sequence_exact₃ Q hS z rfl (tf l r hr _ (nsmul_zero' hQ _))

lemma tors (Q : A) (n : ℕ) (z : Ext Q S.X₃ n) (hz : l • z = 0) :
    ∃ w : Ext Q S.X₂ n, l • w = 0 ∧ w.comp (Ext.mk₀ S.g) (add_zero n) = z := by
  obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₃ Q hS z rfl
    (tf l r hr _ (by rw [← nsmul_comp', hz, Ext.zero_comp]))
  obtain ⟨k, hk⟩ := Ext.covariant_sequence_exact₂ Q hS (l • w) (by rw [nsmul_comp', hz])
  obtain ⟨k, rfl⟩ := dv l r hr k
  refine ⟨w - k.comp (Ext.mk₀ S.f) (add_zero n), ?_, ?_⟩
  · rw [nsmul_sub, ← hk, nsmul_comp', sub_self]
  · rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, Ext.comp_assoc_of_third_deg_zero]
    simp

lemma modl (Q : A) (n : ℕ) (x : Ext Q S.X₂ n) (z : Ext Q S.X₃ n)
    (hz : x.comp (Ext.mk₀ S.g) (add_zero n) = l • z) : ∃ w, x = l • w := by
  obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₃ Q hS z rfl
    (tf l r hr _ (by
      rw [← nsmul_comp', ← hz, Ext.comp_assoc_of_second_deg_zero]; simp))
  obtain ⟨k, hk⟩ := Ext.covariant_sequence_exact₂ Q hS (x - l • w) (by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, nsmul_comp', hz]; simp)
  obtain ⟨k, rfl⟩ := dv l r hr k
  refine ⟨w + k.comp (Ext.mk₀ S.f) (add_zero n), ?_⟩
  rw [nsmul_add, ← nsmul_comp', hk]; abel
end ext

section sheaf
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

lemma exists_r {F G : Sheaf J AddCommGrpCat.{u}} (f : F ⟶ G) (l : ℕ)
    (H : ∀ U (x : F.obj.obj U), f.hom.app U x = 0 →
      ∃! y : F.obj.obj U, f.hom.app U y = 0 ∧ l • y = x) :
    ∃ r : Limits.kernel f ⟶ Limits.kernel f, l • r = 𝟙 _ := by
  let i := Limits.kernel.ι f
  have hi : ∀ U (x : (Limits.kernel f).obj.obj U), f.hom.app U (i.hom.app U x) = 0 := by
    intro U x
    have h : i ≫ f = 0 := Limits.kernel.condition f
    have h2 := congrArg (fun g => g.hom.app U) h
    exact ConcreteCategory.congr_hom h2 x
  choose s hs hs' using fun U x => H U _ (hi U x)
  let ρ : Limits.kernel f ⟶ F := ⟨{
    app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (s U) (fun a b => (hs' U _ _ ⟨by
      rw [map_add, (hs U a).1, (hs U b).1, add_zero], by
      rw [nsmul_add, (hs U a).2, (hs U b).2, map_add]⟩).symm))
    naturality := by
      intro U V g
      ext x
      refine (hs' V _ _ ⟨?_, ?_⟩).symm
      · have := NatTrans.naturality_apply f.hom g (s U x)
        refine this.trans ?_
        rw [(hs U x).1, map_zero]
      · have := NatTrans.naturality_apply i.hom g x
        refine Eq.trans ?_ this.symm
        rw [← (hs U x).2, map_nsmul]
        rfl }⟩
  have hρ : ρ ≫ f = 0 := by
    ext U x
    exact (hs U x).1
  have hl : l • ρ = i := by
    have h1 : ∀ m : ℕ, ∀ U x, (m • ρ).hom.app U x = m • s U x := by
      intro m U x
      induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul, succ_nsmul, ← ih]; rfl
    ext U x
    exact (h1 l U x).trans (hs U x).2
  refine ⟨Limits.kernel.lift f ρ hρ, ?_⟩
  rw [← cancel_mono (Limits.kernel.ι f), Preadditive.nsmul_comp, Limits.kernel.lift_ι, hl]
  simp [i]

open OMA.S_mo_383306

lemma restr_root (X : FormalCompletion J) (l : ℕ) (hl : 0 < l)
    (hu : ∀ U, IsUnit (l : X.O.obj.obj U)) (U) (x : (Gm X.O).obj.obj U)
    (hx : (restr X).hom.app U x = 0) :
    ∃! y : (Gm X.O).obj.obj U, (restr X).hom.app U y = 0 ∧ l • y = x := by
  have h := root (fun n => ((X.p n).hom.app U).hom) (fun n => ((X.q n).hom.app U).hom)
    (fun n => X.square_zero n U) (fun n => X.q_p n U) (X.limit U) l hl (hu U)
    (Additive.toMul (α := (X.O.obj.obj U)ˣ) x) (congrArg (fun z => ((Additive.toMul (α := ((X.R 0).obj.obj U)ˣ) z : ((X.R 0).obj.obj U)ˣ) : (X.R 0).obj.obj U)) hx)
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨Additive.ofMul (α := (X.O.obj.obj U)ˣ) y, ⟨?_, ?_⟩, ?_⟩
  · exact Units.ext h1
  · exact h2
  · rintro z ⟨hz1, hz2⟩
    exact h3 z ⟨congrArg (fun z => ((Additive.toMul (α := ((X.R 0).obj.obj U)ˣ) z : ((X.R 0).obj.obj U)ˣ) : (X.R 0).obj.obj U)) hz1, hz2⟩

lemma restr_epi (X : FormalCompletion J) : Epi (restr X) := by
  have : Sheaf.IsLocallySurjective (restr X) := by
    constructor
    intro U s
    obtain ⟨S, hS, h⟩ := X.basis U
    refine J.superset_covering ?_ hS
    intro V g hg
    obtain ⟨y, hy⟩ := liftUnit (fun n => ((X.p n).hom.app (op V)).hom)
      (fun n => ((X.q n).hom.app (op V)).hom)
      (fun n => X.square_zero n _) (fun n => X.q_p n _) (X.limit _) (h V g hg)
      (Additive.toMul (α := ((X.R 0).obj.obj (op V))ˣ) ((Gm (X.R 0)).obj.map g.op s))
    exact ⟨Additive.ofMul (α := (X.O.obj.obj (op V))ˣ) y, Units.ext hy⟩
  infer_instance
end sheaf

end OMA_Helpers

open CategoryTheory OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_383306.main := by
  intro C _ J _ X l hl hu
  have := restr_epi X
  obtain ⟨r, hr⟩ := exists_r (OMA.S_mo_383306.restr X) l (restr_root X l hl hu)
  let S : ShortComplex (Sheaf J AddCommGrpCat) := ShortComplex.mk _ _ (Limits.kernel.condition (OMA.S_mo_383306.restr X))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel _)
      mono_f := inferInstanceAs (Mono (Limits.kernel.ι _))
      epi_g := this }
  refine ⟨fun Q hQ n => bij hS l r hr Q hQ n, fun n => ⟨fun z hz => ?_, ?_⟩⟩
  · exact tors hS l r hr _ n z hz
  · rintro x ⟨z, hz⟩
    exact modl hS l r hr _ n x z hz
