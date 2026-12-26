import OMAStatements.S_mo_253906

open OMA.S_mo_253906
open scoped TensorProduct

namespace OMA.P_mo_253906

universe u

variable {k : Type u} [Field k] {A : CommAlgCat.{u} k}

private def vanishingIdeal (H : PointSubfunctor A) : Ideal A :=
  ⨅ B : CommAlgCat.{u} k, ⨅ h : {h : Point A B // h ∈ H.points B},
    RingHom.ker h.val.toRingHom

private lemma vanishing_iff (H : PointSubfunctor A) (a : A) :
    a ∈ vanishingIdeal H ↔
      ∀ (B : CommAlgCat.{u} k) (h : Point A B), h ∈ H.points B → h a = 0 := by
  simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  exact ⟨fun ha B h hh => ha B ⟨h, hh⟩, fun ha B h => ha B h.val h.property⟩

private lemma closed_iff {B : CommAlgCat.{u} k} (I : Ideal A) (g : Point A B) :
    g ∈ ClosedPoints I B ↔ ∀ a : A, a ∈ I → g a = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ a ha
    change q (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro h
    exact ⟨Ideal.Quotient.liftₐ I g h, Ideal.Quotient.liftₐ_comp I g h⟩

private lemma member_closed (H : PointSubfunctor A) {B : CommAlgCat.{u} k}
    {g : Point A B} (hg : g ∈ H.points B) : g ∈ ClosedPoints (vanishingIdeal H) B :=
  (closed_iff _ _).mpr fun a ha => (vanishing_iff H a).mp ha B g hg

private lemma closed_map {B C : CommAlgCat.{u} k} (I : Ideal A)
    {g : Point A B} (hg : g ∈ ClosedPoints I B) (f : Point B C) :
    f.comp g ∈ ClosedPoints I C := by
  apply (closed_iff _ _).mpr
  intro a ha
  change f (g a) = 0
  rw [(closed_iff I g).mp hg a ha, map_zero]

open Algebra.TensorProduct in
private lemma tensor_right_zero (H : PointSubfunctor A) {R B : CommAlgCat.{u} k}
    {g : Point A B} (hg : g ∈ ClosedPoints (vanishingIdeal H) B) (z : R ⊗[k] A)
    (hz : ∀ (C : CommAlgCat.{u} k) (h : Point A C), h ∈ H.points C →
      map (AlgHom.id k R) h z = 0) :
    map (AlgHom.id k R) g z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k R
  have coord {C : CommAlgCat.{u} k} (f : Point A C) (i : Module.Basis.ofVectorSpaceIndex k R)
      (w : R ⊗[k] A) :
      TensorProduct.equivFinsuppOfBasisLeft b (map (AlgHom.id k R) f w) i =
        f (TensorProduct.equivFinsuppOfBasisLeft b w i) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [hx, hy]
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [coord]
  simp only [map_zero, Finsupp.zero_apply]
  apply (closed_iff _ _).mp hg
  apply (vanishing_iff H _).mpr
  intro C h hh
  rw [← coord h i z, hz C h hh]
  simp

open Algebra.TensorProduct in
private lemma slice_iff (H : PointSubfunctor A) (R : CommAlgCat.{u} k) (g : Point A R) :
    g ∈ ClosedPoints (vanishingIdeal H) R ↔
      ∀ s : SliceFunction A R,
        (∀ (B : CommAlgCat.{u} k) (r : Point R B) (h : Point A B),
          h ∈ H.points B → s.value B r h = 0) →
        s.value R (AlgHom.id k R) g = 0 := by
  constructor
  · intro hg s hs
    let T := CommAlgCat.of k (R ⊗[k] A)
    let left : Point R T := includeLeft
    let right : Point A T := includeRight
    let z := s.value T left right
    have hz (B : CommAlgCat.{u} k) (h : Point A B) (hh : h ∈ H.points B) :
        map (AlgHom.id k R) h z = 0 := by
      let U := CommAlgCat.of k (R ⊗[k] B)
      let f : Point T U := map (AlgHom.id k R) h
      change f z = 0
      rw [← s.natural f left right]
      have hr : f.comp right = (includeRight : Point B U).comp h :=
        map_comp_includeRight _ _
      rw [hr]
      have hright := H.map_mem (B := B) (C := U) includeRight hh
      exact hs U (f.comp left) _ hright
    let e : Point T R := productMap (AlgHom.id k R) g
    have hl : e.comp left = AlgHom.id k R := productMap_left _ _
    have hr : e.comp right = g := productMap_right _ _
    rw [← hl, ← hr, s.natural]
    change productMap (AlgHom.id k R) g z = 0
    rw [productMap_eq_comp_map, AlgHom.comp_apply, tensor_right_zero H hg z hz, map_zero]
  · intro hg
    apply (closed_iff _ _).mpr
    intro a ha
    let s : SliceFunction A R :=
      { value := fun _ _ h => h a
        natural := fun _ _ _ => rfl }
    exact hg s (fun B _ h hh => (vanishing_iff H a).mp ha B h hh)

private lemma subgroup_closed (H : PointSubfunctor A) (G : PointGroup A)
    (hG : PointwiseSubgroup G H.points) :
    PointwiseSubgroup G (ClosedPoints (vanishingIdeal H)) := by
  letI : ∀ B : CommAlgCat.{u} k, Group (Point A B) := G.group
  have hOne (B : CommAlgCat.{u} k) : (1 : Point A B) ∈ H.points B := by
    obtain ⟨K, hK⟩ := hG B
    rw [← hK]
    exact K.one_mem
  have hMul {B : CommAlgCat.{u} k} {x y : Point A B}
      (hx : x ∈ H.points B) (hy : y ∈ H.points B) : x * y ∈ H.points B := by
    obtain ⟨K, hK⟩ := hG B
    rw [← hK] at hx hy ⊢
    exact K.mul_mem hx hy
  have hInv {B : CommAlgCat.{u} k} {x : Point A B}
      (hx : x ∈ H.points B) : x⁻¹ ∈ H.points B := by
    obtain ⟨K, hK⟩ := hG B
    rw [← hK] at hx ⊢
    exact K.inv_mem hx
  have compInv {B C : CommAlgCat.{u} k} (f : Point B C) (x : Point A B) :
      f.comp x⁻¹ = (f.comp x)⁻¹ :=
    map_inv (MonoidHom.mk' (fun (p : Point A B) => f.comp p) (G.map_mul f)) x
  intro R
  refine ⟨{
    carrier := ClosedPoints (vanishingIdeal H) R
    one_mem' := member_closed H (hOne R)
    mul_mem' := ?_
    inv_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    apply (slice_iff H R _).mpr
    intro s hs
    let sx : SliceFunction A R :=
      { value := fun B r h => s.value B r (h * r.comp y)
        natural := by
          intro B C f r h
          rw [AlgHom.comp_assoc, ← G.map_mul, s.natural] }
    have hx' := (slice_iff H R x).mp hx sx
    have htest (B : CommAlgCat.{u} k) (r : Point R B) (h : Point A B)
        (hh : h ∈ H.points B) : sx.value B r h = 0 := by
      let sy : SliceFunction A B :=
        { value := fun C d p => s.value C (d.comp r) (d.comp h * p)
          natural := by
            intro C D f d p
            rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← G.map_mul, s.natural] }
      have hy' := (slice_iff H B (r.comp y)).mp
        (closed_map (vanishingIdeal H) hy r) sy
      specialize hy' (fun C d p hp =>
        hs C (d.comp r) (d.comp h * p) (hMul (H.map_mem d hh) hp))
      simpa [sy, sx] using hy'
    simpa [sx] using hx' htest
  · intro x hx
    apply (slice_iff H R _).mpr
    intro s hs
    let si : SliceFunction A R :=
      { value := fun B r h => s.value B r h⁻¹
        natural := by
          intro B C f r h
          rw [← compInv, s.natural] }
    exact (slice_iff H R x).mp hx si (fun B r h hh => hs B r h⁻¹ (hInv hh))

end OMA.P_mo_253906

theorem OMA.solution : type_of% @OMA.S_mo_253906.main := by
  intro k _ A H
  open OMA.P_mo_253906 in
  refine ⟨vanishingIdeal H, fun B _ hg => member_closed H hg, ?_, slice_iff H, subgroup_closed H⟩
  intro J hJ B g hg
  apply (closed_iff J g).mpr
  intro a ha
  apply (closed_iff _ _).mp hg
  exact (vanishing_iff H a).mpr fun C h hh => (closed_iff J h).mp (hJ C hh) a ha
