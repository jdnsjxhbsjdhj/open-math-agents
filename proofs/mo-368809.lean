import OMAStatements.S_mo_368809
import Mathlib

open CategoryTheory Opposite TensorProduct OMA.S_mo_368809

namespace Aux368809

/-! ### The two differentials -/

lemma bd_apply (X : SRing) (q : ℕ) (a : X.obj (op (.mk (q + 1)))) :
    bd X q a = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i).op).hom a := by
  simp [bd]

lemma bd_nat {X Y : SRing} (f : X ⟶ Y) (q : ℕ) (a : X.obj (op (.mk (q + 1)))) :
    (f.app (op (.mk q))).hom (bd X q a) = bd Y q ((f.app (op (.mk (q + 1)))).hom a) := by
  rw [bd_apply, bd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (congrArg (fun φ => φ.hom a) (f.naturality (SimplexCategory.δ i).op))

/-- The alternating sum of the cofaces. -/
def cobd (D : SimplexCategory ⥤ SRing) (m q : ℕ) :
    (D.obj (.mk m)).obj (op (.mk q)) →+ (D.obj (.mk (m + 1))).obj (op (.mk q)) :=
  ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
    ((D.map (SimplexCategory.δ i)).app (op (.mk q))).hom.toAddMonoidHom

lemma cobd_apply (D : SimplexCategory ⥤ SRing) (m q : ℕ) (a : (D.obj (.mk m)).obj (op (.mk q))) :
    cobd D m q a = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((D.map (SimplexCategory.δ i)).app (op (.mk q))).hom a := by
  simp [cobd]

lemma cobd_nat {D D' : SimplexCategory ⥤ SRing} (f : D ⟶ D') (m q : ℕ)
    (a : (D.obj (.mk m)).obj (op (.mk q))) :
    ((f.app (.mk (m + 1))).app (op (.mk q))).hom (cobd D m q a) =
      cobd D' m q (((f.app (.mk m)).app (op (.mk q))).hom a) := by
  rw [cobd_apply, cobd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  have h := congrArg (fun φ => (φ.app (op (.mk q))).hom a) (f.naturality (SimplexCategory.δ i))
  exact congrArg _ h

lemma bd_cobd (D : SimplexCategory ⥤ SRing) (m q : ℕ)
    (a : (D.obj (.mk m)).obj (op (.mk (q + 1)))) :
    bd (D.obj (.mk (m + 1))) q (cobd D m (q + 1) a) = cobd D m q (bd (D.obj (.mk m)) q a) := by
  rw [cobd_apply, cobd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, bd_nat]

lemma cobd_cobd (D : SimplexCategory ⥤ SRing) (m q : ℕ) (a : (D.obj (.mk m)).obj (op (.mk q))) :
    cobd D (m + 1) q (cobd D m q a) = 0 := by
  let F : SimplexCategory ⥤ AddCommGrpCat := D ⋙ (evaluation _ _).obj (op (.mk q)) ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  have h := AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (X := F) m
  have h1 := congrArg (fun φ => φ.hom a) h
  have h2 : ∀ (k : ℕ) (b : (D.obj (.mk k)).obj (op (.mk q))),
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD F k).hom b = cobd D k q b := by
    intro k b
    rw [cobd_apply]
    change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ F i).hom b = _
    have e1 : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ F i).hom =
        ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ F i).hom :=
      map_sum AddCommGrpCat.homAddEquiv _ _
    rw [e1, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddCommGrpCat.hom_zsmul]
    rfl
  simp only [AddCommGrpCat.hom_comp] at h1
  rw [← h2, ← h2]
  exact h1

/-! ### Locally constant indicators and the idempotents of an open subgroup -/

lemma lc_ite {X R : Type} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) (a b : R)
    [DecidablePred (· ∈ S)] : IsLocallyConstant fun x => if x ∈ S then a else b := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases hx : x ∈ S
  · exact ⟨S, hS.isOpen, hx, fun y hy => by simp [hx, hy]⟩
  · refine ⟨Sᶜ, hS.compl.isOpen, hx, fun y hy => ?_⟩
    have hy' : y ∉ S := hy
    simp [hx, hy']

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Classical in
/-- The indicator function of `BH_m` in `BG_m`. -/
noncomputable def eFn (H : Subgroup G) (hH : IsOpen (H : Set G)) (m : SimplexCategory) :
    baseFn G m :=
  ⟨fun h => if h ∈ {h : Fin (m.len + 1) → G | ∀ i, (h 0)⁻¹ * h i ∈ H} then 1 else 0, by
    constructor
    · refine lc_ite ?_ 1 0
      have hc : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen hH, hH⟩
      have : {h : Fin (m.len + 1) → G | ∀ i, (h 0)⁻¹ * h i ∈ H} =
          ⋂ i, (fun h : Fin (m.len + 1) → G => (h 0)⁻¹ * h i) ⁻¹' (H : Set G) := by
        ext h; simp
      rw [this]
      exact isClopen_iInter_of_finite fun i => hc.preimage (by fun_prop)
    · intro g h
      simp only [Set.mem_setOf_eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩

lemma eFn_one {H : Subgroup G} {hH : IsOpen (H : Set G)} {m : SimplexCategory}
    {h : Fin (m.len + 1) → G} (hh : ∀ i, (h 0)⁻¹ * h i ∈ H) : (eFn H hH m).1 h = 1 :=
  if_pos hh

lemma eFn_zero {H : Subgroup G} {hH : IsOpen (H : Set G)} {m : SimplexCategory}
    {h : Fin (m.len + 1) → G} (hh : ¬ ∀ i, (h 0)⁻¹ * h i ∈ H) : (eFn H hH m).1 h = 0 :=
  if_neg hh

/-- The coface maps of `base G`. -/
def baseMap {m m' : SimplexCategory} (α : m ⟶ m') : baseFn G m →+* baseFn G m' :=
  (((base G).map α).app (op (.mk 0))).hom

lemma eFn_coface (H : Subgroup G) (hH : IsOpen (H : Set G)) {m m' : SimplexCategory} (α : m ⟶ m') :
    eFn H hH m' * baseMap α (eFn H hH m) = eFn H hH m' := by
  refine Subtype.ext (funext fun h => ?_)
  change (eFn H hH m').1 h * (eFn H hH m).1 (fun i => h (α.toOrderHom i)) = (eFn H hH m').1 h
  by_cases hh : ∀ i, (h 0)⁻¹ * h i ∈ H
  · rw [eFn_one hh, eFn_one, one_mul]
    intro i
    have h1 := H.mul_mem (H.inv_mem (hh (α.toOrderHom 0))) (hh (α.toOrderHom i))
    simpa [mul_assoc] using h1
  · rw [eFn_zero hh, zero_mul]

variable (D : Under (base G)) (H : Subgroup G) (hH : IsOpen (H : Set G))

/-- The idempotent of `BH` in the diagram `D`. -/
noncomputable def idem (m q : ℕ) : (D.right.obj (.mk m)).obj (op (.mk q)) :=
  unitHom D (.mk m) (op (.mk q)) (eFn H hH (.mk m))

lemma idem_face (m : ℕ) {q q' : ℕ} (θ : op (SimplexCategory.mk q) ⟶ op (SimplexCategory.mk q')) :
    ((D.right.obj (.mk m)).map θ).hom (idem D H hH m q) = idem D H hH m q' :=
  (congrArg (fun φ => φ.hom (eFn H hH (.mk m))) ((D.hom.app (.mk m)).naturality θ)).symm

lemma idem_coface (m q : ℕ) (i : Fin (m + 2)) :
    idem D H hH (m + 1) q *
      ((D.right.map (SimplexCategory.δ i)).app (op (.mk q))).hom (idem D H hH m q) =
      idem D H hH (m + 1) q := by
  have h1 := congrArg (fun φ => (φ.app (op (.mk q))).hom (eFn H hH (.mk m)))
    (D.hom.naturality (SimplexCategory.δ i))
  have h2 : ((D.right.map (SimplexCategory.δ i)).app (op (.mk q))).hom (idem D H hH m q) =
      unitHom D (.mk (m + 1)) (op (.mk q))
        (baseMap (SimplexCategory.δ i) (eFn H hH (.mk m))) := h1.symm
  rw [h2, idem, ← map_mul, eFn_coface]

lemma idem_map {D D' : Under (base G)} (f : D ⟶ D') (m q : ℕ) :
    ((f.right.app (.mk m)).app (op (.mk q))).hom (idem D H hH m q) = idem D' H hH m q :=
  congrArg (fun φ => ((φ.app (.mk m)).app (op (.mk q))).hom (eFn H hH (.mk m))) (Under.w f)

lemma bd_mul_idem (m q : ℕ) (a : (D.right.obj (.mk m)).obj (op (.mk (q + 1)))) :
    bd (D.right.obj (.mk m)) q (idem D H hH m (q + 1) * a) =
      idem D H hH m q * bd (D.right.obj (.mk m)) q a := by
  rw [bd_apply, bd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, idem_face, mul_smul_comm]

/-- The coboundary, restricted to `H`. -/
noncomputable def dH (m q : ℕ) :
    (D.right.obj (.mk m)).obj (op (.mk q)) →+ (D.right.obj (.mk (m + 1))).obj (op (.mk q)) :=
  (AddMonoidHom.mulLeft (idem D H hH (m + 1) q)).comp (cobd D.right m q)

lemma dH_apply (m q : ℕ) (a : (D.right.obj (.mk m)).obj (op (.mk q))) :
    dH D H hH m q a = idem D H hH (m + 1) q * cobd D.right m q a := rfl

lemma bd_dH (m q : ℕ) (a : (D.right.obj (.mk m)).obj (op (.mk (q + 1)))) :
    bd (D.right.obj (.mk (m + 1))) q (dH D H hH m (q + 1) a) =
      dH D H hH m q (bd (D.right.obj (.mk m)) q a) := by
  rw [dH_apply, bd_mul_idem, bd_cobd, dH_apply]

lemma dH_dH (m q : ℕ) (a : (D.right.obj (.mk m)).obj (op (.mk q))) :
    dH D H hH (m + 1) q (dH D H hH m q a) = 0 := by
  have h1 : dH D H hH (m + 1) q (dH D H hH m q a) =
      idem D H hH (m + 1 + 1) q * cobd D.right (m + 1) q (cobd D.right m q a) := by
    rw [dH_apply, dH_apply, cobd_apply D.right (m + 1), cobd_apply D.right (m + 1),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_smul_comm, mul_smul_comm, ← mul_assoc, idem_coface]
  rw [h1, cobd_cobd, mul_zero]

lemma dH_map {D D' : Under (base G)} (f : D ⟶ D') (m q : ℕ)
    (a : (D.right.obj (.mk m)).obj (op (.mk q))) :
    ((f.right.app (.mk (m + 1))).app (op (.mk q))).hom (dH D H hH m q a) =
      dH D' H hH m q (((f.right.app (.mk m)).app (op (.mk q))).hom a) := by
  rw [dH_apply, map_mul, idem_map, cobd_nat, dH_apply]

/-- Every element of `D^0` in degree zero is, up to homotopy, a homotopy fixed point of an open
subgroup. -/
def Smooth (D : Under (base G)) : Prop :=
  ∀ ε : (D.right.obj (.mk 0)).obj (op (.mk 0)), ∃ (H : Subgroup G) (hH : IsOpen (H : Set G))
    (x : ∀ m : ℕ, (D.right.obj (.mk m)).obj (op (.mk m))),
    (∃ z, x 0 = ε + bd _ 0 z) ∧
    ∀ m, bd (D.right.obj (.mk (m + 1))) m (x (m + 1)) = dH D H hH m m (x m)

lemma smooth_forward {D D' : Under (base G)} (f : D ⟶ D')
    (hf : ∀ m, IsWeakEquiv (f.right.app m)) (h : Smooth D) : Smooth D' := by
  intro ε'
  obtain ⟨ε, -, z, hz⟩ := (hf (.mk 0) 0).1 ε' trivial
  obtain ⟨H, hH, x, ⟨w, hw⟩, hx⟩ := h ε
  refine ⟨H, hH, fun m => ((f.right.app (.mk m)).app (op (.mk m))).hom (x m),
    ⟨((f.right.app (.mk 0)).app (op (.mk 1))).hom w - z, ?_⟩, fun m => ?_⟩
  · have h1 := bd_nat (f.right.app (.mk 0)) 0 w
    simp only [hw, map_add, map_sub, hz]
    rw [h1]
    abel
  · simp only
    rw [← bd_nat, hx m, dH_map]

/-- The inductive data for lifting along a weak equivalence. -/
def LiftOK {D D' : Under (base G)} (f : D ⟶ D')
    (x' : ∀ m : ℕ, (D'.right.obj (.mk m)).obj (op (.mk m))) (m : ℕ)
    (p : (D.right.obj (.mk m)).obj (op (.mk m)) × (D'.right.obj (.mk m)).obj (op (.mk (m + 1)))) :
    Prop :=
  IsCycle _ m (dH D H hH m m p.1) ∧
    dH D' H hH m m (((f.right.app (.mk m)).app (op (.mk m))).hom p.1 - x' m - bd _ m p.2) = 0

lemma lift_step {D D' : Under (base G)} (f : D ⟶ D') (hf : ∀ m, IsWeakEquiv (f.right.app m))
    (x' : ∀ m : ℕ, (D'.right.obj (.mk m)).obj (op (.mk m)))
    (hx' : ∀ m, bd (D'.right.obj (.mk (m + 1))) m (x' (m + 1)) = dH D' H hH m m (x' m)) (m : ℕ)
    (p : (D.right.obj (.mk m)).obj (op (.mk m)) × (D'.right.obj (.mk m)).obj (op (.mk (m + 1))))
    (hp : LiftOK H hH f x' m p) :
    ∃ p' : (D.right.obj (.mk (m + 1))).obj (op (.mk (m + 1))) ×
        (D'.right.obj (.mk (m + 1))).obj (op (.mk (m + 1 + 1))),
      LiftOK H hH f x' (m + 1) p' ∧
        bd (D.right.obj (.mk (m + 1))) m p'.1 = dH D H hH m m p.1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2⟩ := hp
  simp only at h1 h2
  rw [map_sub, map_sub, sub_sub, sub_eq_zero, ← dH_map, ← hx' m, ← bd_dH, ← map_add] at h2
  obtain ⟨t, ht⟩ := (hf (.mk (m + 1)) m).2 _ h1 ⟨_, h2⟩
  have hr : IsCycle (D'.right.obj (.mk (m + 1))) (m + 1)
      (((f.right.app (.mk (m + 1))).app (op (.mk (m + 1)))).hom t -
        (x' (m + 1) + dH D' H hH m (m + 1) y)) := by
    change bd _ m _ = 0
    rw [map_sub, ← bd_nat, ← ht, h2, sub_self]
  obtain ⟨c, hc, y', hy'⟩ := (hf (.mk (m + 1)) (m + 1)).1 _ hr
  have hc' : bd (D.right.obj (.mk (m + 1))) m c = 0 := hc
  have hbd : bd (D.right.obj (.mk (m + 1))) m (t - c) = dH D H hH m m x := by
    rw [map_sub, hc', sub_zero, ht]
  refine ⟨(t - c, y'), ⟨?_, ?_⟩, hbd⟩
  · change bd _ m _ = 0
    simp only
    rw [bd_dH, hbd, dH_dH]
  · have h3 : ((f.right.app (.mk (m + 1))).app (op (.mk (m + 1)))).hom (t - c) - x' (m + 1) -
        bd (D'.right.obj (.mk (m + 1))) (m + 1) y' = dH D' H hH m (m + 1) y := by
      rw [map_sub]
      rw [sub_eq_iff_eq_add] at hy'
      rw [hy']
      abel
    simp only
    rw [h3, dH_dH]

lemma smooth_backward {D D' : Under (base G)} (f : D ⟶ D')
    (hf : ∀ m, IsWeakEquiv (f.right.app m)) (h : Smooth D') : Smooth D := by
  intro ε
  obtain ⟨H, hH, x', ⟨z, hz⟩, hx'⟩ := h (((f.right.app (.mk 0)).app (op (.mk 0))).hom ε)
  have h0 : LiftOK H hH f x' 0 (ε, -z) := by
    refine ⟨trivial, ?_⟩
    simp only
    rw [hz, map_neg, sub_neg_eq_add, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel, map_zero]
  let s : ∀ m, {p // LiftOK H hH f x' m p} := fun m => Nat.rec ⟨(ε, -z), h0⟩
    (fun m p => ⟨(lift_step H hH f hf x' hx' m p.1 p.2).choose,
      (lift_step H hH f hf x' hx' m p.1 p.2).choose_spec.1⟩) m
  refine ⟨H, hH, fun m => (s m).1.1, ⟨0, ?_⟩, fun m => ?_⟩
  · rw [map_zero, add_zero]
    rfl
  · exact (lift_step H hH f hf x' hx' m (s m).1 (s m).2).choose_spec.2

lemma smooth_iff {D D' : Under (base G)} (h : Relation.EqvGen LevelwiseEquiv D D') :
    Smooth D ↔ Smooth D' := by
  induction h with
  | rel D D' h =>
    obtain ⟨f, hf⟩ := h
    exact ⟨smooth_forward f hf, smooth_backward f hf⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- For a strict action the stabilizer of the element does the job. -/
lemma smooth_strict (S : StrictAction G) : Smooth S.under := by
  intro ε
  let ε' : S.fn (.mk 0) (op (.mk 0)) := ε
  let a := ε'.1 (fun _ => 1)
  let H : Subgroup G :=
    { carrier := {g | ((S.ρ g).hom.app (op (.mk 0))).hom a = a}
      one_mem' := by
        change ((S.ρ 1).hom.app (op (.mk 0))).hom a = a
        rw [map_one]
        rfl
      mul_mem' := fun {g g'} hg hg' => by
        have e1 : ((S.ρ g).hom.app (op (.mk 0))).hom a = a := hg
        have e2 : ((S.ρ g').hom.app (op (.mk 0))).hom a = a := hg'
        change ((S.ρ (g * g')).hom.app (op (.mk 0))).hom a = a
        rw [map_mul]
        change ((S.ρ g).hom.app (op (.mk 0))).hom (((S.ρ g').hom.app (op (.mk 0))).hom a) = a
        rw [e2, e1]
      inv_mem' := fun {g} hg => by
        have e1 : ((S.ρ g).hom.app (op (.mk 0))).hom a = a := hg
        have e2 : ((S.ρ (g⁻¹ * g)).hom.app (op (.mk 0))).hom a = a := by
          rw [inv_mul_cancel, map_one]
          rfl
        rw [map_mul] at e2
        change ((S.ρ g⁻¹).hom.app (op (.mk 0))).hom (((S.ρ g).hom.app (op (.mk 0))).hom a) = a at e2
        rw [e1] at e2
        exact e2 }
  have hH : IsOpen (H : Set G) := S.isOpen_stabilizer _ a
  refine ⟨H, hH, fun m => Nat.casesOn m ε (fun _ => 0), ⟨0, by rw [map_zero, add_zero]; rfl⟩,
    fun m => ?_⟩
  cases m with
  | succ m => simp only [map_zero]
  | zero =>
    simp only [map_zero]
    symm
    rw [dH_apply, cobd_apply, Fin.sum_univ_two]
    refine Subtype.ext (funext fun h => ?_)
    have key : ∀ h : Fin (0 + 1) → G, ε'.1 h = ((S.ρ (h 0)).hom.app (op (.mk 0))).hom a := by
      intro h
      have e0 : (fun i : Fin (0 + 1) => h 0 * (fun _ => (1 : G)) i) = h := by
        funext i
        rw [mul_one, Fin.fin_one_eq_zero i]
      exact (congrArg ε'.1 e0).symm.trans (ε'.2.2 (h 0) (fun _ => 1))
    change (((eFn H hH (.mk (0 + 1))).1 h : ℤ) : S.A.obj (op (.mk 0))) *
      ((-1 : ℤ) ^ 0 • ε'.1 (fun i => h ((SimplexCategory.δ (0 : Fin 2)).toOrderHom i)) +
        (-1 : ℤ) ^ 1 • ε'.1 (fun i => h ((SimplexCategory.δ (1 : Fin 2)).toOrderHom i))) = 0
    by_cases hh : ∀ i, (h 0)⁻¹ * h i ∈ H
    · rw [key, key]
      have h1 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := rfl
      have h2 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = (0 : Fin 2) := rfl
      have h3 : ((S.ρ ((h 0)⁻¹ * h (1 : Fin 2))).hom.app (op (.mk 0))).hom a = a := hh 1
      have h4 : ((S.ρ (h (1 : Fin 2))).hom.app (op (.mk 0))).hom a =
          ((S.ρ (h 0)).hom.app (op (.mk 0))).hom a := by
        conv_rhs => rw [← h3]
        change _ = ((S.ρ (h 0) * S.ρ ((h 0)⁻¹ * h (1 : Fin 2))).hom.app (op (.mk 0))).hom a
        rw [← map_mul, mul_inv_cancel_left]
      have h5 : ((S.ρ (h ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1)))).hom.app
          (op (.mk 0))).hom a = ((S.ρ (h ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (0 : Fin 1)))).hom.app (op (.mk 0))).hom a := h4
      rw [pow_zero, one_smul, pow_one, neg_smul, one_smul]
      have h6 := sub_eq_zero.2 h5
      rw [sub_eq_add_neg] at h6
      exact (congrArg (fun z => (((eFn H hH (.mk (0 + 1))).1 h : ℤ) : S.A.obj (op (.mk 0))) * z)
        h6).trans (mul_zero _)
    · rw [eFn_zero hh, Int.cast_zero, zero_mul]

end Group

/-! ### Chains on the simplices of the contractible free `ℤ/2`-space -/

abbrev K := ZMod 2

/-- Chains on the tuples indexed by the vertices of `q`. -/
abbrev M (q : SimplexCategory) := (Fin (q.len + 1) → K) →₀ K

/-- The square zero extension. -/
abbrev E (q : SimplexCategory) := TrivSqZeroExt K (M q)

/-- Faces and degeneracies of chains. -/
noncomputable def pull {q q' : SimplexCategory} (θ : q' ⟶ q) : M q →ₗ[K] M q' :=
  Finsupp.lmapDomain K K fun a i => a (θ.toOrderHom i)

/-- Translation. -/
noncomputable def flip {q : SimplexCategory} (s : K) : M q →ₗ[K] M q :=
  Finsupp.lmapDomain K K fun a i => s + a i

/-- The augmentation. -/
noncomputable def aug {q : SimplexCategory} : M q →ₗ[K] K :=
  Finsupp.linearCombination K fun _ => 1

/-- Projection to the constant simplex at `t`. -/
noncomputable def sig {q : SimplexCategory} (t : K) : M q →ₗ[K] M q :=
  Finsupp.lmapDomain K K fun _ _ => t

/-- The cone with vertex `t`. -/
noncomputable def cone {q : ℕ} (t : K) : M (.mk q) →ₗ[K] M (.mk (q + 1)) :=
  Finsupp.lmapDomain K K fun a => (Fin.cons t a : Fin (q + 1 + 1) → K)

@[simp] lemma pull_single {q q' : SimplexCategory} (θ : q' ⟶ q) (a : Fin (q.len + 1) → K) (c : K) :
    pull θ (Finsupp.single a c) = Finsupp.single (fun i => a (θ.toOrderHom i)) c :=
  Finsupp.mapDomain_single

@[simp] lemma flip_single {q : SimplexCategory} (s : K) (a : Fin (q.len + 1) → K) (c : K) :
    flip s (Finsupp.single a c) = Finsupp.single (fun i => s + a i) c :=
  Finsupp.mapDomain_single

@[simp] lemma sig_single {q : SimplexCategory} (s : K) (a : Fin (q.len + 1) → K) (c : K) :
    sig s (Finsupp.single a c) = Finsupp.single (fun _ => s) c :=
  Finsupp.mapDomain_single

@[simp] lemma cone_single {q : ℕ} (s : K) (a : Fin (q + 1) → K) (c : K) :
    cone (q := q) s (Finsupp.single a c) = Finsupp.single (Fin.cons s a : Fin (q + 1 + 1) → K) c :=
  Finsupp.mapDomain_single

@[simp] lemma aug_single {q : SimplexCategory} (a : Fin (q.len + 1) → K) (c : K) :
    aug (Finsupp.single a c) = c := by
  simp [aug]

/-- `a` does not alternate along any chain of `n + 2` vertices. -/
def Good (n : ℕ) {q : ℕ} (a : Fin (q + 1) → K) : Prop :=
  ∀ φ : Fin (n + 2) →o Fin (q + 1), ∃ k : Fin (n + 1), a (φ k.castSucc) = a (φ k.succ)

/-- Chains on the `n`-skeleton. -/
noncomputable def Gd (n : ℕ) (q : SimplexCategory) : Submodule K (M q) :=
  Finsupp.supported K K {a | Good n (q := q.len) a}

lemma good_small {n q : ℕ} (h : q ≤ n) (a : Fin (q + 1) → K) : Good n a := by
  intro φ
  by_contra hc
  push Not at hc
  have hs : StrictMono φ := Fin.strictMono_iff_lt_succ.2 fun k =>
    lt_of_le_of_ne (φ.monotone (Fin.castSucc_le_succ k)) fun he => hc k (by rw [he])
  have := Fintype.card_le_of_injective _ hs.injective
  simp at this
  omega

lemma gd_top {n : ℕ} {q : SimplexCategory} (h : q.len ≤ n) (v : M q) : v ∈ Gd n q := by
  rw [Gd, Finsupp.mem_supported]
  exact fun a _ => good_small h a

lemma gd_map {n : ℕ} {q q' : SimplexCategory} (f : (Fin (q.len + 1) → K) → (Fin (q'.len + 1) → K))
    (hf : ∀ a, Good n (q := q.len) a → Good n (q := q'.len) (f a)) {v : M q} (hv : v ∈ Gd n q) :
    Finsupp.lmapDomain K K f v ∈ Gd n q' := by
  classical
  rw [Gd, Finsupp.mem_supported] at hv ⊢
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  exact hf a (hv ha)

lemma pull_mem {n : ℕ} {q q' : SimplexCategory} (θ : q' ⟶ q) {v : M q} (hv : v ∈ Gd n q) :
    pull θ v ∈ Gd n q' :=
  gd_map _ (fun _ ha φ => ha (θ.toOrderHom.comp φ)) hv

lemma flip_mem {n : ℕ} {q : SimplexCategory} (s : K) {v : M q} (hv : v ∈ Gd n q) :
    flip s v ∈ Gd n q :=
  by
  refine gd_map _ (fun a ha φ => ?_) hv
  obtain ⟨k, hk⟩ := ha φ
  exact ⟨k, congrArg (s + ·) hk⟩

lemma sig_mem {n : ℕ} {q : SimplexCategory} (s : K) (v : M q) : sig s v ∈ Gd n q := by
  classical
  rw [Gd, Finsupp.mem_supported]
  intro b hb
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  exact fun φ => ⟨0, rfl⟩

lemma pull_comp {q q' q'' : SimplexCategory} (θ : q' ⟶ q) (θ' : q'' ⟶ q') (v : M q) :
    pull (θ' ≫ θ) v = pull θ' (pull θ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma pull_id {q : SimplexCategory} (v : M q) : pull (𝟙 q) v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma pull_flip {q q' : SimplexCategory} (θ : q' ⟶ q) (s : K) (v : M q) :
    pull θ (flip s v) = flip s (pull θ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma pull_sig {q q' : SimplexCategory} (θ : q' ⟶ q) (s : K) (v : M q) :
    pull θ (sig s v) = sig s (pull θ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma aug_pull {q q' : SimplexCategory} (θ : q' ⟶ q) (v : M q) : aug (pull θ v) = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma aug_flip {q : SimplexCategory} (s : K) (v : M q) : aug (flip s v) = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma aug_sig {q : SimplexCategory} (s : K) (v : M q) : aug (sig s v) = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

lemma aug_cone {q : ℕ} (s : K) (v : M (.mk q)) : aug (cone s v) = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => rw [cone_single, aug_single, aug_single]

lemma sig_eq {q : SimplexCategory} (s : K) (v : M q) :
    sig s v = Finsupp.single (fun _ => s) (aug v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Finsupp.single_add]
  | single a c => simp

lemma sig_sig {q : SimplexCategory} (s t : K) (v : M q) : sig s (sig t v) = sig s v := by
  rw [sig_eq, sig_eq s v, aug_sig]

lemma flip_sig {q : SimplexCategory} (s t : K) (v : M q) :
    flip s (sig t v) = sig (s + t) (flip s v) := by
  rw [sig_eq, sig_eq, aug_flip, flip_single]

lemma flip_cone {q : ℕ} (s t : K) (v : M (.mk q)) :
    flip s (cone t v) = cone (s + t) (flip s v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    rw [cone_single, flip_single, flip_single, cone_single]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma flip_flip {q : SimplexCategory} (s t : K) (v : M q) : flip s (flip t v) = flip (s + t) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp [add_assoc]

lemma flip_zero {q : SimplexCategory} (v : M q) : flip 0 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp

/-- The differential on chains. -/
noncomputable def bdM (q : ℕ) (v : M (.mk (q + 1))) : M (.mk q) :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • pull (SimplexCategory.δ i) v

lemma bdM_sub (q : ℕ) (v w : M (.mk (q + 1))) : bdM q (v - w) = bdM q v - bdM q w := by
  simp only [bdM, map_sub, smul_sub, Finset.sum_sub_distrib]

lemma bdM_sig (q : ℕ) (s : K) (v : M (.mk (q + 1))) : bdM q (sig s v) = sig s (bdM q v) := by
  simp only [bdM, map_sum, map_zsmul, pull_sig]

lemma pull_cone_zero {q : ℕ} (s : K) (v : M (.mk q)) :
    pull (SimplexCategory.δ (0 : Fin (q + 2))) (cone s v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => rw [cone_single, pull_single]; rfl

lemma pull_cone_succ {q : ℕ} (s : K) (i : Fin (q + 2)) (v : M (.mk (q + 1))) :
    pull (SimplexCategory.δ i.succ) (cone s v) = cone s (pull (SimplexCategory.δ i) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    rw [cone_single, pull_single, pull_single, cone_single]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (Fin.cons s a : Fin (q + 1 + 1 + 1) → K) (i.succ.succAbove 0) = s
      rw [Fin.succ_succAbove_zero, Fin.cons_zero]
    · change (Fin.cons s a : Fin (q + 1 + 1 + 1) → K) (i.succ.succAbove k.succ) = a (i.succAbove k)
      rw [Fin.succ_succAbove_succ, Fin.cons_succ]

lemma pull_cone_one (s : K) (v : M (.mk 0)) :
    pull (SimplexCategory.δ (1 : Fin 2)) (cone s v) = sig s v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    rw [cone_single, pull_single, sig_single]
    congr 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl

lemma bdM_cone (q : ℕ) (s : K) (v : M (.mk (q + 1))) :
    bdM (q + 1) (cone s v) = v - cone s (bdM q v) := by
  rw [bdM, Fin.sum_univ_succ, pull_cone_zero, bdM, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_cone_succ, map_zsmul, pow_succ, mul_neg_one, neg_smul]

lemma bdM_cone_zero (s : K) (v : M (.mk 0)) : bdM 0 (cone s v) = v - sig s v := by
  rw [bdM, Fin.sum_univ_two, pull_cone_zero, pull_cone_one]
  simp [sub_eq_add_neg]

/-! ### The alternating functional -/

/-- The indicator function of the alternating simplex starting with `t`. -/
noncomputable def alt (t : K) (m : ℕ) : M (.mk m) →ₗ[K] K :=
  open Classical in Finsupp.linearCombination K fun a => if ∀ i : Fin (m + 1), a i = (i : ℕ) + t then 1 else 0

lemma two_cases (x y : K) : x = y ∨ x = y + 1 := by revert x y; decide

lemma tele (f : ℕ → K) (n : ℕ) : ∑ i ∈ Finset.range n, (f (i + 1) + f i) = f n + f 0 := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := CharTwo.add_self_eq_zero (f n)
    linear_combination this

open Classical in
lemma star_comb {m : ℕ} (a : Fin (m + 2) → K) :
    ∑ i : Fin (m + 2), (if ∀ j : Fin (m + 1), a (i.succAbove j) = (j : ℕ) then (1 : K) else 0) =
      (if ∀ j : Fin (m + 2), a j = (j : ℕ) then 1 else 0) +
      (if ∀ j : Fin (m + 2), a j = (j : ℕ) + 1 then 1 else 0) := by
  let f : ℕ → K := fun i => if ∀ j : Fin (m + 2), ((j : ℕ) < i → a j = (j : ℕ)) ∧
    (i ≤ (j : ℕ) → a j = (j : ℕ) + 1) then 1 else 0
  have h1 : ∀ i : Fin (m + 2),
      (if ∀ j : Fin (m + 1), a (i.succAbove j) = (j : ℕ) then (1 : K) else 0) =
        f (i + 1) + f i := by
    intro i
    have hp : (∀ j : Fin (m + 1), a (i.succAbove j) = (j : ℕ)) ↔
        ∀ j : Fin (m + 2), ((j : ℕ) < i → a j = (j : ℕ)) ∧
          ((i : ℕ) < (j : ℕ) → a j = (j : ℕ) + 1) := by
      constructor
      · intro h j
        constructor
        · intro hj
          have hj' : (j : ℕ) < m + 1 := by omega
          have h2 := h ⟨j, hj'⟩
          rw [Fin.succAbove_of_castSucc_lt i ⟨j, hj'⟩ (Fin.lt_def.2 hj)] at h2
          exact h2
        · intro hj
          have hj' : (j : ℕ) - 1 < m + 1 := by omega
          have h2 := h ⟨(j : ℕ) - 1, hj'⟩
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)] at h2
          have h3 : (⟨(j : ℕ) - 1, hj'⟩ : Fin (m + 1)).succ = j := by
            ext; simp; omega
          rw [h3] at h2
          rw [h2]
          have h4 : ((j : ℕ) : K) = (((j : ℕ) - 1 + 1 : ℕ) : K) := by congr 1; omega
          rw [h4, Nat.cast_add, Nat.cast_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · intro h j
        by_cases hj : (j : ℕ) < i
        · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.2 hj)]
          exact (h j.castSucc).1 (by simpa using hj)
        · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
          rw [(h j.succ).2 (by simp; omega)]
          simp [add_assoc, CharTwo.add_self_eq_zero]
    have h01 : (1 : K) ≠ 0 := by decide
    simp only [f]
    rcases two_cases (a i) (i : ℕ) with hi | hi
    · have hn : ¬ ∀ j : Fin (m + 2), ((j : ℕ) < i → a j = (j : ℕ)) ∧
          ((i : ℕ) ≤ (j : ℕ) → a j = (j : ℕ) + 1) := by
        intro h
        have := (h i).2 le_rfl
        rw [hi] at this
        exact h01 (left_eq_add.1 this)
      rw [if_neg hn, add_zero]
      refine if_congr (hp.trans (forall_congr' fun j => ?_)) rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hj => ?_, fun hj => h2 (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h1 h
        · rw [Fin.ext h]; exact hi
      · rintro ⟨h1, h2⟩
        exact ⟨fun hj => h1 (by omega), fun hj => h2 (by omega)⟩
    · have hn : ¬ ∀ j : Fin (m + 2), ((j : ℕ) < (i : ℕ) + 1 → a j = (j : ℕ)) ∧
          ((i : ℕ) + 1 ≤ (j : ℕ) → a j = (j : ℕ) + 1) := by
        intro h
        have := (h i).1 (Nat.lt_succ_self _)
        rw [hi] at this
        exact h01 (add_eq_left.1 this)
      rw [if_neg hn, zero_add]
      refine if_congr (hp.trans (forall_congr' fun j => ?_)) rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with h | h
        · exact h2 h
        · rw [← Fin.ext h]; exact hi
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hj => h2 hj.le⟩
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i => f (i + 1) + f i),
    tele]
  congr 1
  · refine if_congr (forall_congr' fun j => ?_) rfl rfl
    have := j.2
    exact ⟨fun h => h.1 (by omega), fun h => ⟨fun _ => h, fun h' => by omega⟩⟩
  · refine if_congr (forall_congr' fun j => ?_) rfl rfl
    exact ⟨fun h => h.2 (Nat.zero_le _), fun h => ⟨fun h' => by omega, fun _ => h⟩⟩

lemma pm_smul {A : Type} [AddCommGroup A] [Module K A] (n : ℕ) (x : A) : (-1 : ℤ) ^ n • x = x := by
  have h2 : -x = x := by
    have : (2 : K) • x = 0 := by rw [show (2 : K) = 0 from rfl, zero_smul]
    rw [two_smul] at this
    exact neg_eq_of_add_eq_zero_left this
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h]
  · exact one_smul _ x
  · rw [neg_smul, one_smul, h2]

lemma alt_bdM (m : ℕ) (v : M (.mk (m + 1))) :
    alt 0 m (bdM m v) = alt 0 (m + 1) v + alt 1 (m + 1) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [bdM]
  | add a b ha hb =>
    have : bdM m (a + b) = bdM m a + bdM m b := by
      simp only [bdM, map_add, smul_add, Finset.sum_add_distrib]
    rw [this, map_add, map_add, map_add, ha, hb]
    abel
  | single a c =>
    have h1 := star_comb (m := m) a
    simp only [bdM, pm_smul, map_sum, pull_single, alt, Finsupp.linearCombination_single,
      smul_eq_mul, add_zero, ← Finset.mul_sum, ← mul_add]
    refine congrArg (c * ·) (Eq.trans ?_ h1)
    exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl

lemma alt_flip (m : ℕ) (v : M (.mk m)) : alt 0 m (flip 1 v) = alt 1 m v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    simp only [alt, flip_single, Finsupp.linearCombination_single]
    congr 1
    refine if_congr (forall_congr' fun i => ?_) rfl rfl
    rw [add_zero, add_comm 1]
    constructor
    · intro h; rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intro h; rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma alt_zero (v : M (.mk 0)) : alt 0 0 v + alt 1 0 v = aug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ← ha, ← hb]
    abel
  | single a c =>
    simp only [alt, Finsupp.linearCombination_single, aug_single]
    have h0 : ∀ t : K, (∀ i : Fin (0 + 1), a i = (i : ℕ) + t) ↔ a 0 = t := fun t => by
      constructor
      · intro h; simpa using h 0
      · intro h i; rw [Fin.fin_one_eq_zero i, h]; simp
    simp only [h0]
    have h01 : (1 : K) ≠ 0 := by decide
    rcases two_cases (a 0) 0 with h | h
    · simp [h, h01.symm]
    · simp [h, h01]

lemma alt_good (n : ℕ) {v : M (.mk (n + 1))} (hv : v ∈ Gd n (.mk (n + 1))) :
    alt 0 (n + 1) v = 0 := by
  classical
  rw [Gd, Finsupp.mem_supported] at hv
  rw [alt, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  refine (congrArg (v a • ·) (if_neg ?_)).trans (smul_zero _)
  intro h
  obtain ⟨k, hk⟩ := hv ha OrderHom.id
  have h1 := h k.castSucc
  have h2 := h k.succ
  have h01 : (1 : K) ≠ 0 := by decide
  rw [show a k.castSucc = a k.succ from hk, h2] at h1
  simp at h1

/-! ### The square zero extensions -/

/-- The ring map induced by a linear map. -/
noncomputable def ext {q q' : SimplexCategory} (f : M q →ₗ[K] M q') : E q →+* E q' :=
  (TrivSqZeroExt.map f : E q →ₐ[K] E q').toRingHom

@[simp] lemma ext_fst {q q' : SimplexCategory} (f : M q →ₗ[K] M q') (x : E q) :
    (ext f x).fst = x.fst := TrivSqZeroExt.fst_map f x

@[simp] lemma ext_snd {q q' : SimplexCategory} (f : M q →ₗ[K] M q') (x : E q) :
    (ext f x).snd = f x.snd := TrivSqZeroExt.snd_map f x

/-- The cone on the second component. -/
noncomputable def hE {q : ℕ} (t : K) : E (.mk q) →+ E (.mk (q + 1)) where
  toFun x := TrivSqZeroExt.inr (cone t (x.snd - sig t x.snd))
  map_zero' := by simp
  map_add' x y := by
    rw [← TrivSqZeroExt.inr_add, ← map_add, TrivSqZeroExt.snd_add, map_add]
    congr 2
    abel

@[simp] lemma hE_fst {q : ℕ} (t : K) (x : E (.mk q)) : (hE t x).fst = 0 := rfl

@[simp] lemma hE_snd {q : ℕ} (t : K) (x : E (.mk q)) :
    (hE t x).snd = cone t (x.snd - sig t x.snd) := rfl

/-- The differential. -/
noncomputable def bdE (q : ℕ) (x : E (.mk (q + 1))) : E (.mk q) :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • ext (pull (SimplexCategory.δ i)) x

lemma bdE_snd (q : ℕ) (x : E (.mk (q + 1))) : (bdE q x).snd = bdM q x.snd := by
  rw [bdE, TrivSqZeroExt.snd_sum, bdM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TrivSqZeroExt.snd_smul, ext_snd]

lemma bdE_fst_zero (q : ℕ) (x : E (.mk (q + 1))) (hx : x.fst = 0) : (bdE q x).fst = 0 := by
  rw [bdE, TrivSqZeroExt.fst_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [TrivSqZeroExt.fst_smul, ext_fst, hx, smul_zero]

lemma bdE_ext_sig (q : ℕ) (t : K) (x : E (.mk (q + 1))) :
    bdE q (ext (sig t) x) = ext (sig t) (bdE q x) := by
  rw [bdE, bdE, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  exact TrivSqZeroExt.ext (by simp) (by simp [pull_sig])

lemma bdE_hE_zero (t : K) (x : E (.mk 0)) : bdE 0 (hE t x) = x - ext (sig t) x := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [bdE_fst_zero _ _ (hE_fst _ _), TrivSqZeroExt.fst_sub, ext_fst, sub_self]
  · rw [bdE_snd, hE_snd, bdM_cone_zero, map_sub, sig_sig, sub_self, sub_zero,
      TrivSqZeroExt.snd_sub, ext_snd]

lemma bdE_hE_succ (q : ℕ) (t : K) (x : E (.mk (q + 1))) :
    bdE (q + 1) (hE t x) + hE t (bdE q x) = x - ext (sig t) x := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, bdE_fst_zero _ _ (hE_fst _ _), hE_fst, TrivSqZeroExt.fst_sub,
      ext_fst, sub_self, add_zero]
  · rw [TrivSqZeroExt.snd_add, bdE_snd, hE_snd, hE_snd, bdE_snd, bdM_cone, bdM_sub, bdM_sig,
      sub_add_cancel, TrivSqZeroExt.snd_sub, ext_snd]

/-! ### The diagram -/

/-- The group. -/
abbrev G1 := ℕ → Multiplicative (ZMod 2)

/-- The coordinates of a group element. -/
def co (g : G1) (n : ℕ) : K := Multiplicative.toAdd (g n)

lemma co_mul (g g' : G1) (n : ℕ) : co (g * g') n = co g n + co g' n := rfl

/-- The conditions defining the ring in bidegree `(m, q)`: the `n`-th component is a locally
constant equivariant function with values in chains on the `n`-skeleton, and all components have
the same image over a point. -/
def InD (m q : SimplexCategory) (f : (Fin (m.len + 1) → G1) → ℕ → E q) : Prop :=
  (∀ n, IsLocallyConstant fun h => f h n) ∧
  (∀ (g : G1) h n, f (fun i => g * h i) n = ext (flip (co g n)) (f h n)) ∧
  (∀ h n, (f h n).snd ∈ Gd n q) ∧
  (∀ h n, (f h n).fst = (f h 0).fst ∧ aug (f h n).snd = aug (f h 0).snd)

/-- The ring in bidegree `(m, q)`. -/
noncomputable def dFn (m q : SimplexCategory) : Subring ((Fin (m.len + 1) → G1) → ℕ → E q) where
  carrier := {f | InD m q f}
  mul_mem' := fun {a b} ha hb => ⟨fun n => (ha.1 n).mul (hb.1 n), fun g h n => by
      simp only [Pi.mul_apply, ha.2.1 g h, hb.2.1 g h, map_mul],
    fun h n => by
      simp only [Pi.mul_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      exact add_mem (Submodule.smul_mem _ _ (hb.2.2.1 h n)) (Submodule.smul_mem _ _ (ha.2.2.1 h n)),
    fun h n => by
      simp only [Pi.mul_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
        map_add, map_smul, (ha.2.2.2 h n).1, (ha.2.2.2 h n).2, (hb.2.2.2 h n).1,
        (hb.2.2.2 h n).2, and_self]⟩
  one_mem' := ⟨fun n => IsLocallyConstant.const 1, fun g h n => by
      simp only [Pi.one_apply, map_one],
    fun h n => by simp only [Pi.one_apply, TrivSqZeroExt.snd_one, zero_mem],
    fun h n => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨fun n => (ha.1 n).add (hb.1 n), fun g h n => by
      simp only [Pi.add_apply, ha.2.1 g h, hb.2.1 g h, map_add],
    fun h n => by
      simp only [Pi.add_apply, TrivSqZeroExt.snd_add]
      exact add_mem (ha.2.2.1 h n) (hb.2.2.1 h n),
    fun h n => by
      simp only [Pi.add_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add,
        (ha.2.2.2 h n).1, (ha.2.2.2 h n).2, (hb.2.2.2 h n).1, (hb.2.2.2 h n).2, and_self]⟩
  zero_mem' := ⟨fun n => IsLocallyConstant.const 0, fun g h n => by
      simp only [Pi.zero_apply, map_zero],
    fun h n => by simp only [Pi.zero_apply, TrivSqZeroExt.snd_zero, zero_mem],
    fun h n => by simp⟩
  neg_mem' := fun {a} ha => ⟨fun n => (ha.1 n).neg, fun g h n => by
      simp only [Pi.neg_apply, ha.2.1 g h, map_neg],
    fun h n => by
      simp only [Pi.neg_apply, TrivSqZeroExt.snd_neg]
      exact neg_mem (ha.2.2.1 h n),
    fun h n => by
      simp only [Pi.neg_apply, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, map_neg,
        (ha.2.2.2 h n).1, (ha.2.2.2 h n).2, and_self]⟩

lemma inD_pull {m q q' : SimplexCategory} (θ : q' ⟶ q) {f : (Fin (m.len + 1) → G1) → ℕ → E q}
    (hf : InD m q f) : InD m q' (fun h n => ext (pull θ) (f h n)) :=
  ⟨fun n => (hf.1 n).comp _, fun g h n => by
      beta_reduce
      rw [hf.2.1 g h]
      exact TrivSqZeroExt.ext (by simp) (by simp [pull_flip]),
    fun h n => by rw [ext_snd]; exact pull_mem θ (hf.2.2.1 h n),
    fun h n => by simp only [ext_fst, ext_snd, aug_pull]; exact hf.2.2.2 h n⟩

/-- The diagram. -/
noncomputable def dhat : SimplexCategory ⥤ SRing where
  obj m :=
    { obj := fun q => CommRingCat.of (dFn m q.unop)
      map := fun {q q'} θ => CommRingCat.ofHom
        ((((ext (pull θ.unop)).compLeft ℕ).compLeft (Fin (m.len + 1) → G1)).restrict
          (dFn m q.unop) (dFn m q'.unop) fun _ hf => inD_pull θ.unop hf)
      map_id := fun q => CommRingCat.hom_ext (RingHom.ext fun f => Subtype.ext
        (funext fun h => funext fun n => TrivSqZeroExt.ext (ext_fst _ _)
          ((ext_snd _ _).trans (pull_id _))))
      map_comp := fun θ θ' => CommRingCat.hom_ext (RingHom.ext fun f => Subtype.ext
        (funext fun h => funext fun n => by
          change ext (pull (θ'.unop ≫ θ.unop)) (f.1 h n) =
            ext (pull θ'.unop) (ext (pull θ.unop) (f.1 h n))
          refine TrivSqZeroExt.ext (by simp only [ext_fst]) ?_
          rw [ext_snd, ext_snd, ext_snd, pull_comp])) }
  map {m m'} α :=
    { app := fun q => CommRingCat.ofHom ((Pi.ringHom fun (h : Fin (m'.len + 1) → G1) =>
        Pi.evalRingHom (fun _ : Fin (m.len + 1) → G1 => ℕ → E q.unop)
          (fun i => h (α.toOrderHom i))).restrict (dFn m q.unop) (dFn m' q.unop)
        fun f hf => ⟨fun n => (hf.1 n).comp_continuous
            (f := fun (h : Fin (m'.len + 1) → G1) (i : Fin (m.len + 1)) => h (α.toOrderHom i))
            (continuous_pi fun _ => continuous_apply _),
          fun g h n => hf.2.1 g _ n, fun h n => hf.2.2.1 _ n, fun h n => hf.2.2.2 _ n⟩)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma inD_int {m q : SimplexCategory} {f : (Fin (m.len + 1) → G1) → ℤ} (hf : f ∈ baseFn G1 m) :
    InD m q (fun h _ => (f h : E q)) :=
  ⟨fun _ => hf.1.comp (fun z : ℤ => (z : E q)), fun g h n => by
      beta_reduce
      rw [hf.2 g h, map_intCast],
    fun h n => by rw [TrivSqZeroExt.snd_intCast]; exact zero_mem _, fun h n => ⟨rfl, rfl⟩⟩

/-- The diagram under the functions on `BG`. -/
noncomputable def dU : Under (base G1) := Under.mk (Y := dhat)
  { app := fun m =>
      { app := fun q => CommRingCat.ofHom
          (((Pi.ringHom fun _ : ℕ => Int.castRingHom (E q.unop)).compLeft
            (Fin (m.len + 1) → G1)).restrict (baseFn G1 m) (dFn m q.unop) fun _ hf => inD_int hf)
        naturality := fun q q' θ => CommRingCat.hom_ext (RingHom.ext fun f => Subtype.ext
          (funext fun h => funext fun n => (map_intCast (ext (pull θ.unop)) _).symm)) }
    naturality := fun _ _ _ => rfl }

noncomputable instance instRingD (m q : SimplexCategory) : CommRing (dFn m q) :=
  (dFn m q).toCommRing

noncomputable instance instGroupD (m q : SimplexCategory) : AddCommGroup (dFn m q) :=
  (instRingD m q).toRing.toAddCommGroup

noncomputable instance instGroupT (m q : SimplexCategory) :
    AddCommGroup (dFn (.mk 0) q ⊗[ℤ] baseFn G1 m) := TensorProduct.addCommGroup

/-- Evaluation. -/
noncomputable def ev {m q : SimplexCategory} (h : Fin (m.len + 1) → G1) (n : ℕ) : dFn m q →+* E q :=
  (Pi.evalRingHom (fun _ : ℕ => E q) n).comp
    ((Pi.evalRingHom (fun _ : Fin (m.len + 1) → G1 => ℕ → E q) h).comp (dFn m q).subtype)

lemma ev_ext {m q : SimplexCategory} {f g : dFn m q} (h : ∀ x n, ev x n f = ev x n g) : f = g :=
  Subtype.ext (funext fun x => funext fun n => h x n)

/-- The differential of the diagram on the concrete rings. -/
noncomputable def bdD (m : SimplexCategory) (q : ℕ) : dFn m (.mk (q + 1)) →+ dFn m (.mk q) :=
  bd (dhat.obj m) q

lemma ev_bd {m : SimplexCategory} {q : ℕ} (f : dFn m (.mk (q + 1))) (h : Fin (m.len + 1) → G1)
    (n : ℕ) : ev h n (bdD m q f) = bdE q (ev h n f) := by
  have h1 : bdD m q f = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
      (((dhat.obj m).map (SimplexCategory.δ i).op).hom f : dFn m (.mk q)) := bd_apply _ _ _
  exact (congrArg (ev h n) h1).trans ((map_sum (ev h n) _ _).trans
    (Finset.sum_congr rfl fun i _ => map_zsmul (ev h n) _ _))

/-! ### Two operators on the diagram -/

lemma lc_co {m : SimplexCategory} (n : ℕ) :
    IsLocallyConstant fun h : Fin (m.len + 1) → G1 => co (h 0) n := by
  rw [IsLocallyConstant.iff_continuous]
  exact continuous_toAdd.comp ((continuous_apply n).comp (continuous_apply 0))

lemma flip_flip_self {q : SimplexCategory} (s : K) (v : M q) : flip s (flip s v) = v := by
  rw [flip_flip, CharTwo.add_self_eq_zero, flip_zero]

/-- Replace the components beyond `N` by constant simplices. -/
noncomputable def SOp (N : ℕ) {m q : SimplexCategory} : dFn m q →+ dFn m q where
  toFun f := ⟨fun h n => if n ≤ N then f.1 h n else ext (sig (co (h 0) n)) (f.1 h n), by
    refine ⟨fun n => ?_, fun g h n => ?_, fun h n => ?_, fun h n => ?_⟩
    · by_cases hn : n ≤ N
      · simp only [hn, if_true]; exact f.2.1 n
      · simp only [hn, if_false]
        exact (f.2.1 n).comp₂ (lc_co n) (fun x t => ext (sig t) x)
    · by_cases hn : n ≤ N
      · simp only [hn, if_true]; exact f.2.2.1 g h n
      · simp only [hn, if_false]
        rw [f.2.2.1 g h n, co_mul]
        exact TrivSqZeroExt.ext (by simp) (by simp [flip_sig])
    · by_cases hn : n ≤ N
      · simp only [hn, if_true]; exact f.2.2.2.1 h n
      · simp only [hn, if_false, ext_snd]
        exact sig_mem _ _
    · by_cases hn : n ≤ N
      · simp only [hn, Nat.zero_le, if_true]; exact f.2.2.2.2 h n
      · simp only [hn, Nat.zero_le, if_true, if_false, ext_fst, ext_snd, aug_sig]
        exact f.2.2.2.2 h n⟩
  map_zero' := Subtype.ext (funext fun h => funext fun n => by
    change (if n ≤ N then (0 : E q) else ext (sig (co (h 0) n)) 0) = 0
    rw [map_zero, ite_self])
  map_add' f g := Subtype.ext (funext fun h => funext fun n => by
    change (if n ≤ N then f.1 h n + g.1 h n else ext (sig (co (h 0) n)) (f.1 h n + g.1 h n)) =
      (if n ≤ N then f.1 h n else ext (sig (co (h 0) n)) (f.1 h n)) +
      (if n ≤ N then g.1 h n else ext (sig (co (h 0) n)) (g.1 h n))
    split_ifs
    · rfl
    · rw [map_add])

lemma ev_S (N : ℕ) {m q : SimplexCategory} (f : dFn m q) (h : Fin (m.len + 1) → G1) (n : ℕ) :
    ev h n (SOp N f) = if n ≤ N then ev h n f else ext (sig (co (h 0) n)) (ev h n f) := rfl

/-- The contraction of the components beyond `N`, in degrees at most `N`. -/
noncomputable def HOp (N : ℕ) {m : SimplexCategory} {q : ℕ} (hq : q ≤ N) :
    dFn m (.mk q) →+ dFn m (.mk (q + 1)) where
  toFun f := ⟨fun h n => if n ≤ N then 0 else hE (co (h 0) n) (f.1 h n), by
    refine ⟨fun n => ?_, fun g h n => ?_, fun h n => ?_, fun h n => ?_⟩
    · by_cases hn : n ≤ N
      · simp only [hn, if_true]; exact IsLocallyConstant.const 0
      · simp only [hn, if_false]
        exact (f.2.1 n).comp₂ (lc_co n) (fun x t => hE t x)
    · by_cases hn : n ≤ N
      · simp only [hn, if_true, map_zero]
      · simp only [hn, if_false]
        rw [f.2.2.1 g h n, co_mul]
        refine TrivSqZeroExt.ext (by simp) ?_
        rw [hE_snd, ext_snd, ext_snd, hE_snd, flip_cone, map_sub (flip (co g n)), flip_sig]
    · by_cases hn : n ≤ N
      · simp only [hn, if_true, TrivSqZeroExt.snd_zero, zero_mem]
      · exact gd_top (by change q + 1 ≤ n; omega) _
    · by_cases hn : n ≤ N
      · simp only [hn, Nat.zero_le, if_true, and_self]
      · simp only [hn, Nat.zero_le, if_true, if_false, hE_fst, hE_snd, TrivSqZeroExt.fst_zero,
          TrivSqZeroExt.snd_zero, map_zero, true_and]
        rw [aug_cone, map_sub, aug_sig, sub_self]⟩
  map_zero' := Subtype.ext (funext fun h => funext fun n => by
    change (if n ≤ N then (0 : E (.mk (q + 1))) else hE (co (h 0) n) 0) = 0
    rw [map_zero, ite_self])
  map_add' f g := Subtype.ext (funext fun h => funext fun n => by
    change (if n ≤ N then 0 else hE (co (h 0) n) (f.1 h n + g.1 h n)) =
      (if n ≤ N then 0 else hE (co (h 0) n) (f.1 h n)) +
      (if n ≤ N then 0 else hE (co (h 0) n) (g.1 h n))
    split_ifs
    · rw [add_zero]
    · rw [map_add])

lemma ev_H (N : ℕ) {m : SimplexCategory} {q : ℕ} (hq : q ≤ N) (f : dFn m (.mk q))
    (h : Fin (m.len + 1) → G1) (n : ℕ) :
    ev h n (HOp N hq f) = if n ≤ N then 0 else hE (co (h 0) n) (ev h n f) := rfl

lemma S_bd (N : ℕ) {m : SimplexCategory} {q : ℕ} (f : dFn m (.mk (q + 1))) :
    bdD m q (SOp N f) = SOp N (bdD m q f) := by
  refine ev_ext fun h n => ?_
  rw [ev_bd, ev_S, ev_S, ev_bd]
  split_ifs
  · rfl
  · exact bdE_ext_sig _ _ _

lemma S_S (N : ℕ) {m q : SimplexCategory} (f : dFn m q) : SOp N (SOp N f) = SOp N f := by
  refine ev_ext fun h n => ?_
  rw [ev_S, ev_S]
  split_ifs
  · rfl
  · exact TrivSqZeroExt.ext (by simp) (by simp [sig_sig])

lemma bdE_zero (q : ℕ) : bdE q 0 = 0 := by simp [bdE]

/-- On cycles the contraction shows that `f` and `SOp N f` are homologous. -/
lemma homot (N : ℕ) {m : SimplexCategory} {q : ℕ} (hq : q ≤ N) (f : dFn m (.mk q))
    (hf : IsCycle (dhat.obj m) q f) : bdD m q (HOp N hq f) = f - SOp N f := by
  refine ev_ext fun h n => ?_
  rw [ev_bd, ev_H, map_sub, ev_S]
  split_ifs with hn
  · rw [bdE_zero, sub_self]
  cases q with
  | zero => exact bdE_hE_zero _ _
  | succ q =>
    have h1 : bdD m q f = 0 := hf
    have h2 := ev_bd f h n
    rw [h1, map_zero] at h2
    have h3 := bdE_hE_succ q (co (h 0) n) (ev h n f)
    rwa [← h2, map_zero, add_zero] at h3

/-! ### The Segal condition -/

lemma lc_pi {X ι : Type} [TopologicalSpace X] [Finite ι] {Y : ι → Type} {f : ∀ i, X → Y i}
    (h : ∀ i, IsLocallyConstant (f i)) : IsLocallyConstant fun x i => f i x := by
  letI : ∀ i, TopologicalSpace (Y i) := fun _ => ⊥
  haveI : ∀ i, DiscreteTopology (Y i) := fun _ => ⟨rfl⟩
  rw [IsLocallyConstant.iff_continuous]
  exact continuous_pi fun i => (IsLocallyConstant.iff_continuous _).1 (h i)

lemma lc_of_factor {X Y Z : Type} [TopologicalSpace X] {p : X → Y} {A : X → Z}
    (hp : IsLocallyConstant p) (h : ∀ x y, p x = p y → A x = A y) : IsLocallyConstant A :=
  (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨{y | p y = p x}, hp.isOpen_fiber (p x), rfl, fun y hy => h y x hy⟩

/-- The Segal map on concrete rings. -/
noncomputable def sg (m q : SimplexCategory) : dFn (.mk 0) q ⊗[ℤ] baseFn G1 m →+ dFn m q :=
  ((segal dU m).app (op q)).hom.toAddMonoidHom

lemma ev_sg {m q : SimplexCategory} (a : dFn (.mk 0) q) (b : baseFn G1 m)
    (h : Fin (m.len + 1) → G1) (n : ℕ) :
    ev h n (sg m q (a ⊗ₜ b)) = b.1 h • ev (m := .mk 0) (fun _ => h 0) n a := by
  rw [zsmul_eq_mul, mul_comm]
  rfl

lemma ev_smul_left {m q : SimplexCategory} (f : dFn m q) (g : G1) (h : Fin (m.len + 1) → G1)
    (n : ℕ) : ev (fun i => g * h i) n f = ext (flip (co g n)) (ev h n f) := f.2.2.1 g h n

lemma sg_inj {m q : SimplexCategory} (w : dFn (.mk 0) q ⊗[ℤ] baseFn G1 m)
    (hw : sg m q w = 0) : w = 0 := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset w
  let p : (Fin (m.len + 1) → G1) → S → ℤ := fun h i => i.1.2.1 h
  have hp : IsLocallyConstant p := lc_pi fun i => i.1.2.2.1
  let R := hp.range_finite.toFinset
  let c : (S → ℤ) → baseFn G1 m := fun r => ⟨fun h => if p h = r then 1 else 0,
    hp.comp fun y => if y = r then (1 : ℤ) else 0, fun g h => by
      have : p (fun i => g * h i) = p h := funext fun i => i.1.2.2.2 g h
      simp only [this]⟩
  have hb : ∀ i : S, i.1.2 = ∑ r ∈ R, r i • c r := by
    intro i
    refine Subtype.ext (funext fun h => ?_)
    have e1 : (∑ r ∈ R, r i • c r : baseFn G1 m).1 h = ∑ r ∈ R, r i * (if p h = r then 1 else 0) := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [c]
    rw [e1, Finset.sum_eq_single (p h)]
    · simp [p]
    · intro r _ hr
      rw [if_neg (Ne.symm hr), mul_zero]
    · intro hr
      exact absurd (hp.range_finite.mem_toFinset.2 ⟨h, rfl⟩) hr
  have hw2 : w = ∑ r ∈ R, (∑ i : S, r i • i.1.1) ⊗ₜ[ℤ] c r := by
    rw [hS, ← Finset.sum_coe_sort S (fun i => i.1 ⊗ₜ[ℤ] i.2)]
    simp_rw [TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hb i]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [hw2]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨h, hh⟩ := hp.range_finite.mem_toFinset.1 hr
  have hz : ∑ i : S, r i • i.1.1 = 0 := by
    have h1 : ∀ n, ev (m := .mk 0) (fun _ => h 0) n (∑ i : S, r i • i.1.1) = 0 := by
      intro n
      have h2 := congrArg (ev h n) hw
      rw [hS, ← Finset.sum_coe_sort S (fun i => i.1 ⊗ₜ[ℤ] i.2), map_sum (sg m q), map_sum,
        map_zero] at h2
      rw [map_sum, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ev_sg, map_zsmul, ← hh]
    refine ev_ext fun h' n => ?_
    have h3 : h' = fun i => (h' 0 * (h 0)⁻¹) * (fun _ : Fin (0 + 1) => h 0) i := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp
    rw [h3, map_zero]
    refine (ev_smul_left _ (h' 0 * (h 0)⁻¹) (fun _ => h 0) n).trans ?_
    rw [h1, map_zero]
  rw [hz, TensorProduct.zero_tmul]

lemma sg_surj (N : ℕ) {m q : SimplexCategory} (f : dFn m q) (hf : SOp N f = f) :
    ∃ w, sg m q w = f := by
  classical
  let A : (Fin (m.len + 1) → G1) → ℕ → E q := fun h n => ext (flip (co (h 0) n)) (f.1 h n)
  have hAf : ∀ h n, ext (flip (co (h 0) n)) (A h n) = f.1 h n := fun h n =>
    TrivSqZeroExt.ext (by simp [A]) (by simp [A, flip_flip_self])
  have hinv : ∀ (g : G1) h, A (fun i => g * h i) = A h := fun g h => funext fun n => by
    simp only [A, f.2.2.1 g h n, co_mul]
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [ext_snd, ext_snd, ext_snd, flip_flip, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  let p : (Fin (m.len + 1) → G1) → Fin (N + 1) → E q × K := fun h k => (f.1 h k, co (h 0) k)
  have hp : IsLocallyConstant p := lc_pi fun k => (f.2.1 k).prodMk (lc_co k)
  have hA : IsLocallyConstant A := lc_of_factor hp fun h h' e => funext fun n => by
    by_cases hn : n ≤ N
    · have e1 := congrFun e ⟨n, by omega⟩
      have e2 : f.1 h n = f.1 h' n := congrArg Prod.fst e1
      have e3 : co (h 0) n = co (h' 0) n := congrArg Prod.snd e1
      simp only [A, e2, e3]
    · have e2 : f.1 h 0 = f.1 h' 0 := congrArg Prod.fst (congrFun e ⟨0, by omega⟩)
      have key : ∀ h, A h n = TrivSqZeroExt.inl (f.1 h 0).fst +
          TrivSqZeroExt.inr (Finsupp.single (fun _ => 0) (aug (f.1 h 0).snd)) := by
        intro h
        have h1 : f.1 h n = ext (sig (co (h 0) n)) (f.1 h n) := by
          have h2 := ev_S N f h n
          rw [hf, if_neg hn] at h2
          exact h2
        have h3 := f.2.2.2.2 h n
        simp only [A]
        rw [h1]
        refine TrivSqZeroExt.ext (by simp [h3.1]) ?_
        simp only [ext_snd, sig_eq, flip_single, CharTwo.add_self_eq_zero, h3.2,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [key, key, e2]
  let R := hA.range_finite.toFinset
  let a : R → dFn (.mk 0) q := fun v => ⟨fun h n => ext (flip (co (h 0) n)) (v.1 n), by
    obtain ⟨h0, hh0⟩ := hA.range_finite.mem_toFinset.1 v.2
    refine ⟨fun n => (lc_co n).comp fun t => ext (flip t) (v.1 n), fun g h n => ?_,
      fun h n => ?_, fun h n => ?_⟩
    · beta_reduce
      rw [co_mul]
      exact TrivSqZeroExt.ext (by simp) (by simp [flip_flip])
    · rw [ext_snd, ← hh0]
      simp only [A, ext_snd]
      exact flip_mem _ (flip_mem _ (f.2.2.2.1 h0 n))
    · rw [← hh0]
      simp only [A, ext_fst, ext_snd, aug_flip]
      exact f.2.2.2.2 h0 n⟩
  let c : R → baseFn G1 m := fun v => ⟨fun h => if A h = v.1 then 1 else 0,
    hA.comp fun y => if y = v.1 then (1 : ℤ) else 0, fun g h => by simp only [hinv g h]⟩
  refine ⟨∑ v, a v ⊗ₜ c v, ev_ext fun h n => ?_⟩
  have hmem : A h ∈ R := hA.range_finite.mem_toFinset.2 ⟨h, rfl⟩
  rw [map_sum (sg m q), map_sum, Finset.sum_eq_single ⟨A h, hmem⟩]
  · rw [ev_sg]
    have : (c ⟨A h, hmem⟩).1 h = 1 := if_pos rfl
    rw [this, one_smul]
    exact hAf h n
  · intro v _ hv
    rw [ev_sg]
    have : (c v).1 h = 0 := if_neg fun h' => hv (Subtype.ext h'.symm)
    rw [this, zero_smul]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The contraction on the source of the Segal map. -/
noncomputable def HT (N : ℕ) (m : SimplexCategory) {q : ℕ} (hq : q ≤ N) :
    dFn (.mk 0) (.mk q) ⊗[ℤ] baseFn G1 m →ₗ[ℤ] dFn (.mk 0) (.mk (q + 1)) ⊗[ℤ] baseFn G1 m :=
  TensorProduct.map (HOp N hq).toIntLinearMap LinearMap.id

lemma sg_HT (N : ℕ) (m : SimplexCategory) {q : ℕ} (hq : q ≤ N)
    (w : dFn (.mk 0) (.mk q) ⊗[ℤ] baseFn G1 m) :
    sg m (.mk (q + 1)) (HT N m hq w) = HOp N hq (sg m (.mk q) w) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, AddMonoidHom.map_zero, AddMonoidHom.map_zero,
      AddMonoidHom.map_zero]
  | add a b ha hb => rw [LinearMap.map_add, AddMonoidHom.map_add, AddMonoidHom.map_add,
      AddMonoidHom.map_add, ha, hb]
  | tmul a b =>
    refine ev_ext fun h n => ?_
    rw [ev_H, ev_sg]
    refine (ev_sg _ _ h n).trans ?_
    change b.1 h • ev _ n (HOp N hq a) = _
    rw [ev_H]
    split_ifs
    · rw [smul_zero]
    · rw [map_zsmul]

/-- The differential of the source of the Segal map. -/
noncomputable def bdT (m : SimplexCategory) (q : ℕ) :
    dFn (.mk 0) (.mk (q + 1)) ⊗[ℤ] baseFn G1 m →+ dFn (.mk 0) (.mk q) ⊗[ℤ] baseFn G1 m :=
  bd (tens (dhat.obj (.mk 0)) (baseFn G1 m)) q

lemma sg_bd (m : SimplexCategory) (q : ℕ) (w : dFn (.mk 0) (.mk (q + 1)) ⊗[ℤ] baseFn G1 m) :
    sg m (.mk q) (bdT m q w) = bdD m q (sg m (.mk (q + 1)) w) :=
  bd_nat (segal dU m) q w

lemma segal_equiv (m : SimplexCategory) : IsWeakEquiv (segal dU m) := by
  intro q
  constructor
  · intro y hy
    let y' : dFn m (.mk q) := y
    obtain ⟨w, hw⟩ := sg_surj q (SOp q y') (S_S q y')
    have h1 := homot q le_rfl y' hy
    refine ⟨w, ?_, HOp q le_rfl y', ?_⟩
    · cases q with
      | zero => trivial
      | succ q =>
        refine sg_inj _ ?_
        have h2 : bdD m q y' = 0 := hy
        refine (sg_bd m q w).trans ?_
        rw [hw, S_bd, h2]
        exact AddMonoidHom.map_zero _
    · change y' = sg m (.mk q) w + bdD m q (HOp q le_rfl y')
      rw [h1, hw]
      abel
  · rintro w hw ⟨z, hz⟩
    let w' : dFn (.mk 0) (.mk q) ⊗[ℤ] baseFn G1 m := w
    let z' : dFn m (.mk (q + 1)) := z
    have hz' : sg m (.mk q) w' = bdD m q z' := hz
    obtain ⟨u, hu⟩ := sg_surj q (SOp q z') (S_S q z')
    have hc : IsCycle (dhat.obj m) q (sg m (.mk q) w') := by
      cases q with
      | zero => trivial
      | succ q =>
        have h2 : bdT m q w' = 0 := hw
        refine (sg_bd m q w').symm.trans ?_
        rw [h2]
        exact AddMonoidHom.map_zero _
    refine ⟨HT q m le_rfl w' + u, ?_⟩
    change w' = bdT m q (HT q m le_rfl w' + u)
    rw [← sub_eq_zero]
    refine sg_inj _ ?_
    rw [AddMonoidHom.map_sub, sg_bd, AddMonoidHom.map_add, AddMonoidHom.map_add, sg_HT, homot q le_rfl _ hc, hu, S_bd, ← hz']
    abel

/-! ### The diagram has no homotopy fixed points of open subgroups -/

lemma sumK (g : K → K) : ∑ t, g t = g 0 + g 1 := Fin.sum_univ_two g

lemma sum_cons (m : ℕ) (F : (Fin (m + 1) → K) → K) :
    ∑ b, F b = ∑ b : Fin m → K, F (Fin.cons 0 b) + ∑ b : Fin m → K, F (Fin.cons 1 b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => K)).sum_comp, Fintype.sum_prod_type]
  exact sumK _

lemma cons_shift {m : ℕ} (b : Fin m → K) :
    (Fin.cons 1 (fun i => 1 + b i) : Fin (m + 1) → K) =
      fun i => 1 + (Fin.cons 0 b : Fin (m + 1) → K) i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

lemma sum_shift (m : ℕ) (F : (Fin m → K) → K) : ∑ b : Fin m → K, F (fun i => 1 + b i) = ∑ b, F b :=
  Equiv.sum_comp (Equiv.addLeft (fun _ : Fin m => (1 : K))) F

/-- The combinatorial core: no equivariant chain map from the free contractible space to the
`n`-skeleton has augmentation one. -/
lemma core (n : ℕ) (y : ∀ m : ℕ, (Fin (m + 1) → K) → M (.mk m))
    (h1 : ∀ m b, bdM m (y (m + 1) b) = ∑ i : Fin (m + 2), y m (fun j => b (i.succAbove j)))
    (h2 : ∀ m b, y m (fun i => 1 + b i) = flip 1 (y m b))
    (h3 : ∀ b, aug (y 0 b) = 1) (h4 : ∀ b, y (n + 1) b ∈ Gd n (.mk (n + 1))) : False := by
  have hs : ∀ m, ∑ b, alt 0 m (y m b) =
      ∑ b : Fin m → K, (alt 0 m (y m (Fin.cons 0 b)) + alt 1 m (y m (Fin.cons 0 b))) := by
    intro m
    rw [sum_cons, Finset.sum_add_distrib, ← sum_shift m (fun b => alt 0 m (y m (Fin.cons 1 b)))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cons_shift, h2, alt_flip]
  have hc : ∀ m, ∑ b, alt 0 (m + 1) (y (m + 1) b) = ∑ b, alt 0 m (y m b) := by
    intro m
    rw [hs (m + 1)]
    have e1 : ∀ b : Fin (m + 1) → K, alt 0 (m + 1) (y (m + 1) (Fin.cons 0 b)) +
        alt 1 (m + 1) (y (m + 1) (Fin.cons 0 b)) =
        ∑ i : Fin (m + 2), alt 0 m (y m (fun j => (Fin.cons 0 b : Fin (m + 2) → K) (i.succAbove j)))
        := fun b => by rw [← alt_bdM, h1, map_sum]
    rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_comm, Fin.sum_univ_succ]
    have e2 : ∀ i : Fin (m + 1), ∑ b : Fin (m + 1) → K,
        alt 0 m (y m (fun j => (Fin.cons 0 b : Fin (m + 2) → K) (i.succ.succAbove j))) = 0 := by
      intro i
      refine Finset.sum_involution (fun b _ => Function.update b i (b i + 1)) ?_ ?_
        (fun _ _ => Finset.mem_univ _) ?_
      · intro b _
        have e3 : (fun j => (Fin.cons 0 (Function.update b i (b i + 1)) : Fin (m + 2) → K)
            (i.succ.succAbove j)) =
            fun j => (Fin.cons 0 b : Fin (m + 2) → K) (i.succ.succAbove j) := by
          funext j
          have hne : i.succ.succAbove j ≠ i.succ := Fin.succAbove_ne _ _
          revert hne
          refine Fin.cases ?_ (fun k => ?_) (i.succ.succAbove j)
          · intro _; rfl
          · intro hne
            have : k ≠ i := fun h => hne (by rw [h])
            simp only [Fin.cons_succ, Function.update_of_ne this]
        rw [e3, CharTwo.add_self_eq_zero]
      · intro b _ _ h
        have := congrFun h i
        rw [Function.update_self] at this
        have h01 : (1 : K) ≠ 0 := by decide
        exact h01 (add_eq_left.1 this)
      · intro b _
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · simp only [Function.update_of_ne hj]
    rw [Finset.sum_eq_zero fun i _ => e2 i, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
  have h0 : ∑ b, alt 0 0 (y 0 b) = 1 := by
    rw [hs 0, Finset.sum_congr rfl fun b _ => alt_zero _, Finset.sum_congr rfl fun b _ => h3 _]
    simp
  have hall : ∀ m, ∑ b, alt 0 m (y m b) = 1 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih => rw [hc, ih]
  have hend := hall (n + 1)
  rw [Finset.sum_eq_zero fun b _ => alt_good n (h4 b)] at hend
  exact absurd hend (by decide)

/-- The class which is not a homotopy fixed point of any open subgroup. -/
noncomputable def eps : dFn (.mk 0) (.mk 0) :=
  ⟨fun h n => TrivSqZeroExt.inr (Finsupp.single (fun _ => co (h 0) n) 1),
    fun n => (lc_co n).comp fun t => TrivSqZeroExt.inr (Finsupp.single (fun _ => t) 1),
    fun g h n => TrivSqZeroExt.ext (by simp) (by simp [co_mul]),
    fun h n => gd_top (Nat.zero_le _) _,
    fun h n => by simp⟩

lemma not_smooth : ¬ Smooth dU := by
  intro hsm
  obtain ⟨H, hH, x, ⟨z, hz⟩, hx⟩ := hsm eps
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hH 1 H.one_mem
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  have hs : ∀ s : K, (Pi.mulSingle n (Multiplicative.ofAdd s) : G1) ∈ H := by
    intro s
    refine hIu fun i hi => ?_
    have hne : i ≠ n := fun h => hn (h ▸ hi)
    rw [Pi.mulSingle_eq_of_ne hne]
    exact (hu i hi).2
  let ι : ∀ m : ℕ, (Fin (m + 1) → K) → (Fin (m + 1) → G1) :=
    fun m b i => Pi.mulSingle n (Multiplicative.ofAdd (b i))
  let x' : ∀ m : ℕ, dFn (.mk m) (.mk m) := x
  refine core n (fun m b => (ev (m := .mk m) (ι m b) n (x' m)).snd) (fun m b => ?_) (fun m b => ?_)
    (fun b => ?_) (fun b => ?_)
  · have e1 := congrArg (ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n) (hx m)
    have e2 : ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n (dH dU H hH m m (x m)) =
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          ev (m := .mk m) (ι m fun j => b (i.succAbove j)) n (x' m) := by
      rw [dH_apply, cobd_apply]
      refine (map_mul (ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n) _ _).trans ?_
      have e3 : ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n (idem dU H hH (m + 1) m) =
          (((eFn H hH (.mk (m + 1))).1 (ι (m + 1) b) : ℤ) : E (.mk m)) := rfl
      have e6 : (eFn H hH (.mk (m + 1))).1 (ι (m + 1) b) = 1 :=
        eFn_one fun i => H.mul_mem (H.inv_mem (hs _)) (hs _)
      have e7 : ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n (idem dU H hH (m + 1) m) = 1 := by
        rw [e3, e6, Int.cast_one]
      refine (congrArg₂ (· * ·) e7 rfl).trans ((one_mul _).trans ?_)
      refine (map_sum (ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n) _ _).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact map_zsmul (ev (m := .mk (m + 1)) (q := .mk m) (ι (m + 1) b) n) _ _
    have e4 := (ev_bd (x' (m + 1)) (ι (m + 1) b) n).symm.trans (e1.trans e2)
    have e5 := congrArg TrivSqZeroExt.snd e4
    rw [bdE_snd, TrivSqZeroExt.snd_sum] at e5
    refine e5.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [TrivSqZeroExt.snd_smul, pm_smul]
  · have e1 : ι m (fun i => 1 + b i) =
        fun i => (Pi.mulSingle n (Multiplicative.ofAdd (1 : K)) : G1) * ι m b i := by
      funext i
      change (Pi.mulSingle n (Multiplicative.ofAdd (1 + b i)) : G1) = _
      rw [ofAdd_add]
      exact Pi.mulSingle_mul (f := fun _ : ℕ => Multiplicative (ZMod 2)) n _ _
    simp only
    rw [e1]
    refine (congrArg TrivSqZeroExt.snd (ev_smul_left (m := .mk m) (x' m) _ (ι m b) n)).trans ?_
    rw [ext_snd]
    congr 2
    exact congrArg Multiplicative.toAdd
      (Pi.mulSingle_eq_same (M := fun _ : ℕ => Multiplicative (ZMod 2)) n _)
  · let z' : dFn (.mk 0) (.mk (0 + 1)) := z
    have e1 : x' 0 = eps + bdD (.mk 0) 0 z' := hz
    have e5 : ev (m := .mk 0) (q := .mk 0) (ι 0 b) n (x' 0) =
        ev (m := .mk 0) (q := .mk 0) (ι 0 b) n eps + bdE 0 (ev (m := .mk 0) (ι 0 b) n z') :=
      (congrArg (ev (m := .mk 0) (q := .mk 0) (ι 0 b) n) e1).trans
        ((map_add (ev (m := .mk 0) (q := .mk 0) (ι 0 b) n) _ _).trans
          (congrArg _ (ev_bd z' (ι 0 b) n)))
    simp only
    rw [e5, TrivSqZeroExt.snd_add, map_add, bdE_snd]
    have e2 : aug (ev (ι 0 b) n eps).snd = 1 := aug_single _ _
    have e3 : ∀ v : M (.mk (0 + 1)), aug (bdM 0 v) = 0 := by
      intro v
      rw [bdM, map_sum, Finset.sum_congr rfl fun i _ => by rw [pm_smul, aug_pull]]
      rw [Fin.sum_univ_two, CharTwo.add_self_eq_zero]
    exact (congrArg₂ (· + ·) e2 (e3 _)).trans (add_zero _)
  · exact (x' (n + 1)).2.2.2.1 _ n

end Aux368809

theorem OMA.solution : type_of% @OMA.S_mo_368809.main := by
  refine ⟨⟨Aux368809.dU, Aux368809.segal_equiv⟩, ?_⟩
  rintro ⟨S, hS⟩
  exact Aux368809.not_smooth ((Aux368809.smooth_iff hS).2 (Aux368809.smooth_strict S))
