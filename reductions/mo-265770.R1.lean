import OMAStatements.S_mo_265770
import Mathlib

/-!
# Algebraic reduction of Whitehead's asphericity conjecture (`mo-265770`)

This reduction decomposes `OMA.S_mo_265770.main` (injectivity of `relationMap R` implies
injectivity of `relationMap S` for every `S ⊆ R`, over any generator type `X : Type u`)
into three `Type 0` pillars following Bartholdi, Ionin, Kuzminskiy, and Mikhailov
(`arXiv:2612.22493`) and the identity-matrix group-equation theorem:

- Inside `main`, we unconditionally prove:
  1. Algebraic Universal Cover (via Mathlib's Nielsen-Schreier theorem `subgroupIsFreeOfIsFree`),
  2. Countable Finite-Subpresentation Descent (eliminating `universe u` to `X = ℕ`,
     trivial ambient presentation `Subgroup.normalClosure R = ⊤`, `ℤ`-linearly independent
     relator abelianizations, and finite `S : Finset (FreeGroup ℕ)`),
  3. Balanced Subpresentation Triviality from `H1` via dual-functional variable substitution.
- `H1`: Identity-matrix systems of equations over arbitrary groups (`Type 0`).
- `H2`: Simultaneous `st`-ordering of a nested chain of cut-vertex-free finite simple graphs.
- `H3`: Combinatorial minimal counterexample and dart counting, deriving the countable
  trivial-group finite-subpresentation case from balanced subpresentation triviality and
  simultaneous `st`-ordering.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_265770_R1

open OMA.S_mo_265770

universe u

/-- Pillar 1: Identity-matrix systems of equations over arbitrary groups have coefficient
injectivity (special case of the Kervaire-Laudenbach-Howie conjecture). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (m : ℕ) (w : Fin m → Monoid.Coprod G (FreeGroup (Fin m))),
    (∀ i j : Fin m,
      Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
        (FreeGroup.lift fun k => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) (w i) =
      if i = j then Multiplicative.ofAdd (1 : ℤ) else 1) →
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl)

/-- Pillar 2: Simultaneous `st`-ordering for a nested chain of cut-vertex-free finite
simple graphs (Bartholdi-Ionin-Kuzminskiy-Mikhailov, Lemma 5.2). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (G : Fin n → SimpleGraph V),
    (∀ (i j : Fin n), i ≤ j → G j ≤ G i) →
    (∀ (d : Fin n) (u v w : V),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩) →
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ (d : Fin n) (u : V),
        ((∃ v : V, (G d).Reachable u v ∧ ord v < ord u) →
          ∃ v : V, (G d).Adj u v ∧ ord v < ord u) ∧
        ((∃ v : V, (G d).Reachable u v ∧ ord u < ord v) →
          ∃ v : V, (G d).Adj u v ∧ ord u < ord v)

/-- Pillar 3: Combinatorial minimal counterexample and dart counting prove the countable
trivial-group finite-subpresentation case from balanced subpresentation triviality and
simultaneous `st`-ordering. -/
def H3 : Prop :=
  (∀ (R : Set (FreeGroup ℕ)),
    Subgroup.normalClosure R = ⊤ →
    Function.Injective
      (FreeAbelianGroup.lift fun r : R =>
        (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
    ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ),
      (F : Set (FreeGroup ℕ)) ⊆ R → F.card = E.card →
      ∀ (r : F → FreeGroup E), (∀ x : F, FreeGroup.map Subtype.val (r x) = x.1) →
        Subsingleton (PresentedGroup (Set.range r))) →
  (∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (G : Fin n → SimpleGraph V),
    (∀ (i j : Fin n), i ≤ j → G j ≤ G i) →
    (∀ (d : Fin n) (u v w : V),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩) →
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ (d : Fin n) (u : V),
        ((∃ v : V, (G d).Reachable u v ∧ ord v < ord u) →
          ∃ v : V, (G d).Adj u v ∧ ord v < ord u) ∧
        ((∃ v : V, (G d).Reachable u v ∧ ord u < ord v) →
          ∃ v : V, (G d).Adj u v ∧ ord u < ord v)) →
  ∀ (R : Set (FreeGroup ℕ)),
    Subgroup.normalClosure R = ⊤ →
    Function.Injective
      (FreeAbelianGroup.lift fun r : R =>
        (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
    ∀ (S : Finset (FreeGroup ℕ)),
      (S : Set (FreeGroup ℕ)) ⊆ R →
      Function.Injective (relationMap (S : Set (FreeGroup ℕ)))

section Proofs

private lemma fg_map_comp {A B C : Type*} (f : A → B) (g : B → C) (w : FreeGroup A) :
    FreeGroup.map (g ∘ f) w = FreeGroup.map g (FreeGroup.map f w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a => rfl
  | inv_of a => simp [FreeGroup.map.of]
  | mul x y hx hy => simp [hx, hy]

private lemma fag_hom_ext {α G : Type*} [AddCommGroup G] {f g : FreeAbelianGroup α →+ G}
    (h : ∀ x, f (FreeAbelianGroup.of x) = g (FreeAbelianGroup.of x)) : f = g := by
  ext x
  exact h x

private lemma fag_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  classical
  let g : FreeAbelianGroup β →+ FreeAbelianGroup α :=
    FreeAbelianGroup.lift fun b =>
      if h : ∃ a, f a = b then FreeAbelianGroup.of (Classical.choose h) else 0
  have hcomp : g.comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ := by
    refine fag_hom_ext fun a => ?_
    have ha : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, g,
      FreeAbelianGroup.lift_apply_of, dif_pos ha, AddMonoidHom.id_apply]
    congr 1
    exact hf (Classical.choose_spec ha)
  intro x y hxy
  have h1 := DFunLike.congr_fun hcomp x
  have h2 := DFunLike.congr_fun hcomp y
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h1 h2
  rw [← h1, ← h2, hxy]

private lemma map_mem_commutator {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x : G} (hx : x ∈ commutator G) : f x ∈ commutator H := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hx ⊢
  rw [← Abelianization.map_of, hx, map_one]

private lemma list_map_toList_prod {α M : Type*} [CommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma abWord_comp_map {X Y : Type*} (f : X → Y) (w : FreeGroup X) :
    (FreeGroup.lift (fun y : Y => Multiplicative.ofAdd (FreeAbelianGroup.of y))
      (FreeGroup.map f w)).toAdd =
    FreeAbelianGroup.map f
      (FreeGroup.lift (fun x : X => Multiplicative.ofAdd (FreeAbelianGroup.of x)) w).toAdd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [FreeAbelianGroup.map_of_apply]
  | inv_of x => simp [FreeAbelianGroup.map_of_apply]
  | mul x y hx hy =>
    simp only [map_mul, toAdd_mul, map_add, hx, hy]

private lemma relationMap_of_eq_of_mk_eq {X : Type*} (R : Set (FreeGroup X))
    (g : PresentedGroup R) (r : R) (u : FreeGroup X) (hu : PresentedGroup.mk R u = g) :
    relationMap R (FreeAbelianGroup.of (g, r)) =
      Additive.ofMul (Abelianization.of
        ⟨u * r.1 * u⁻¹, Subgroup.normalClosure_normal.conj_mem r.1
          (Subgroup.subset_normalClosure r.2) u⟩) := by
  classical
  simp only [relationMap, FreeAbelianGroup.lift_apply_of]
  set w := Classical.choose (PresentedGroup.mk_surjective R g)
  have hw : PresentedGroup.mk R w = g := Classical.choose_spec (PresentedGroup.mk_surjective R g)
  have hmem : w * u⁻¹ ∈ Subgroup.normalClosure R := by
    rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hw, hu, mul_inv_cancel]
  set n : ↥(Subgroup.normalClosure R) := ⟨w * u⁻¹, hmem⟩
  set y : ↥(Subgroup.normalClosure R) :=
    ⟨u * r.1 * u⁻¹, Subgroup.normalClosure_normal.conj_mem r.1
      (Subgroup.subset_normalClosure r.2) u⟩
  have heq :
      (⟨w * r.1 * w⁻¹, Subgroup.normalClosure_normal.conj_mem r.1
        (Subgroup.subset_normalClosure r.2) w⟩ : ↥(Subgroup.normalClosure R)) =
      n * y * n⁻¹ := by
    ext
    simp [n, y, mul_assoc]
  rw [heq]
  congr 1
  simp only [map_mul, map_inv]
  rw [mul_comm (Abelianization.of n) (Abelianization.of y), mul_assoc, mul_inv_cancel, mul_one]

/-- Part 1A: Algebraic Universal Cover via Nielsen-Schreier reduces arbitrary `(X, R, S)`
with `Injective (relationMap R)` to a trivial ambient group (`Subgroup.normalClosure R' = ⊤`)
with `ℤ`-linearly independent relator abelianizations. -/
private theorem reduce_to_trivial_group {X : Type u} (R S : Set (FreeGroup X)) (hSR : S ⊆ R)
    (hR : Function.Injective (relationMap R)) :
    ∃ (Y : Type u) (R' S' : Set (FreeGroup Y)),
      S' ⊆ R' ∧
      Subgroup.normalClosure R' = ⊤ ∧
      Function.Injective
        (FreeAbelianGroup.lift fun r : R' =>
          (FreeGroup.lift (fun y : Y => Multiplicative.ofAdd (FreeAbelianGroup.of y)) r.1).toAdd) ∧
      (Function.Injective (relationMap S') → Function.Injective (relationMap S)) := by
  classical
  let NR : Subgroup (FreeGroup X) := Subgroup.normalClosure R
  let NS : Subgroup (FreeGroup X) := Subgroup.normalClosure S
  have hNS_le : NS ≤ NR := Subgroup.normalClosure_mono hSR
  haveI : IsFreeGroup ↥NR := subgroupIsFreeOfIsFree NR
  obtain ⟨Y, ⟨b⟩⟩ := IsFreeGroup.nonempty_basis (G := ↥NR)
  let φ : ↥NR ≃* FreeGroup Y := b.repr
  let abY : FreeGroup Y →* Multiplicative (FreeAbelianGroup Y) :=
    FreeGroup.lift fun y => Multiplicative.ofAdd (FreeAbelianGroup.of y)
  let wR : PresentedGroup R → FreeGroup X := fun g =>
    Classical.choose (PresentedGroup.mk_surjective R g)
  have hwR : ∀ g, PresentedGroup.mk R (wR g) = g := fun g =>
    Classical.choose_spec (PresentedGroup.mk_surjective R g)
  let liftRel : PresentedGroup R × R → ↥NR := fun p =>
    ⟨wR p.1 * p.2.1 * (wR p.1)⁻¹,
      Subgroup.normalClosure_normal.conj_mem p.2.1 (Subgroup.subset_normalClosure p.2.2) (wR p.1)⟩
  have hliftRel_inj : Function.Injective liftRel := by
    intro p₁ p₂ h
    apply FreeAbelianGroup.of_injective
    apply hR
    have h1 : relationMap R (FreeAbelianGroup.of p₁) = Additive.ofMul (Abelianization.of (liftRel p₁)) := by
      simp [relationMap, liftRel, wR]
    have h2 : relationMap R (FreeAbelianGroup.of p₂) = Additive.ofMul (Abelianization.of (liftRel p₂)) := by
      simp [relationMap, liftRel, wR]
    rw [h1, h2, h]
  let R' : Set (FreeGroup Y) := Set.range (φ ∘ liftRel)
  let liftS : PresentedGroup R × S → FreeGroup Y := fun p =>
    φ (liftRel (p.1, ⟨p.2.1, hSR p.2.2⟩))
  let S' : Set (FreeGroup Y) := Set.range liftS
  have hS'_sub : S' ⊆ R' := by
    rintro _ ⟨⟨g, s⟩, rfl⟩
    exact ⟨(g, ⟨s.1, hSR s.2⟩), rfl⟩
  have hconj_in : ∀ (T : Set (FreeGroup X)) (hTR : T ⊆ R)
      (H : Subgroup (FreeGroup Y)) [H.Normal],
      (∀ (g : PresentedGroup R) (t : T), φ (liftRel (g, ⟨t.1, hTR t.2⟩)) ∈ H) →
      ∀ z : FreeGroup X, z ∈ Subgroup.normalClosure T →
        ∃ hz : z ∈ NR, φ ⟨z, hz⟩ ∈ H := by
    intro T hTR H _ hH
    let K : Subgroup (FreeGroup X) := (H.comap φ.toMonoidHom).map NR.subtype
    have hle : Subgroup.normalClosure T ≤ K := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro z hz
      obtain ⟨t, ht, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
      let g := PresentedGroup.mk R u
      have hn : u * (wR g)⁻¹ ∈ NR := by
        rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hwR, mul_inv_cancel]
      have hconj_mem : u * t * u⁻¹ ∈ NR :=
        Subgroup.normalClosure_normal.conj_mem t (Subgroup.subset_normalClosure (hTR ht)) u
      refine ⟨⟨u * t * u⁻¹, hconj_mem⟩, ?_, rfl⟩
      change φ ⟨u * t * u⁻¹, hconj_mem⟩ ∈ H
      have heq : (⟨u * t * u⁻¹, hconj_mem⟩ : ↥NR) =
          ⟨u * (wR g)⁻¹, hn⟩ * liftRel (g, ⟨t, hTR ht⟩) * ⟨u * (wR g)⁻¹, hn⟩⁻¹ := by
        ext
        simp [liftRel, mul_assoc]
      rw [heq, map_mul, map_mul, map_inv]
      exact Subgroup.Normal.conj_mem ‹H.Normal› _ (hH g ⟨t, ht⟩) _
    intro z hz
    obtain ⟨x, hxH, rfl⟩ := hle hz
    exact ⟨x.2, hxH⟩
  have hNR'_top : Subgroup.normalClosure R' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨hz, hmem⟩ := hconj_in R Set.Subset.rfl (Subgroup.normalClosure R')
      (fun g r => Subgroup.subset_normalClosure ⟨(g, r), rfl⟩) (φ.symm y).1 (φ.symm y).2
    simpa using hmem
  have hab_inj : Function.Injective (FreeAbelianGroup.lift fun r : R' => (abY r.1).toAdd) := by
    let e : (PresentedGroup R × R) ≃ R' :=
      Equiv.ofBijective (fun p => ⟨φ (liftRel p), ⟨p, rfl⟩⟩)
        ⟨fun p₁ p₂ h => hliftRel_inj (φ.injective (congrArg Subtype.val h)),
         fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    let iso : FreeAbelianGroup Y ≃+ Additive (Abelianization ↥NR) :=
      { toFun := FreeAbelianGroup.lift (fun y => Additive.ofMul (Abelianization.of (φ.symm (FreeGroup.of y))))
        invFun := fun a => (Abelianization.lift (abY.comp φ.toMonoidHom) a.toMul).toAdd
        left_inv := by
          intro c
          induction c using FreeAbelianGroup.induction_on with
          | zero => simp
          | of y => simp [abY]
          | neg y _ => simp [abY]
          | add x y hx hy =>
            simp only [map_add, toMul_add, map_mul, toAdd_mul, hx, hy]
        right_inv := by
          intro a
          obtain ⟨m, rfl⟩ : ∃ m, Additive.ofMul m = a := ⟨a.toMul, rfl⟩
          refine QuotientGroup.induction_on m fun x => ?_
          change (FreeAbelianGroup.lift fun y => Additive.ofMul (Abelianization.of (φ.symm (FreeGroup.of y))))
              (abY (φ x)).toAdd = Additive.ofMul (Abelianization.of x)
          have hfg : ∀ w : FreeGroup Y,
              (FreeAbelianGroup.lift fun y => Additive.ofMul (Abelianization.of (φ.symm (FreeGroup.of y))))
                (abY w).toAdd = Additive.ofMul (Abelianization.of (φ.symm w)) := by
            intro w
            induction w using FreeGroup.induction_on with
            | C1 => simp [abY]
            | of y => simp [abY]
            | inv_of y => simp [abY]
            | mul w₁ w₂ h₁ h₂ => simp only [map_mul, toAdd_mul, map_add, h₁, h₂, ofMul_mul]
          simpa using hfg (φ x)
        map_add' := map_add _ }
    have hcomp : iso.toAddMonoidHom.comp
        ((FreeAbelianGroup.lift fun r : R' => (abY r.1).toAdd).comp (FreeAbelianGroup.map e)) =
        relationMap R := by
      refine fag_hom_ext fun p => ?_
      simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
      have h2 : iso (abY (φ (liftRel p))).toAdd = Additive.ofMul (Abelianization.of (liftRel p)) := by
        have hinv := iso.apply_symm_apply (Additive.ofMul (Abelianization.of (liftRel p)))
        have hsymm : iso.symm (Additive.ofMul (Abelianization.of (liftRel p))) =
            (abY (φ (liftRel p))).toAdd := by
          simp [iso]
        rw [← hsymm]
        exact hinv
      rw [show (e p).1 = φ (liftRel p) from rfl]
      change iso (abY (φ (liftRel p))).toAdd = relationMap R (FreeAbelianGroup.of p)
      rw [h2]
      simp [relationMap, liftRel, wR]
    intro c₁ c₂ hc
    apply (FreeAbelianGroup.equivOfEquiv e).symm.injective
    apply hR
    have h1 := DFunLike.congr_fun hcomp ((FreeAbelianGroup.equivOfEquiv e).symm c₁)
    have h2 := DFunLike.congr_fun hcomp ((FreeAbelianGroup.equivOfEquiv e).symm c₂)
    have he1 : FreeAbelianGroup.map e ((FreeAbelianGroup.equivOfEquiv e).symm c₁) = c₁ :=
      (FreeAbelianGroup.equivOfEquiv e).apply_symm_apply c₁
    have he2 : FreeAbelianGroup.map e ((FreeAbelianGroup.equivOfEquiv e).symm c₂) = c₂ :=
      (FreeAbelianGroup.equivOfEquiv e).apply_symm_apply c₂
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he1] at h1
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he2] at h2
    rw [← h1, ← h2, hc]
  have hNS'_eq : Subgroup.normalClosure S' = (NS.subgroupOf NR).map φ.toMonoidHom := by
    apply le_antisymm
    · haveI : ((NS.subgroupOf NR).map φ.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance φ.toMonoidHom φ.surjective
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨⟨g, s⟩, rfl⟩
      refine ⟨liftRel (g, ⟨s.1, hSR s.2⟩), ?_, rfl⟩
      change wR g * s.1 * (wR g)⁻¹ ∈ NS
      exact Subgroup.normalClosure_normal.conj_mem s.1 (Subgroup.subset_normalClosure s.2) (wR g)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hz, hmem⟩ := hconj_in S hSR (Subgroup.normalClosure S')
        (fun g s => Subgroup.subset_normalClosure ⟨(g, s), rfl⟩) x.1 hx
      exact hmem
  refine ⟨Y, R', S', hS'_sub, hNR'_top, hab_inj, ?_⟩
  intro hS'_inj
  let ψ : ↥NS ≃* ↥(Subgroup.normalClosure S') :=
    { toFun := fun x => ⟨φ ⟨x.1, hNS_le x.2⟩, by
        rw [hNS'_eq]
        exact ⟨⟨x.1, hNS_le x.2⟩, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨(φ.symm y.1).1, by
          have hy : y.1 ∈ (NS.subgroupOf NR).map φ.toMonoidHom := hNS'_eq ▸ y.2
          obtain ⟨z, hz, hzy⟩ := hy
          have hzx : φ.symm y.1 = z := by rw [← hzy]; exact φ.symm_apply_apply z
          change (φ.symm y.1).1 ∈ NS
          rw [hzx]
          exact hz⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x₁ x₂ => by
        ext
        exact map_mul φ ⟨x₁.1, hNS_le x₁.2⟩ ⟨x₂.1, hNS_le x₂.2⟩ }
  let Ψ : Additive (Abelianization ↥NS) ≃+ Additive (Abelianization ↥(Subgroup.normalClosure S')) :=
    MulEquiv.toAdditive ψ.abelianizationCongr
  let ι : PresentedGroup S × S → PresentedGroup S' × S' := fun p =>
    let u := Classical.choose (PresentedGroup.mk_surjective S p.1)
    let g := PresentedGroup.mk R u
    have hn : u * (wR g)⁻¹ ∈ NR := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hwR, mul_inv_cancel]
    (PresentedGroup.mk S' (φ ⟨u * (wR g)⁻¹, hn⟩), ⟨liftS (g, p.2), ⟨(g, p.2), rfl⟩⟩)
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg (fun q => q.2.1) h
    dsimp only [ι] at hfst hsnd
    set u₁ := Classical.choose (PresentedGroup.mk_surjective S p₁.1)
    set u₂ := Classical.choose (PresentedGroup.mk_surjective S p₂.1)
    have hu₁ : PresentedGroup.mk S u₁ = p₁.1 := Classical.choose_spec (PresentedGroup.mk_surjective S p₁.1)
    have hu₂ : PresentedGroup.mk S u₂ = p₂.1 := Classical.choose_spec (PresentedGroup.mk_surjective S p₂.1)
    have hgs : (PresentedGroup.mk R u₁, (⟨p₁.2.1, hSR p₁.2.2⟩ : R)) =
        (PresentedGroup.mk R u₂, (⟨p₂.2.1, hSR p₂.2.2⟩ : R)) :=
      hliftRel_inj (φ.injective hsnd)
    have hg : PresentedGroup.mk R u₁ = PresentedGroup.mk R u₂ := congrArg Prod.fst hgs
    have hs : p₁.2 = p₂.2 := Subtype.ext (congrArg (fun q => q.2.1) hgs)
    have hn₁ : u₁ * (wR (PresentedGroup.mk R u₁))⁻¹ ∈ NR := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hwR, mul_inv_cancel]
    have hn₂ : u₂ * (wR (PresentedGroup.mk R u₂))⁻¹ ∈ NR := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hwR, mul_inv_cancel]
    have hdiff : φ ⟨u₁ * (wR (PresentedGroup.mk R u₁))⁻¹, hn₁⟩ *
        (φ ⟨u₂ * (wR (PresentedGroup.mk R u₂))⁻¹, hn₂⟩)⁻¹ ∈ Subgroup.normalClosure S' := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hfst, mul_inv_cancel]
    rw [hNS'_eq] at hdiff
    obtain ⟨z, hz, hzeq⟩ := hdiff
    have hz_val : z.1 = u₁ * u₂⁻¹ := by
      have : z = ⟨u₁ * (wR (PresentedGroup.mk R u₁))⁻¹, hn₁⟩ *
          (⟨u₂ * (wR (PresentedGroup.mk R u₂))⁻¹, hn₂⟩)⁻¹ := by
        apply φ.injective
        change φ.toMonoidHom z = _
        rw [hzeq, map_mul, map_inv]
      rw [this]
      change (u₁ * (wR (PresentedGroup.mk R u₁))⁻¹) * (u₂ * (wR (PresentedGroup.mk R u₂))⁻¹)⁻¹ = u₁ * u₂⁻¹
      rw [hg]
      simp [mul_assoc]
    have hu_eq : PresentedGroup.mk S u₁ = PresentedGroup.mk S u₂ := by
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff, ← hz_val]
      exact hz
    exact Prod.ext (hu₁.symm.trans (hu_eq.trans hu₂)) hs
  have hcomm : (relationMap S').comp (FreeAbelianGroup.map ι) = Ψ.toAddMonoidHom.comp (relationMap S) := by
    refine fag_hom_ext fun p => ?_
    simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply]
    set u := Classical.choose (PresentedGroup.mk_surjective S p.1)
    have hu : PresentedGroup.mk S u = p.1 := Classical.choose_spec (PresentedGroup.mk_surjective S p.1)
    set g := PresentedGroup.mk R u
    have hn : u * (wR g)⁻¹ ∈ NR := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hwR, mul_inv_cancel]
    change relationMap S' (FreeAbelianGroup.of (PresentedGroup.mk S' (φ ⟨u * (wR g)⁻¹, hn⟩),
      ⟨liftS (g, p.2), ⟨(g, p.2), rfl⟩⟩)) = _
    rw [relationMap_of_eq_of_mk_eq S' _ _ (φ ⟨u * (wR g)⁻¹, hn⟩) rfl]
    rw [relationMap_of_eq_of_mk_eq S p.1 p.2 u hu]
    change Additive.ofMul (Abelianization.of _) = Additive.ofMul (Abelianization.map ψ.toMonoidHom (Abelianization.of _))
    rw [Abelianization.map_of]
    congr 2
    ext
    change φ ⟨u * (wR g)⁻¹, hn⟩ * φ (liftRel (g, ⟨p.2.1, hSR p.2.2⟩)) * (φ ⟨u * (wR g)⁻¹, hn⟩)⁻¹ =
      φ ⟨u * p.2.1 * u⁻¹, hNS_le (Subgroup.normalClosure_normal.conj_mem p.2.1 (Subgroup.subset_normalClosure p.2.2) u)⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    ext
    simp [liftRel, mul_assoc]
  intro c₁ c₂ hc
  apply fag_map_injective hι_inj
  apply hS'_inj
  have h1 := DFunLike.congr_fun hcomm c₁
  have h2 := DFunLike.congr_fun hcomm c₂
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h1 h2
  rw [h1, h2, hc]

private lemma mem_range_map_of_support_subset {Y : Type u} [DecidableEq Y]
    {P : Y → Prop} {w : FreeGroup Y} (hw : ∀ y ∈ (w.toWord.map Prod.fst).toFinset, P y) :
    ∃ v : FreeGroup (Subtype P), FreeGroup.map Subtype.val v = w := by
  have hlist : ∀ l : List (Y × Bool), (∀ p ∈ l, P p.1) →
      ∃ v : FreeGroup (Subtype P), FreeGroup.map Subtype.val v = FreeGroup.mk l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨1, rfl⟩
    | cons hd tl ih =>
      intro h
      obtain ⟨v, hv⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      rcases hd with ⟨a, b⟩
      have hhd : P a := h (a, b) (List.mem_cons_self ..)
      refine ⟨(if b then FreeGroup.of ⟨a, hhd⟩ else (FreeGroup.of ⟨a, hhd⟩)⁻¹) * v, ?_⟩
      rw [map_mul, hv]
      have hcons : FreeGroup.mk ((a, b) :: tl) = FreeGroup.mk [(a, b)] * FreeGroup.mk tl := rfl
      rw [hcons]
      congr 1
      cases b
      · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      · simp [FreeGroup.of]
  obtain ⟨v, hv⟩ := hlist w.toWord (fun p hp => hw p.1 (by
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩))
  exact ⟨v, by simpa [FreeGroup.mk_toWord] using hv⟩

private lemma normalClosure_finite_witness {Y : Type u} [DecidableEq Y]
    (T : Set (FreeGroup Y)) {z : FreeGroup Y} (hz : z ∈ Subgroup.normalClosure T) :
    ∃ (T₀ : Finset (FreeGroup Y)) (Y₀ : Finset Y),
      (T₀ : Set (FreeGroup Y)) ⊆ T ∧
      (∀ t ∈ T₀, ∀ y ∈ (t.toWord.map Prod.fst).toFinset, y ∈ Y₀) ∧
      (∀ y ∈ (z.toWord.map Prod.fst).toFinset, y ∈ Y₀) ∧
      ∃ z' : FreeGroup Y₀, FreeGroup.map Subtype.val z' = z ∧
        z' ∈ Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))} := by
  rw [Subgroup.normalClosure] at hz
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, ht, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    let T₀ : Finset (FreeGroup Y) := {t}
    let Y₀ : Finset Y :=
      (t.toWord.map Prod.fst).toFinset ∪ (u.toWord.map Prod.fst).toFinset ∪
        ((u * t * u⁻¹).toWord.map Prod.fst).toFinset
    have ht_sub : ∀ y ∈ (t.toWord.map Prod.fst).toFinset, y ∈ Y₀ := fun y hy =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have hu_sub : ∀ y ∈ (u.toWord.map Prod.fst).toFinset, y ∈ Y₀ := fun y hy =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    obtain ⟨t', ht'⟩ := mem_range_map_of_support_subset (P := (· ∈ Y₀)) ht_sub
    obtain ⟨u', hu'⟩ := mem_range_map_of_support_subset (P := (· ∈ Y₀)) hu_sub
    refine ⟨T₀, Y₀, by simp [T₀, ht], ?_, ?_, u' * t' * u'⁻¹, ?_, ?_⟩
    · intro r hr y hy
      rw [Finset.mem_singleton.mp hr] at hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    · intro y hy
      exact Finset.mem_union_right _ hy
    · simp only [map_mul, map_inv, ht', hu']
    · exact Subgroup.normalClosure_normal.conj_mem t'
        (Subgroup.subset_normalClosure (by simp [T₀, ht'])) u'
  | one =>
    refine ⟨∅, ∅, by simp, by simp, ?_, 1, map_one _, Subgroup.one_mem _⟩
    intro y hy
    simp at hy
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨T₁, Y₁, hT₁, hs₁, hz₁, z₁', hz₁_eq, hz₁_mem⟩ := ih₁
    obtain ⟨T₂, Y₂, hT₂, hs₂, hz₂, z₂', hz₂_eq, hz₂_mem⟩ := ih₂
    let T₀ := T₁ ∪ T₂
    let Y₀ := Y₁ ∪ Y₂ ∪ ((x₁ * x₂).toWord.map Prod.fst).toFinset
    let i₁ : Y₁ → Y₀ := fun y => ⟨y.1, Finset.mem_union_left _ (Finset.mem_union_left _ y.2)⟩
    let i₂ : Y₂ → Y₀ := fun y => ⟨y.1, Finset.mem_union_left _ (Finset.mem_union_right _ y.2)⟩
    have hmap₁ : Subgroup.normalClosure {v : FreeGroup Y₁ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))} ≤
        (Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}).comap
          (FreeGroup.map i₁) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map Subtype.val (FreeGroup.map i₁ v) ∈ (T₀ : Set (FreeGroup Y))
      rw [← fg_map_comp]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hv))
    have hmap₂ : Subgroup.normalClosure {v : FreeGroup Y₂ | FreeGroup.map Subtype.val v ∈ (T₂ : Set (FreeGroup Y))} ≤
        (Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}).comap
          (FreeGroup.map i₂) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map Subtype.val (FreeGroup.map i₂ v) ∈ (T₀ : Set (FreeGroup Y))
      rw [← fg_map_comp]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hv))
    refine ⟨T₀, Y₀, by rw [Finset.coe_union]; exact Set.union_subset hT₁ hT₂, ?_, fun y hy => Finset.mem_union_right _ hy,
      FreeGroup.map i₁ z₁' * FreeGroup.map i₂ z₂', ?_, Subgroup.mul_mem _ (hmap₁ hz₁_mem) (hmap₂ hz₂_mem)⟩
    · intro r hr y hy
      rcases Finset.mem_union.mp hr with hr | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hs₁ r hr y hy))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hs₂ r hr y hy))
    · rw [map_mul, ← fg_map_comp, ← fg_map_comp]
      change FreeGroup.map Subtype.val z₁' * FreeGroup.map Subtype.val z₂' = x₁ * x₂
      rw [hz₁_eq, hz₂_eq]
  | inv x _ ih =>
    obtain ⟨T₁, Y₁, hT₁, hs₁, hz₁, z₁', hz₁_eq, hz₁_mem⟩ := ih
    let Y₀ := Y₁ ∪ ((x⁻¹).toWord.map Prod.fst).toFinset
    let i₁ : Y₁ → Y₀ := fun y => ⟨y.1, Finset.mem_union_left _ y.2⟩
    have hmap₁ : Subgroup.normalClosure {v : FreeGroup Y₁ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))} ≤
        (Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))}).comap
          (FreeGroup.map i₁) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map Subtype.val (FreeGroup.map i₁ v) ∈ (T₁ : Set (FreeGroup Y))
      rw [← fg_map_comp]
      exact hv
    refine ⟨T₁, Y₀, hT₁, fun r hr y hy => Finset.mem_union_left _ (hs₁ r hr y hy),
      fun y hy => Finset.mem_union_right _ hy, (FreeGroup.map i₁ z₁')⁻¹, ?_,
      Subgroup.inv_mem _ (hmap₁ hz₁_mem)⟩
    rw [map_inv, ← fg_map_comp]
    change (FreeGroup.map Subtype.val z₁')⁻¹ = x⁻¹
    rw [hz₁_eq]

private lemma commutator_normalClosure_finite_witness {Y : Type u} [DecidableEq Y]
    (T : Set (FreeGroup Y)) {z : ↥(Subgroup.normalClosure T)}
    (hz : z ∈ commutator ↥(Subgroup.normalClosure T)) :
    ∃ (T₀ : Finset (FreeGroup Y)) (Y₀ : Finset Y),
      (T₀ : Set (FreeGroup Y)) ⊆ T ∧
      (∀ t ∈ T₀, ∀ y ∈ (t.toWord.map Prod.fst).toFinset, y ∈ Y₀) ∧
      ∃ z' : ↥(Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}),
        FreeGroup.map Subtype.val z'.1 = z.1 ∧
        z' ∈ commutator ↥(Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}) := by
  rw [commutator_eq_closure] at hz
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨T₁, Y₁, hT₁, hs₁, _, a', ha'_eq, ha'_mem⟩ := normalClosure_finite_witness T a.2
    obtain ⟨T₂, Y₂, hT₂, hs₂, _, b', hb'_eq, hb'_mem⟩ := normalClosure_finite_witness T b.2
    let T₀ := T₁ ∪ T₂
    let Y₀ := Y₁ ∪ Y₂
    let i₁ : Y₁ → Y₀ := fun y => ⟨y.1, Finset.mem_union_left _ y.2⟩
    let i₂ : Y₂ → Y₀ := fun y => ⟨y.1, Finset.mem_union_right _ y.2⟩
    let N₀ := Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}
    have ha₀ : FreeGroup.map i₁ a' ∈ N₀ := by
      have hle : Subgroup.normalClosure {v : FreeGroup Y₁ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))} ≤
          N₀.comap (FreeGroup.map i₁) := by
        apply Subgroup.normalClosure_le_normal
        intro v hv
        apply Subgroup.subset_normalClosure
        change FreeGroup.map Subtype.val (FreeGroup.map i₁ v) ∈ (T₀ : Set (FreeGroup Y))
        rw [← fg_map_comp]
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hv))
      exact hle ha'_mem
    have hb₀ : FreeGroup.map i₂ b' ∈ N₀ := by
      have hle : Subgroup.normalClosure {v : FreeGroup Y₂ | FreeGroup.map Subtype.val v ∈ (T₂ : Set (FreeGroup Y))} ≤
          N₀.comap (FreeGroup.map i₂) := by
        apply Subgroup.normalClosure_le_normal
        intro v hv
        apply Subgroup.subset_normalClosure
        change FreeGroup.map Subtype.val (FreeGroup.map i₂ v) ∈ (T₀ : Set (FreeGroup Y))
        rw [← fg_map_comp]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hv))
      exact hle hb'_mem
    let a₀ : ↥N₀ := ⟨FreeGroup.map i₁ a', ha₀⟩
    let b₀ : ↥N₀ := ⟨FreeGroup.map i₂ b', hb₀⟩
    refine ⟨T₀, Y₀, by rw [Finset.coe_union]; exact Set.union_subset hT₁ hT₂, ?_,
      a₀ * b₀ * a₀⁻¹ * b₀⁻¹, ?_, ?_⟩
    · intro r hr y hy
      rcases Finset.mem_union.mp hr with hr | hr
      · exact Finset.mem_union_left _ (hs₁ r hr y hy)
      · exact Finset.mem_union_right _ (hs₂ r hr y hy)
    · change FreeGroup.map Subtype.val (FreeGroup.map i₁ a' * FreeGroup.map i₂ b' * (FreeGroup.map i₁ a')⁻¹ * (FreeGroup.map i₂ b')⁻¹) =
        a.1 * b.1 * a.1⁻¹ * b.1⁻¹
      simp only [map_mul, map_inv, ← fg_map_comp]
      change FreeGroup.map Subtype.val a' * FreeGroup.map Subtype.val b' *
          (FreeGroup.map Subtype.val a')⁻¹ * (FreeGroup.map Subtype.val b')⁻¹ = _
      rw [ha'_eq, hb'_eq]
    · rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨a₀, b₀, rfl⟩
  | one =>
    refine ⟨∅, ∅, by simp, by simp, 1, map_one _, Subgroup.one_mem _⟩
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨T₁, Y₁, hT₁, hs₁, z₁', hz₁_eq, hz₁_mem⟩ := ih₁
    obtain ⟨T₂, Y₂, hT₂, hs₂, z₂', hz₂_eq, hz₂_mem⟩ := ih₂
    let T₀ := T₁ ∪ T₂
    let Y₀ := Y₁ ∪ Y₂
    let i₁ : Y₁ → Y₀ := fun y => ⟨y.1, Finset.mem_union_left _ y.2⟩
    let i₂ : Y₂ → Y₀ := fun y => ⟨y.1, Finset.mem_union_right _ y.2⟩
    let N₁ := Subgroup.normalClosure {v : FreeGroup Y₁ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))}
    let N₂ := Subgroup.normalClosure {v : FreeGroup Y₂ | FreeGroup.map Subtype.val v ∈ (T₂ : Set (FreeGroup Y))}
    let N₀ := Subgroup.normalClosure {v : FreeGroup Y₀ | FreeGroup.map Subtype.val v ∈ (T₀ : Set (FreeGroup Y))}
    have hle₁ : N₁ ≤ N₀.comap (FreeGroup.map i₁) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map Subtype.val (FreeGroup.map i₁ v) ∈ (T₀ : Set (FreeGroup Y))
      rw [← fg_map_comp]
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hv))
    have hle₂ : N₂ ≤ N₀.comap (FreeGroup.map i₂) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map Subtype.val (FreeGroup.map i₂ v) ∈ (T₀ : Set (FreeGroup Y))
      rw [← fg_map_comp]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hv))
    let f₁ : ↥N₁ →* ↥N₀ := ((FreeGroup.map i₁).comp N₁.subtype).codRestrict N₀ (fun x => hle₁ x.2)
    let f₂ : ↥N₂ →* ↥N₀ := ((FreeGroup.map i₂).comp N₂.subtype).codRestrict N₀ (fun x => hle₂ x.2)
    have hcomm₁ : f₁ z₁' ∈ commutator ↥N₀ := map_mem_commutator f₁ hz₁_mem
    have hcomm₂ : f₂ z₂' ∈ commutator ↥N₀ := map_mem_commutator f₂ hz₂_mem
    refine ⟨T₀, Y₀, by rw [Finset.coe_union]; exact Set.union_subset hT₁ hT₂, ?_, f₁ z₁' * f₂ z₂', ?_, Subgroup.mul_mem _ hcomm₁ hcomm₂⟩
    · intro r hr y hy
      rcases Finset.mem_union.mp hr with hr | hr
      · exact Finset.mem_union_left _ (hs₁ r hr y hy)
      · exact Finset.mem_union_right _ (hs₂ r hr y hy)
    · change FreeGroup.map Subtype.val (FreeGroup.map i₁ z₁'.1 * FreeGroup.map i₂ z₂'.1) = x₁.1 * x₂.1
      rw [map_mul, ← fg_map_comp, ← fg_map_comp]
      change FreeGroup.map Subtype.val z₁'.1 * FreeGroup.map Subtype.val z₂'.1 = _
      rw [hz₁_eq, hz₂_eq]
  | inv x _ ih =>
    obtain ⟨T₁, Y₁, hT₁, hs₁, z₁', hz₁_eq, hz₁_mem⟩ := ih
    refine ⟨T₁, Y₁, hT₁, hs₁, z₁'⁻¹, ?_, Subgroup.inv_mem _ hz₁_mem⟩
    change FreeGroup.map Subtype.val z₁'.1⁻¹ = x.1⁻¹
    rw [map_inv, hz₁_eq]

set_option maxHeartbeats 800000 in
/-- Part 1B: Countable Löwenheim-Skolem + Finite-Subpresentation Descent from arbitrary
`Y : Type u` with trivial ambient group to `ℕ : Type 0` and finite `S₀ : Finset (FreeGroup ℕ)`. -/
private theorem countable_finite_descent {Y : Type u} (R S : Set (FreeGroup Y))
    (hSR : S ⊆ R)
    (hR_top : Subgroup.normalClosure R = ⊤)
    (hR_ab : Function.Injective
      (FreeAbelianGroup.lift fun r : R =>
        (FreeGroup.lift (fun y : Y => Multiplicative.ofAdd (FreeAbelianGroup.of y)) r.1).toAdd))
    (h_nat : ∀ (Rℕ : Set (FreeGroup ℕ)),
      Subgroup.normalClosure Rℕ = ⊤ →
      Function.Injective
        (FreeAbelianGroup.lift fun r : Rℕ =>
          (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
      ∀ (Sℕ : Finset (FreeGroup ℕ)),
        (Sℕ : Set (FreeGroup ℕ)) ⊆ Rℕ →
        Function.Injective (relationMap (Sℕ : Set (FreeGroup ℕ)))) :
    Function.Injective (relationMap S) := by
  classical
  by_contra hnot
  have hker : ∃ c : FreeAbelianGroup (PresentedGroup S × S), c ≠ 0 ∧ relationMap S c = 0 := by
    rw [Function.Injective] at hnot
    push_neg at hnot
    obtain ⟨c₁, c₂, heq, hne⟩ := hnot
    refine ⟨c₁ - c₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨c, hc_ne, hc_zero⟩ := hker
  let fsupp := FreeAbelianGroup.equivFinsupp (PresentedGroup S × S) c
  let supp : Finset (PresentedGroup S × S) := fsupp.support
  have hsupp_ne : supp.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hc_ne ((FreeAbelianGroup.equivFinsupp _).injective (by simpa [fsupp] using h0))
  let uRep : PresentedGroup S → FreeGroup Y := fun g =>
    Classical.choose (PresentedGroup.mk_surjective S g)
  have huRep : ∀ g, PresentedGroup.mk S (uRep g) = g := fun g =>
    Classical.choose_spec (PresentedGroup.mk_surjective S g)
  let elemOf : PresentedGroup S × S → ↥(Subgroup.normalClosure S) := fun p =>
    ⟨uRep p.1 * p.2.1 * (uRep p.1)⁻¹,
      Subgroup.normalClosure_normal.conj_mem p.2.1 (Subgroup.subset_normalClosure p.2.2) (uRep p.1)⟩
  let L : List (PresentedGroup S × S) := supp.toList
  let prodElem : ↥(Subgroup.normalClosure S) := (L.map (fun p => elemOf p ^ fsupp p)).prod
  have hprod_comm : prodElem ∈ commutator ↥(Subgroup.normalClosure S) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    have h1 : Abelianization.of prodElem =
        ∏ p ∈ supp, Abelianization.of (elemOf p) ^ fsupp p := by
      have hlist : Abelianization.of prodElem = (L.map (fun p => Abelianization.of (elemOf p) ^ fsupp p)).prod := by
        simp [prodElem, map_list_prod, List.map_map, Function.comp_def, map_zpow]
      rw [hlist]
      exact list_map_toList_prod supp (fun p => Abelianization.of (elemOf p) ^ fsupp p)
    have h2 : Additive.ofMul (Abelianization.of prodElem) = relationMap S c := by
      rw [h1]
      have hc_eq : c = ∑ p ∈ supp, fsupp p • FreeAbelianGroup.of p := by
        apply (FreeAbelianGroup.equivFinsupp _).injective
        change fsupp = (FreeAbelianGroup.equivFinsupp _) (∑ p ∈ supp, fsupp p • FreeAbelianGroup.of p)
        rw [map_sum]
        conv_lhs => rw [← Finsupp.sum_single fsupp]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
        simp [Finsupp.smul_single]
      conv_rhs => rw [hc_eq]
      rw [map_sum]
      change Additive.ofMul (∏ p ∈ supp, Abelianization.of (elemOf p) ^ fsupp p) = _
      rw [ofMul_prod]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_zsmul]
      change fsupp p • Additive.ofMul (Abelianization.of (elemOf p)) = _
      congr 1
      simp [relationMap, elemOf, uRep]
    apply Additive.ofMul.injective
    rw [h2, hc_zero]
    rfl
  obtain ⟨T₁, Y₁, hT₁, hs₁, z₁', hz₁_eq, hz₁_comm⟩ :=
    commutator_normalClosure_finite_witness S hprod_comm
  let S₀ : Finset (FreeGroup Y) := T₁ ∪ supp.image (fun p => p.2.1)
  have hS₀_sub : (S₀ : Set (FreeGroup Y)) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact hT₁ hx
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact p.2.2
  let Y₀ : Finset Y :=
    Y₁ ∪ (S₀.biUnion fun w => (w.toWord.map Prod.fst).toFinset) ∪
      (supp.biUnion fun p => ((uRep p.1).toWord.map Prod.fst).toFinset)
  have hwit : ∀ y : Y, ∃ (Ry : Finset (FreeGroup Y)) (Yy : Finset Y),
      (Ry : Set (FreeGroup Y)) ⊆ R ∧
      (∀ r ∈ Ry, ∀ a ∈ (r.toWord.map Prod.fst).toFinset, a ∈ Yy) ∧
      y ∈ Yy ∧
      ∃ v : FreeGroup Yy, FreeGroup.map Subtype.val v = FreeGroup.of y ∧
        v ∈ Subgroup.normalClosure {u : FreeGroup Yy | FreeGroup.map Subtype.val u ∈ (Ry : Set (FreeGroup Y))} := by
    intro y
    have hy : FreeGroup.of y ∈ Subgroup.normalClosure R := by rw [hR_top]; trivial
    obtain ⟨Ry, Yy, hRy, hsy, hwy, v, hv_eq, hv_mem⟩ := normalClosure_finite_witness R hy
    refine ⟨Ry, Yy, hRy, hsy, hwy y (by simp [FreeGroup.toWord_of]), v, hv_eq, hv_mem⟩
  choose finR finY hfinR_sub hfinY_supp hfinY_self finV hfinV_eq hfinV_mem using hwit
  let step : Set Y × Set (FreeGroup Y) → Set Y × Set (FreeGroup Y) := fun p =>
    let Rnext := p.2 ∪ ⋃ y ∈ p.1, (finR y : Set (FreeGroup Y))
    let Ynext := p.1 ∪ (⋃ y ∈ p.1, (finY y : Set Y)) ∪
      (⋃ r ∈ Rnext, ((r.toWord.map Prod.fst).toFinset : Set Y))
    (Ynext, Rnext)
  let chain : ℕ → Set Y × Set (FreeGroup Y) := fun n => step^[n] ((Y₀ : Set Y), (S₀ : Set (FreeGroup Y)))
  have hchain_sub : ∀ n, (chain n).2 ⊆ R := by
    intro n
    induction n with
    | zero => exact hS₀_sub.trans hSR
    | succ n ih =>
      simp only [chain, Function.iterate_succ_apply', step]
      refine Set.union_subset ih (Set.iUnion₂_subset fun y _ => hfinR_sub y)
  have hchain_cnt : ∀ n, (chain n).1.Countable ∧ (chain n).2.Countable := by
    intro n
    induction n with
    | zero => exact ⟨Y₀.countable_toSet, S₀.countable_toSet⟩
    | succ n ih =>
      simp only [chain, Function.iterate_succ_apply', step]
      have hRcnt : ((chain n).2 ∪ ⋃ y ∈ (chain n).1, (finR y : Set (FreeGroup Y))).Countable :=
        ih.2.union (ih.1.biUnion fun y _ => (finR y).countable_toSet)
      refine ⟨(ih.1.union (ih.1.biUnion fun y _ => (finY y).countable_toSet)).union
        (hRcnt.biUnion fun r _ => ((r.toWord.map Prod.fst).toFinset).countable_toSet), hRcnt⟩
  let Yω : Set Y := ⋃ n, (chain n).1
  let Rω : Set (FreeGroup Y) := ⋃ n, (chain n).2
  have hYω_cnt : Yω.Countable := Set.countable_iUnion fun n => (hchain_cnt n).1
  have hRω_sub : Rω ⊆ R := Set.iUnion_subset hchain_sub
  have hY₀_sub_Yω : (Y₀ : Set Y) ⊆ Yω := Set.subset_iUnion (fun n => (chain n).1) 0
  have hS₀_sub_Rω : (S₀ : Set (FreeGroup Y)) ⊆ Rω := Set.subset_iUnion (fun n => (chain n).2) 0
  haveI : Countable ↥Yω := hYω_cnt.to_subtype
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat ↥Yω
  let liftToω : ∀ w : FreeGroup Y, (∀ y ∈ (w.toWord.map Prod.fst).toFinset, y ∈ Yω) → FreeGroup Yω := fun w hw =>
    Classical.choose (mem_range_map_of_support_subset hw)
  have hliftToω : ∀ {w} {hw : ∀ y ∈ (w.toWord.map Prod.fst).toFinset, y ∈ Yω},
      FreeGroup.map Subtype.val (liftToω w hw) = w := fun {w} {hw} =>
    Classical.choose_spec (mem_range_map_of_support_subset hw)
  let Rω' : Set (FreeGroup Yω) := {v | FreeGroup.map Subtype.val v ∈ Rω}
  let Rℕ : Set (FreeGroup ℕ) :=
    (FreeGroup.map enc '' Rω') ∪ {w | ∃ k : ℕ, k ∉ Set.range enc ∧ w = FreeGroup.of k}
  have hgen_in_Rℕ : ∀ k : ℕ, FreeGroup.of k ∈ Subgroup.normalClosure Rℕ := by
    intro k
    by_cases hk : k ∈ Set.range enc
    · obtain ⟨y, rfl⟩ := hk
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.2
      have hfinY_sub : ∀ a ∈ finY y.1, a ∈ Yω := by
        intro a ha
        refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
        simp only [chain, Function.iterate_succ_apply', step]
        exact Or.inl (Or.inr (Set.mem_biUnion hn (Finset.mem_coe.mpr ha)))
      have hfinR_sub_ω : ∀ r ∈ finR y.1, r ∈ Rω := by
        intro r hr
        refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
        simp only [chain, Function.iterate_succ_apply', step]
        exact Or.inr (Set.mem_biUnion hn (Finset.mem_coe.mpr hr))
      let inc : finY y.1 → Yω := fun a => ⟨a.1, hfinY_sub a.1 a.2⟩
      have hle : Subgroup.normalClosure {u : FreeGroup (finY y.1) | FreeGroup.map Subtype.val u ∈ (finR y.1 : Set (FreeGroup Y))} ≤
          (Subgroup.normalClosure Rℕ).comap (FreeGroup.map (enc ∘ inc)) := by
        apply Subgroup.normalClosure_le_normal
        intro u hu
        apply Subgroup.subset_normalClosure
        left
        refine ⟨FreeGroup.map inc u, ?_, by rw [fg_map_comp]⟩
        change FreeGroup.map Subtype.val (FreeGroup.map inc u) ∈ Rω
        rw [← fg_map_comp]
        exact hfinR_sub_ω _ (Finset.mem_coe.mp hu)
      have hv_in : FreeGroup.map (enc ∘ inc) (finV y.1) ∈ Subgroup.normalClosure Rℕ :=
        hle (hfinV_mem y.1)
      have hveq : FreeGroup.map (enc ∘ inc) (finV y.1) = FreeGroup.of (enc y) := by
        rw [fg_map_comp]
        have h1 : FreeGroup.map Subtype.val (FreeGroup.map inc (finV y.1)) =
            FreeGroup.map Subtype.val (FreeGroup.of y) := by
          rw [← fg_map_comp]
          change FreeGroup.map Subtype.val (finV y.1) = FreeGroup.of y.1
          exact hfinV_eq y.1
        rw [FreeGroup.map_injective Subtype.val_injective h1, FreeGroup.map.of]
      rwa [hveq] at hv_in
    · exact Subgroup.subset_normalClosure (Or.inr ⟨k, hk, rfl⟩)
  have hRℕ_top : Subgroup.normalClosure Rℕ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    clear ‹w ∈ ⊤›
    induction w using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of k => exact hgen_in_Rℕ k
    | inv_of k => exact Subgroup.inv_mem _ (hgen_in_Rℕ k)
    | mul w₁ w₂ hw₁ hw₂ => exact Subgroup.mul_mem _ hw₁ hw₂
  let abℕ : FreeGroup ℕ →* Multiplicative (FreeAbelianGroup ℕ) :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (FreeAbelianGroup.of x)
  let abY : FreeGroup Y →* Multiplicative (FreeAbelianGroup Y) :=
    FreeGroup.lift fun y => Multiplicative.ofAdd (FreeAbelianGroup.of y)
  have hRℕ_ab : Function.Injective (FreeAbelianGroup.lift fun r : Rℕ => (abℕ r.1).toAdd) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    let df := FreeAbelianGroup.equivFinsupp Rℕ d
    have hd_eq : d = ∑ x ∈ df.support, df x • FreeAbelianGroup.of x := by
      apply (FreeAbelianGroup.equivFinsupp Rℕ).injective
      change df = (FreeAbelianGroup.equivFinsupp Rℕ) (∑ x ∈ df.support, df x • FreeAbelianGroup.of x)
      rw [map_sum]
      conv_lhs => rw [← Finsupp.sum_single df]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
      simp [Finsupp.smul_single]
    have hcoeff_out : ∀ (r : Rℕ) (k : ℕ), k ∉ Set.range enc → r.1 = FreeGroup.of k → df r = 0 := by
      intro r k hk hrk
      have hproj : (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.lift (fun r : Rℕ => (abℕ r.1).toAdd) d)) k = 0 := by
        rw [hd]; simp
      have hsum : (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.lift (fun r : Rℕ => (abℕ r.1).toAdd) d)) k =
          ∑ x ∈ df.support, df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k := by
        conv_lhs => rw [hd_eq]
        simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of, Finsupp.coe_finsetSum,
          Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum] at hproj
      have hterm : ∀ x ∈ df.support,
          df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k =
          if x = r then df r else 0 := by
        intro x _
        by_cases hxr : x = r
        · subst hxr
          simp [hrk, abℕ]
        · rw [if_neg hxr]
          have hzero : (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k = 0 := by
            rcases x.2 with ⟨v, _, hv⟩ | ⟨k', hk', hk'eq⟩
            · rw [← hv]
              change (FreeAbelianGroup.equivFinsupp ℕ
                (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) (FreeGroup.map enc v)).toAdd) k = 0
              rw [abWord_comp_map]
              have : ∀ a : FreeAbelianGroup Yω, (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.map enc a)) k = 0 := by
                intro a
                induction a using FreeAbelianGroup.induction_on with
                | zero => simp
                | of y =>
                  simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
                    Finsupp.single_apply]
                  rw [if_neg]
                  rintro rfl
                  exact hk ⟨y, rfl⟩
                | neg y hy => simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, hy, neg_zero]
                | add a b ha hb => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
              exact this _
            · rw [hk'eq]
              simp only [abℕ, FreeGroup.lift_apply_of, toAdd_ofAdd, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
                Finsupp.single_apply]
              rw [if_neg]
              rintro rfl
              exact hxr (Subtype.ext (hk'eq.trans hrk.symm))
          rw [hzero, mul_zero]
      rw [Finset.sum_congr rfl hterm] at hproj
      by_cases hr_supp : r ∈ df.support
      · simpa [hr_supp] using hproj
      · exact Finsupp.notMem_support_iff.mp hr_supp
    have hsupp_in : ∀ x ∈ df.support, ∃ v : FreeGroup Yω, v ∈ Rω' ∧ FreeGroup.map enc v = x.1 := by
      intro x hx
      rcases x.2 with h1 | ⟨k, hk, hk_eq⟩
      · exact h1
      · exfalso
        exact Finsupp.mem_support_iff.mp hx (hcoeff_out x k hk hk_eq)
    let toR : Rℕ → FreeAbelianGroup R := fun x =>
      if h : ∃ v : FreeGroup Yω, v ∈ Rω' ∧ FreeGroup.map enc v = x.1 then
        let v := Classical.choose h
        have hv : v ∈ Rω' := (Classical.choose_spec h).1
        FreeAbelianGroup.of ⟨FreeGroup.map Subtype.val v, hRω_sub hv⟩
      else 0
    let dec : ℕ → FreeAbelianGroup Y := fun k =>
      if h : ∃ y : Yω, enc y = k then FreeAbelianGroup.of (Classical.choose h).1 else 0
    have hdec_enc : ∀ y : Yω, dec (enc y) = FreeAbelianGroup.of y.1 := by
      intro y
      have h : ∃ y' : Yω, enc y' = enc y := ⟨y, rfl⟩
      simp only [dec, dif_pos h]
      congr 1
      exact congrArg Subtype.val (henc_inj (Classical.choose_spec h))
    have hdec_ab : ∀ v : FreeGroup Yω,
        FreeAbelianGroup.lift dec (abℕ (FreeGroup.map enc v)).toAdd =
        (abY (FreeGroup.map Subtype.val v)).toAdd := by
      intro v
      change FreeAbelianGroup.lift dec
        (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) (FreeGroup.map enc v)).toAdd =
        (FreeGroup.lift (fun y : Y => Multiplicative.ofAdd (FreeAbelianGroup.of y)) (FreeGroup.map Subtype.val v)).toAdd
      rw [abWord_comp_map, abWord_comp_map]
      induction (FreeGroup.lift (fun y : Yω => Multiplicative.ofAdd (FreeAbelianGroup.of y)) v).toAdd
        using FreeAbelianGroup.induction_on with
      | zero => simp
      | of y => simp [FreeAbelianGroup.map_of_apply, hdec_enc]
      | neg y _ => simp [hdec_enc]
      | add a b ha hb => simp [ha, hb]
    have hab_eq : (FreeAbelianGroup.lift fun r : R => (abY r.1).toAdd) (FreeAbelianGroup.lift toR d) =
        FreeAbelianGroup.lift dec ((FreeAbelianGroup.lift fun r : Rℕ => (abℕ r.1).toAdd) d) := by
      conv_lhs => rw [hd_eq]
      conv_rhs => rw [hd_eq]
      simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of]
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      have hmem := hsupp_in x hx
      simp only [toR, dif_pos hmem, FreeAbelianGroup.lift_apply_of]
      set v := Classical.choose hmem
      have hv_eq : FreeGroup.map enc v = x.1 := (Classical.choose_spec hmem).2
      rw [← hv_eq, hdec_ab]
    have htoR_zero : FreeAbelianGroup.lift toR d = 0 := by
      apply hR_ab
      rw [hab_eq, hd, map_zero, map_zero]
    apply (FreeAbelianGroup.equivFinsupp Rℕ).injective
    rw [map_zero]
    ext x
    by_cases hx : x ∈ df.support
    · have hmem := hsupp_in x hx
      set v := Classical.choose hmem
      have hv_mem : v ∈ Rω' := (Classical.choose_spec hmem).1
      set rx : R := ⟨FreeGroup.map Subtype.val v, hRω_sub hv_mem⟩
      have h0 : (FreeAbelianGroup.equivFinsupp R (FreeAbelianGroup.lift toR d)) rx = 0 := by
        rw [htoR_zero]; simp
      rw [hd_eq] at h0
      simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      have hterm : ∀ z ∈ df.support,
          df z * (FreeAbelianGroup.equivFinsupp R (toR z)) rx = if z = x then df x else 0 := by
        intro z hz
        have hzm := hsupp_in z hz
        simp only [toR, dif_pos hzm, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]
        by_cases hzx : z = x
        · subst hzx
          have hch : Classical.choose hzm = v := rfl
          simp [rx, hch]
        · rw [if_neg hzx, if_neg]
          · simp
          · intro hrz
            have hveq : Classical.choose hzm = v :=
              FreeGroup.map_injective Subtype.val_injective (congrArg (fun a : R => a.1) hrz)
            have hzeq : z.1 = x.1 := by
              rw [← (Classical.choose_spec hzm).2, hveq, (Classical.choose_spec hmem).2]
            exact hzx (Subtype.ext hzeq)
      rw [Finset.sum_congr rfl hterm] at h0
      change df x = 0
      simpa [hx] using h0
    · exact Finsupp.notMem_support_iff.mp hx
  have hS₀_supp_ω : ∀ s ∈ S₀, ∀ y ∈ (s.toWord.map Prod.fst).toFinset, y ∈ Yω := fun s hs y hy =>
    hY₀_sub_Yω (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, hs, hy⟩)))
  let liftS₀ : ∀ s ∈ S₀, FreeGroup ℕ := fun s hs =>
    FreeGroup.map enc (liftToω s (hS₀_supp_ω s hs))
  let Sℕ : Finset (FreeGroup ℕ) := S₀.attach.image (fun s => liftS₀ s.1 s.2)
  have hSℕ_sub : (Sℕ : Set (FreeGroup ℕ)) ⊆ Rℕ := by
    intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    left
    refine ⟨liftToω s.1 (hS₀_supp_ω s.1 s.2), ?_, rfl⟩
    change FreeGroup.map Subtype.val (liftToω s.1 (hS₀_supp_ω s.1 s.2)) ∈ Rω
    rw [hliftToω (hw := hS₀_supp_ω s.1 s.2)]
    exact hS₀_sub_Rω s.2
  have hSℕ_inj := h_nat Rℕ hRℕ_top hRℕ_ab Sℕ hSℕ_sub
  have hu_supp_ω : ∀ p ∈ supp, ∀ y ∈ ((uRep p.1).toWord.map Prod.fst).toFinset, y ∈ Yω := fun p hp y hy =>
    hY₀_sub_Yω (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hy⟩))
  let liftU : ∀ p ∈ supp, FreeGroup ℕ := fun p hp =>
    FreeGroup.map enc (liftToω (uRep p.1) (hu_supp_ω p hp))
  let liftRelS : ∀ p ∈ supp, (Sℕ : Set (FreeGroup ℕ)) := fun p hp =>
    ⟨liftS₀ p.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨p.2.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩,
        Finset.mem_attach _ _, rfl⟩)⟩
  let mapPair : ∀ p ∈ supp, PresentedGroup (Sℕ : Set (FreeGroup ℕ)) × (Sℕ : Set (FreeGroup ℕ)) :=
    fun p hp => (PresentedGroup.mk (Sℕ : Set (FreeGroup ℕ)) (liftU p hp), liftRelS p hp)
  let decGrp : FreeGroup ℕ →* FreeGroup Y :=
    FreeGroup.lift fun k =>
      if h : ∃ y : Yω, enc y = k then FreeGroup.of (Classical.choose h).1 else 1
  have hdecGrp_enc : ∀ v : FreeGroup Yω, decGrp (FreeGroup.map enc v) = FreeGroup.map Subtype.val v := by
    intro v
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of y =>
      have h : ∃ y' : Yω, enc y' = enc y := ⟨y, rfl⟩
      simp only [FreeGroup.map.of, decGrp, FreeGroup.lift_apply_of, dif_pos h]
      congr 1
      exact congrArg Subtype.val (henc_inj (Classical.choose_spec h))
    | inv_of y =>
      have h : ∃ y' : Yω, enc y' = enc y := ⟨y, rfl⟩
      simp only [map_inv, FreeGroup.map.of, decGrp, FreeGroup.lift_apply_of, dif_pos h]
      congr 2
      exact congrArg Subtype.val (henc_inj (Classical.choose_spec h))
    | mul v₁ v₂ hv₁ hv₂ => simp [hv₁, hv₂]
  have hdecGrp_Sℕ : (Sℕ : Set (FreeGroup ℕ)).MapsTo decGrp S := by
    intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    change decGrp (FreeGroup.map enc (liftToω s.1 (hS₀_supp_ω s.1 s.2))) ∈ S
    rw [hdecGrp_enc, hliftToω (hw := hS₀_supp_ω s.1 s.2)]
    exact hS₀_sub s.2
  let decPres : PresentedGroup (Sℕ : Set (FreeGroup ℕ)) →* PresentedGroup S :=
    PresentedGroup.map decGrp hdecGrp_Sℕ
  have hmapPair_inj : ∀ p₁ (hp₁ : p₁ ∈ supp) p₂ (hp₂ : p₂ ∈ supp),
      mapPair p₁ hp₁ = mapPair p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg (fun q => decPres q.1) heq
    have h2 := congrArg (fun q => decGrp q.2.1) heq
    dsimp only [mapPair, liftU, liftRelS, liftS₀] at h1 h2
    change PresentedGroup.mk S (decGrp (FreeGroup.map enc (liftToω (uRep p₁.1) (hu_supp_ω p₁ hp₁)))) =
      PresentedGroup.mk S (decGrp (FreeGroup.map enc (liftToω (uRep p₂.1) (hu_supp_ω p₂ hp₂)))) at h1
    simp only [hdecGrp_enc, hliftToω, huRep] at h1
    simp only [hdecGrp_enc, hliftToω] at h2
    exact Prod.ext h1 (Subtype.ext h2)
  let cℕ : FreeAbelianGroup (PresentedGroup (Sℕ : Set (FreeGroup ℕ)) × (Sℕ : Set (FreeGroup ℕ))) :=
    ∑ p ∈ supp.attach, fsupp p.1 • FreeAbelianGroup.of (mapPair p.1 p.2)
  have hcℕ_ne : cℕ ≠ 0 := by
    intro h0
    obtain ⟨p₀, hp₀⟩ := hsupp_ne
    have hval := congrArg (fun z => (FreeAbelianGroup.equivFinsupp _ z) (mapPair p₀ hp₀)) h0
    simp only [cℕ, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_zsmul,
      FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hval
    have hterm : ∀ p ∈ supp.attach,
        fsupp p.1 * (if mapPair p.1 p.2 = mapPair p₀ hp₀ then (1 : ℤ) else 0) =
        if p = ⟨p₀, hp₀⟩ then fsupp p₀ else 0 := by
      intro p _
      by_cases hpeq : p = ⟨p₀, hp₀⟩
      · subst hpeq; simp
      · rw [if_neg hpeq, if_neg]
        · simp
        · intro hm
          exact hpeq (Subtype.ext (hmapPair_inj p.1 p.2 p₀ hp₀ hm))
    rw [Finset.sum_congr rfl hterm] at hval
    have hmem : (⟨p₀, hp₀⟩ : {p // p ∈ supp}) ∈ supp.attach := Finset.mem_attach _ _
    rw [Finset.sum_ite_eq' _ _ _] at hval
    rw [if_pos hmem] at hval
    exact Finsupp.mem_support_iff.mp hp₀ hval
  have hcℕ_zero : relationMap (Sℕ : Set (FreeGroup ℕ)) cℕ = 0 := by
    let elemℕ : ∀ p ∈ supp, ↥(Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))) := fun p hp =>
      ⟨liftU p hp * (liftRelS p hp).1 * (liftU p hp)⁻¹,
        Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (liftRelS p hp).2) _⟩
    let Lℕ : List {p // p ∈ supp} := supp.attach.toList
    let prodℕ : ↥(Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))) :=
      (Lℕ.map (fun p => elemℕ p.1 p.2 ^ fsupp p.1)).prod
    have hrel_eq : relationMap (Sℕ : Set (FreeGroup ℕ)) cℕ = Additive.ofMul (Abelianization.of prodℕ) := by
      simp only [cℕ, map_sum, map_zsmul]
      have hlist : Abelianization.of prodℕ =
          ∏ p ∈ supp.attach, Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1 := by
        have h1 : Abelianization.of prodℕ =
            (Lℕ.map (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)).prod := by
          simp [prodℕ, map_list_prod, List.map_map, Function.comp_def, map_zpow]
        rw [h1]
        exact list_map_toList_prod supp.attach (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)
      rw [hlist, ofMul_prod]
      refine Finset.sum_congr rfl fun p _ => ?_
      change fsupp p.1 • relationMap _ (FreeAbelianGroup.of (mapPair p.1 p.2)) =
        fsupp p.1 • Additive.ofMul (Abelianization.of (elemℕ p.1 p.2))
      congr 1
      exact relationMap_of_eq_of_mk_eq _ _ _ (liftU p.1 p.2) rfl
    rw [hrel_eq]
    change Additive.ofMul (Abelianization.of prodℕ) = Additive.ofMul 1
    congr 1
    let L_att : List {p // p ∈ supp} := L.pmap (fun p hp => ⟨p, hp⟩) (fun p hp => Finset.mem_toList.mp hp)
    let prodℕ' : ↥(Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))) :=
      (L_att.map (fun p => elemℕ p.1 p.2 ^ fsupp p.1)).prod
    have hAb_eq : Abelianization.of prodℕ = Abelianization.of prodℕ' := by
      have h1 : Abelianization.of prodℕ =
          ∏ p ∈ supp.attach, Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1 := by
        have : Abelianization.of prodℕ =
            (Lℕ.map (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)).prod := by
          simp [prodℕ, map_list_prod, List.map_map, Function.comp_def, map_zpow]
        rw [this]
        exact list_map_toList_prod supp.attach (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)
      have h2 : Abelianization.of prodℕ' =
          ∏ p ∈ supp.attach, Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1 := by
        have hperm : L_att.Perm supp.attach.toList := by
          rw [List.perm_iff_count]
          intro ⟨a, ha⟩
          have hnodup1 : L_att.Nodup :=
            List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) (Finset.nodup_toList supp)
          have hnodup2 : supp.attach.toList.Nodup := Finset.nodup_toList _
          rw [List.count_eq_one_of_mem hnodup1, List.count_eq_one_of_mem hnodup2]
          · exact Finset.mem_toList.mpr (Finset.mem_attach _ _)
          · exact List.mem_pmap.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
        have : Abelianization.of prodℕ' =
            (L_att.map (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)).prod := by
          simp [prodℕ', map_list_prod, List.map_map, Function.comp_def, map_zpow]
        rw [this, (hperm.map _).prod_eq]
        exact list_map_toList_prod supp.attach (fun p => Abelianization.of (elemℕ p.1 p.2) ^ fsupp p.1)
      rw [h1, h2]
    rw [hAb_eq, ← MonoidHom.mem_ker, Abelianization.ker_of]
    let inc₁ : Y₁ → Yω := fun y => ⟨y.1, hY₀_sub_Yω (Finset.mem_union_left _ (Finset.mem_union_left _ y.2))⟩
    let N₁ := Subgroup.normalClosure {v : FreeGroup Y₁ | FreeGroup.map Subtype.val v ∈ (T₁ : Set (FreeGroup Y))}
    have hle₁ : N₁ ≤ (Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))).comap (FreeGroup.map (enc ∘ inc₁)) := by
      apply Subgroup.normalClosure_le_normal
      intro v hv
      apply Subgroup.subset_normalClosure
      change FreeGroup.map (enc ∘ inc₁) v ∈ (Sℕ : Set (FreeGroup ℕ))
      have hv_S₀ : FreeGroup.map Subtype.val v ∈ S₀ :=
        Finset.mem_union_left _ (Finset.mem_coe.mp hv)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨FreeGroup.map Subtype.val v, hv_S₀⟩, Finset.mem_attach _ _, ?_⟩)
      dsimp only [liftS₀]
      rw [fg_map_comp]
      congr 1
      apply FreeGroup.map_injective Subtype.val_injective
      exact (hliftToω (hw := hS₀_supp_ω _ hv_S₀)).trans (fg_map_comp inc₁ Subtype.val v)
    let f₁ : ↥N₁ →* ↥(Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))) :=
      ((FreeGroup.map (enc ∘ inc₁)).comp N₁.subtype).codRestrict _ (fun x => hle₁ x.2)
    have hf₁_eq : f₁ z₁' = prodℕ' := by
      ext
      change FreeGroup.map (enc ∘ inc₁) z₁'.1 = prodℕ'.1
      have hlhs_img : FreeGroup.map (enc ∘ inc₁) z₁'.1 = FreeGroup.map enc (FreeGroup.map inc₁ z₁'.1) :=
        fg_map_comp _ _ _
      have hrhs_img : ∃ w : FreeGroup Yω, FreeGroup.map enc w = prodℕ'.1 ∧
          FreeGroup.map Subtype.val w = prodElem.1 := by
        have hval_prod : prodℕ'.1 = (L_att.map (fun p => (elemℕ p.1 p.2).1 ^ fsupp p.1)).prod := by
          change (Subgroup.normalClosure (Sℕ : Set (FreeGroup ℕ))).subtype prodℕ' = _
          simp only [prodℕ', map_list_prod, List.map_map, Function.comp_def, Subgroup.coe_subtype,
            Subgroup.coe_zpow]
        have hval_elem : prodElem.1 = (L.map (fun p => (elemOf p).1 ^ fsupp p)).prod := by
          change (Subgroup.normalClosure S).subtype prodElem = _
          simp only [prodElem, map_list_prod, List.map_map, Function.comp_def, Subgroup.coe_subtype,
            Subgroup.coe_zpow]
        refine ⟨(L_att.map (fun p =>
          (liftToω (uRep p.1.1) (hu_supp_ω p.1 p.2) *
            liftToω p.1.2.1 (hS₀_supp_ω p.1.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩))) *
            (liftToω (uRep p.1.1) (hu_supp_ω p.1 p.2))⁻¹) ^ fsupp p.1)).prod, ?_, ?_⟩
        · rw [hval_prod, map_list_prod, List.map_map]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          simp only [Function.comp_def, elemℕ, liftU, liftRelS, liftS₀, map_zpow, map_mul, map_inv]
        · rw [hval_elem, map_list_prod, List.map_map]
          have hL_eq : L = L_att.map Subtype.val := by
            dsimp only [L_att]
            rw [List.map_pmap]
            simp
          rw [hL_eq, List.map_map]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          simp only [Function.comp_def, elemOf, map_zpow, map_mul, map_inv, hliftToω]
      obtain ⟨w, hw_enc, hw_val⟩ := hrhs_img
      rw [hlhs_img, ← hw_enc]
      congr 1
      apply FreeGroup.map_injective Subtype.val_injective
      rw [← fg_map_comp]
      change FreeGroup.map Subtype.val z₁'.1 = FreeGroup.map Subtype.val w
      rw [hz₁_eq, hw_val]
    rw [← hf₁_eq]
    exact map_mem_commutator f₁ hz₁_comm
  exact hcℕ_ne (hSℕ_inj (hcℕ_zero.trans (map_zero _).symm))

/-- Part 2: From `H1` (identity-matrix systems of equations over arbitrary groups),
every balanced finite subpresentation of a contractible presentation on `ℕ` has trivial group. -/
private theorem balanced_trivial_of_H1 (h1 : H1) :
    ∀ (R : Set (FreeGroup ℕ)),
      Subgroup.normalClosure R = ⊤ →
      Function.Injective
        (FreeAbelianGroup.lift fun r : R =>
          (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
      ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ),
        (F : Set (FreeGroup ℕ)) ⊆ R → F.card = E.card →
        ∀ (r : F → FreeGroup E), (∀ x : F, FreeGroup.map Subtype.val (r x) = x.1) →
          Subsingleton (PresentedGroup (Set.range r)) := by
  classical
  intro R hR_top hR_ab F E hFR hcard r hr
  let abℕ : FreeGroup ℕ →* Multiplicative (FreeAbelianGroup ℕ) :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (FreeAbelianGroup.of x)
  let abMapR : FreeAbelianGroup R →+ FreeAbelianGroup ℕ :=
    FreeAbelianGroup.lift fun x : R => (abℕ x.1).toAdd
  -- Step 1: abMapR is surjective, hence bijective
  have hR_surj : Function.Surjective abMapR := by
    have hgen : ∀ n : ℕ, FreeAbelianGroup.of n ∈ abMapR.range := by
      intro n
      have hn : FreeGroup.of n ∈ Subgroup.normalClosure R := by rw [hR_top]; trivial
      have hle : Subgroup.normalClosure R ≤ (AddSubgroup.toSubgroup abMapR.range).comap abℕ := by
        rw [Subgroup.normalClosure, Subgroup.closure_le]
        intro z hz
        obtain ⟨x, hx, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
        obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
        change (abℕ (u * x * u⁻¹)).toAdd ∈ abMapR.range
        have hconj : abℕ (u * x * u⁻¹) = abℕ x := by
          simp only [map_mul, map_inv]
          rw [mul_comm (abℕ u) (abℕ x), mul_assoc, mul_inv_cancel, mul_one]
        rw [hconj]
        exact ⟨FreeAbelianGroup.of ⟨x, hx⟩, by simp [abMapR]⟩
      have hmem := hle hn
      simpa [abℕ] using hmem
    intro a
    change a ∈ abMapR.range
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact abMapR.range.zero_mem
    | of n => exact hgen n
    | neg n hn => exact abMapR.range.neg_mem hn
    | add x y hx hy => exact abMapR.range.add_mem hx hy
  let eAb : FreeAbelianGroup R ≃+ FreeAbelianGroup ℕ := AddEquiv.ofBijective abMapR ⟨hR_ab, hR_surj⟩
  let Φ : (R →₀ ℤ) ≃ₗ[ℤ] (ℕ →₀ ℤ) :=
    ((FreeAbelianGroup.equivFinsupp R).symm.trans (eAb.trans (FreeAbelianGroup.equivFinsupp ℕ))).toIntLinearEquiv
  have hΦ_single : ∀ x : R, Φ (Finsupp.single x 1) = FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd := by
    intro x
    change FreeAbelianGroup.equivFinsupp ℕ (abMapR ((FreeAbelianGroup.equivFinsupp R).symm (Finsupp.single x 1))) = _
    have hs : (FreeAbelianGroup.equivFinsupp R).symm (Finsupp.single x 1) = FreeAbelianGroup.of x := by
      apply (FreeAbelianGroup.equivFinsupp R).injective
      simp
    rw [hs]
    simp [abMapR]
  -- Step 2: Dual functionals c_i(n) := Φ.symm(single n 1) i vanish for n ∈ E and i ∉ F
  let c : R → ℕ → ℤ := fun i n => (Φ.symm (Finsupp.single n 1)) i
  have hc_orth : ∀ i x : R,
      Finsupp.linearCombination ℤ (c i) (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) =
      if x = i then 1 else 0 := by
    intro i x
    rw [← hΦ_single x]
    have hl : ∀ v : ℕ →₀ ℤ, Finsupp.linearCombination ℤ (c i) v = (Φ.symm v) i := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single n k =>
        simp only [Finsupp.linearCombination_single, smul_eq_mul, c]
        have : Finsupp.single n k = k • Finsupp.single n (1 : ℤ) := by simp [Finsupp.smul_single]
        rw [this, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hl, Φ.symm_apply_apply, Finsupp.single_apply]
  have hc_zero_E : ∀ (i : R), i.1 ∉ F → ∀ n ∈ E, c i n = 0 := by
    intro i hi n hn
    -- Show linear map (F → ℚ) → (E → ℚ) is injective, hence surjective by card equality
    let Lℚ : (F → ℚ) →ₗ[ℚ] (E → ℚ) :=
      { toFun := fun v e =>
          ∑ x : F, v x * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd e.1 : ℤ) : ℚ)
        map_add' := fun u v => by ext e; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k v => by ext e; simp [mul_assoc, Finset.mul_sum] }
    have hLℚ_inj : Function.Injective Lℚ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      -- Clear denominators of v : F → ℚ to get an integer linear combination
      let D : ℕ := ∏ x : F, (v x).den
      have hD_pos : 0 < D := Finset.prod_pos fun x _ => (v x).pos
      let vℤ : F → ℤ := fun x => (v x).num * ((D / (v x).den : ℕ) : ℤ)
      have hvℤ : ∀ x : F, (vℤ x : ℚ) = (D : ℚ) * v x := by
        intro x
        have hdvd : (v x).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
        have hmul : ((D / (v x).den : ℕ) : ℚ) * ((v x).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((v x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v x).den_nz
        calc (vℤ x : ℚ) = ((v x).num : ℚ) * ((D / (v x).den : ℕ) : ℚ) := by simp only [vℤ, Int.cast_mul, Int.cast_natCast]
          _ = ((v x).num : ℚ) / ((v x).den : ℚ) * (((D / (v x).den : ℕ) : ℚ) * ((v x).den : ℚ)) := by
            field_simp [hden_ne]
          _ = v x * (D : ℚ) := by rw [hmul, Rat.num_div_den]
          _ = (D : ℚ) * v x := mul_comm _ _
      let elem : FreeAbelianGroup R :=
        ∑ x : F, vℤ x • FreeAbelianGroup.of ⟨x.1, hFR x.2⟩
      have helem_zero : abMapR elem = 0 := by
        apply (FreeAbelianGroup.equivFinsupp ℕ).injective
        rw [map_zero]
        ext k
        simp only [elem, map_sum, map_zsmul, abMapR, FreeAbelianGroup.lift_apply_of,
          Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hk : k ∈ E
        · have hq : ((∑ x : F, vℤ x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k : ℤ) : ℚ) = 0 := by
            push_cast
            have hsum_eq : ∑ x : F, (vℤ x : ℚ) * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd k : ℤ) : ℚ) =
                (D : ℚ) * Lℚ v ⟨k, hk⟩ := by
              simp only [Lℚ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hvℤ x, mul_assoc]
            rw [hsum_eq, hv, Pi.zero_apply, mul_zero]
          exact Int.cast_eq_zero.mp hq
        · refine Finset.sum_eq_zero fun x _ => ?_
          have hzero : (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k = 0 := by
            rw [← hr x]
            change (FreeAbelianGroup.equivFinsupp ℕ
              (FreeGroup.lift (fun y : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of y))
                (FreeGroup.map Subtype.val (r x))).toAdd) k = 0
            rw [abWord_comp_map]
            have : ∀ a : FreeAbelianGroup E, (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.map Subtype.val a)) k = 0 := by
              intro a
              induction a using FreeAbelianGroup.induction_on with
              | zero => simp
              | of e =>
                simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
                  Finsupp.single_apply]
                rw [if_neg]
                rintro rfl
                exact hk e.2
              | neg e he => simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, he, neg_zero]
              | add a b ha hb => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
            exact this _
          rw [hzero, mul_zero]
      have helem_0 : elem = 0 := hR_ab (helem_zero.trans (map_zero _).symm)
      funext x
      have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp R z) ⟨x.1, hFR x.2⟩) helem_0
      simp only [elem, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_zsmul,
        FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hcoef
      have hterm : ∀ y : F,
          vℤ y * (if (⟨y.1, hFR y.2⟩ : R) = ⟨x.1, hFR x.2⟩ then (1 : ℤ) else 0) =
          if y = x then vℤ x else 0 := by
        intro y
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [if_neg hyx, if_neg]
          · simp
          · intro h; exact hyx (Subtype.ext (congrArg (fun z : R => z.1) h))
      rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_ite_eq'] at hcoef
      simp only [Finset.mem_univ, ↓reduceIte] at hcoef
      have hq : (D : ℚ) * v x = 0 := by rw [← hvℤ x, hcoef, Int.cast_zero]
      exact (mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hLℚ_surj : Function.Surjective Lℚ := by
      have hdim : Module.finrank ℚ (F → ℚ) = Module.finrank ℚ (E → ℚ) := by
        simp [hcard]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLℚ_inj
    obtain ⟨v, hv⟩ := hLℚ_surj (fun e => if e.1 = n then 1 else 0)
    let D : ℕ := ∏ x : F, (v x).den
    have hD_pos : 0 < D := Finset.prod_pos fun x _ => (v x).pos
    let vℤ : F → ℤ := fun x => (v x).num * ((D / (v x).den : ℕ) : ℤ)
    have hvℤ : ∀ x : F, (vℤ x : ℚ) = (D : ℚ) * v x := by
      intro x
      have hdvd : (v x).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
      have hmul : ((D / (v x).den : ℕ) : ℚ) * ((v x).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((v x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v x).den_nz
      calc (vℤ x : ℚ) = ((v x).num : ℚ) * ((D / (v x).den : ℕ) : ℚ) := by simp only [vℤ, Int.cast_mul, Int.cast_natCast]
        _ = ((v x).num : ℚ) / ((v x).den : ℚ) * (((D / (v x).den : ℕ) : ℚ) * ((v x).den : ℚ)) := by
          field_simp [hden_ne]
        _ = v x * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * v x := mul_comm _ _
    let wF : R →₀ ℤ := ∑ x : F, vℤ x • Finsupp.single ⟨x.1, hFR x.2⟩ 1
    have hΦwF : Φ wF = (D : ℤ) • Finsupp.single n 1 := by
      ext k
      simp only [wF, map_sum, map_smul, hΦ_single, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hk : k ∈ E
      · apply Int.cast_injective (α := ℚ)
        push_cast
        have hsum_eq : ∑ x : F, (vℤ x : ℚ) * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd k : ℤ) : ℚ) =
            (D : ℚ) * Lℚ v ⟨k, hk⟩ := by
          simp only [Lℚ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hvℤ x, mul_assoc]
        rw [hsum_eq, hv]
        by_cases hkn : n = k
        · subst hkn; simp
        · simp [hkn, Ne.symm hkn]
      · have hnk : n ≠ k := fun h => hk (h ▸ hn)
        rw [if_neg hnk, mul_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hzero : (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k = 0 := by
          rw [← hr x]
          change (FreeAbelianGroup.equivFinsupp ℕ
            (FreeGroup.lift (fun y : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of y))
              (FreeGroup.map Subtype.val (r x))).toAdd) k = 0
          rw [abWord_comp_map]
          have : ∀ a : FreeAbelianGroup E, (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.map Subtype.val a)) k = 0 := by
            intro a
            induction a using FreeAbelianGroup.induction_on with
            | zero => simp
            | of e =>
              simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
                Finsupp.single_apply]
              rw [if_neg]
              rintro rfl
              exact hk e.2
            | neg e he => simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, he, neg_zero]
            | add a b ha hb => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
          exact this _
        rw [hzero, mul_zero]
    have hD_mul : (D : ℤ) * c i n = wF i := by
      have h1 := congrArg (fun z => (Φ.symm z) i) hΦwF
      rw [Φ.symm_apply_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    have hwF_i : wF i = 0 := by
      simp only [wF, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      · simp
      · intro h
        exact hi (congrArg Subtype.val h ▸ x.2)
    rw [hwF_i] at hD_mul
    exact (mul_eq_zero.mp hD_mul).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  -- Step 3: For any g ∈ PresentedGroup (Set.range r), show g = 1 via finite relators + H1
  refine ⟨fun g₁ g₂ => ?_⟩
  suffices htriv : ∀ g : PresentedGroup (Set.range r), g = 1 by
    rw [htriv g₁, htriv g₂]
  intro g
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective (Set.range r) g
  have hu_mem : FreeGroup.map Subtype.val u ∈ Subgroup.normalClosure R := by rw [hR_top]; trivial
  -- Extract finite subset R₀ ⊆ R witnessing hu_mem
  have hfin : ∃ R₀ : Finset (FreeGroup ℕ), (R₀ : Set (FreeGroup ℕ)) ⊆ R ∧
      FreeGroup.map Subtype.val u ∈ Subgroup.normalClosure (R₀ : Set (FreeGroup ℕ)) := by
    suffices ∀ z ∈ Subgroup.normalClosure R, ∃ R₀ : Finset (FreeGroup ℕ),
        (R₀ : Set (FreeGroup ℕ)) ⊆ R ∧ z ∈ Subgroup.normalClosure (R₀ : Set (FreeGroup ℕ)) from
      this _ hu_mem
    intro z hz
    rw [Subgroup.normalClosure] at hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨v, rfl⟩ := isConj_iff.mp hconj
      exact ⟨{t}, by simp [ht], Subgroup.normalClosure_normal.conj_mem t (Subgroup.subset_normalClosure (by simp)) v⟩
    | one => exact ⟨∅, by simp, Subgroup.one_mem _⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨R₁, hR₁, hx⟩ := ihx
      obtain ⟨R₂, hR₂, hy⟩ := ihy
      exact ⟨R₁ ∪ R₂, by rw [Finset.coe_union]; exact Set.union_subset hR₁ hR₂,
        Subgroup.mul_mem _
          (Subgroup.normalClosure_mono (by intro z hz; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hz)) hx)
          (Subgroup.normalClosure_mono (by intro z hz; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hz)) hy)⟩
    | inv x _ ihx =>
      obtain ⟨R₁, hR₁, hx⟩ := ihx
      exact ⟨R₁, hR₁, Subgroup.inv_mem _ hx⟩
  obtain ⟨R₀, hR₀_sub, hu_R₀⟩ := hfin
  let I₀ : Finset (FreeGroup ℕ) := R₀ \ F
  let m : ℕ := I₀.card
  let eI : Fin m ≃ I₀ := I₀.equivFin.symm
  let relOf : Fin m → R := fun k => ⟨(eI k).1, hR₀_sub (Finset.mem_sdiff.mp (eI k).2).1⟩
  have hrelOf_notF : ∀ k : Fin m, (relOf k).1 ∉ F := fun k => (Finset.mem_sdiff.mp (eI k).2).2
  have hrelOf_inj : Function.Injective relOf := fun k₁ k₂ h =>
    eI.injective (Subtype.ext (show (eI k₁).1 = (eI k₂).1 from congrArg (fun z : R => z.1) h))
  let G := PresentedGroup (Set.range r)
  let Ψ : FreeGroup ℕ →* Monoid.Coprod G (FreeGroup (Fin m)) :=
    FreeGroup.lift fun n =>
      if hn : n ∈ E then
        Monoid.Coprod.inl (PresentedGroup.of ⟨n, hn⟩)
      else
        Monoid.Coprod.inr (((List.finRange m).map fun k => FreeGroup.of k ^ c (relOf k) n).prod)
  have hΨ_old : ∀ v : FreeGroup E,
      Ψ (FreeGroup.map Subtype.val v) = Monoid.Coprod.inl (PresentedGroup.mk (Set.range r) v) := by
    intro v
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of e =>
      simp only [FreeGroup.map.of, Ψ, FreeGroup.lift_apply_of, dif_pos e.2]
      rfl
    | inv_of e =>
      simp only [map_inv, FreeGroup.map.of, Ψ, FreeGroup.lift_apply_of, dif_pos e.2]
      rfl
    | mul v₁ v₂ h₁ h₂ => simp [h₁, h₂]
  let w : Fin m → Monoid.Coprod G (FreeGroup (Fin m)) := fun k => Ψ (relOf k).1
  have hw_exp : ∀ i j : Fin m,
      Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
        (FreeGroup.lift fun k => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) (w i) =
      if i = j then Multiplicative.ofAdd (1 : ℤ) else 1 := by
    intro i j
    let expJ : Monoid.Coprod G (FreeGroup (Fin m)) →* Multiplicative ℤ :=
      Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
        (FreeGroup.lift fun k => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1)
    have hcomp : expJ.comp Ψ =
        (AddMonoidHom.toMultiplicative
          (Finsupp.linearCombination ℤ (c (relOf j))).toAddMonoidHom).comp
          ((FreeAbelianGroup.equivFinsupp ℕ).toMultiplicative.toMonoidHom.comp abℕ) := by
      refine FreeGroup.ext_hom _ _ fun n => ?_
      simp only [MonoidHom.comp_apply, Ψ, FreeGroup.lift_apply_of, abℕ]
      by_cases hn : n ∈ E
      · rw [dif_pos hn]
        simp only [expJ, Monoid.Coprod.lift_apply_inl, MonoidHom.one_apply]
        change (1 : Multiplicative ℤ) =
          Multiplicative.ofAdd (Finsupp.linearCombination ℤ (c (relOf j))
            (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.of n)))
        simp only [FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
          Finsupp.linearCombination_single, one_smul]
        rw [hc_zero_E (relOf j) (hrelOf_notF j) n hn]
        rfl
      · rw [dif_neg hn]
        simp only [expJ, Monoid.Coprod.lift_apply_inr, map_list_prod, List.map_map,
          Function.comp_def, map_zpow, FreeGroup.lift_apply_of]
        have hprod : ((List.finRange m).map fun k : Fin m =>
            (if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) ^ c (relOf k) n).prod =
            Multiplicative.ofAdd (c (relOf j) n) := by
          have hfin : ((List.finRange m).map fun k : Fin m =>
              (if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) ^ c (relOf k) n).prod =
              ∏ k : Fin m, (if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) ^ c (relOf k) n := by
            rw [← Fin.prod_univ_def]
          rw [hfin]
          have hterm : ∀ k : Fin m,
              (if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) ^ c (relOf k) n =
              if k = j then Multiplicative.ofAdd (c (relOf j) n) else 1 := by
            intro k
            by_cases hkj : k = j
            · subst hkj; simp [← ofAdd_zsmul]
            · simp [hkj]
          rw [Finset.prod_congr rfl (fun k _ => hterm k)]
          simp
        rw [hprod]
        change Multiplicative.ofAdd (c (relOf j) n) =
          Multiplicative.ofAdd (Finsupp.linearCombination ℤ (c (relOf j))
            (FreeAbelianGroup.equivFinsupp ℕ (FreeAbelianGroup.of n)))
        simp [FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
          Finsupp.linearCombination_single]
    have hval := DFunLike.congr_fun hcomp (relOf i).1
    simp only [MonoidHom.comp_apply] at hval
    change expJ (w i) = _
    rw [hval]
    change Multiplicative.ofAdd
      (Finsupp.linearCombination ℤ (c (relOf j)) (FreeAbelianGroup.equivFinsupp ℕ (abℕ (relOf i).1).toAdd)) = _
    rw [hc_orth (relOf j) (relOf i)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : relOf i ≠ relOf j := fun h => hij (hrelOf_inj h)
      simp [hij, hne]
  have hle_w : Subgroup.normalClosure (R₀ : Set (FreeGroup ℕ)) ≤
      (Subgroup.normalClosure (Set.range w)).comap Ψ := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    by_cases hxF : x ∈ F
    · have hx_eq : x = FreeGroup.map Subtype.val (r ⟨x, hxF⟩) := (hr ⟨x, hxF⟩).symm
      change Ψ x ∈ Subgroup.normalClosure (Set.range w)
      rw [hx_eq, hΨ_old, PresentedGroup.one_of_mem (Set.mem_range_self (⟨x, hxF⟩ : F)), map_one]
      exact Subgroup.one_mem _
    · have hxI : x ∈ I₀ := Finset.mem_sdiff.mpr ⟨hx, hxF⟩
      change Ψ x ∈ Subgroup.normalClosure (Set.range w)
      exact Subgroup.subset_normalClosure ⟨eI.symm ⟨x, hxI⟩, by simp [w, relOf]⟩
  have hin : Ψ (FreeGroup.map Subtype.val u) ∈ Subgroup.normalClosure (Set.range w) := hle_w hu_R₀
  rw [hΨ_old] at hin
  have hmk : ((QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl)
      (PresentedGroup.mk (Set.range r) u) =
      ((QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl) 1 := by
    simp only [MonoidHom.comp_apply, map_one]
    exact (QuotientGroup.eq_one_iff _).mpr hin
  exact h1 G m w hw_exp hmk

end Proofs

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_265770.main := by
  intro h1 h2 h3 X R S hSR hR
  obtain ⟨Y, R', S', hS'_sub, hNR'_top, hab_inj, hback⟩ := reduce_to_trivial_group R S hSR hR
  exact hback (countable_finite_descent R' S' hS'_sub hNR'_top hab_inj
    (h3 (balanced_trivial_of_H1 h1) h2))

end OMA.R_mo_265770_R1
