import OMAStatements.S_mo_490542
import Mathlib

open CategoryTheory AlgebraicGeometry OMA.S_mo_490542 MvPolynomial
open HomogeneousLocalization
noncomputable section
namespace OMA_Helpers

abbrev E := Fin 3 →₀ ℕ
abbrev P := MvPolynomial (Fin 3) ℂ
def wt (d : E) := d 0 + 2 * d 1 + 3 * d 2
def ex (i : Fin 8) : E := Finsupp.equivFunOnFinite.symm
  (![![0,0,5], ![0,1,1], ![0,5,0], ![1,0,3], ![1,2,0], ![2,0,1], ![3,1,0], ![5,0,0]] i)

def act (z : ℂ) := aeval (R := ℂ) fun i : Fin 3 =>
  (C (z ^ (i.val + 1)) * X i : P)

lemma act_mono (z : ℂ) (d : E) (r : ℂ) :
    act z (monomial d r) = monomial d (r * z ^ wt d) := by
  have h := aeval_monomial (R := ℂ) (fun i : Fin 3 => (X i : P)) d (r * z ^ wt d)
  rw [aeval_X_left, AlgHom.id_apply] at h
  rw [h, act, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, wt, pow_add, pow_mul, mul_pow, algebraMap_eq]
  ring

lemma good (p : invariants) (d : E) (h : coeff d p.val ≠ 0) : 5 ∣ wt d := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hz : IsPrimitiveRoot z 5 := by simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hp := p.property
  simp only [invariants, Algebra.mem_iInf] at hp
  have e : act z p.val = p.val := hp z hz.pow_eq_one
  apply hz.dvd_of_pow_eq_one
  apply mul_left_cancel₀ h
  rw [mul_one]
  have t := congrArg (coeff d) e
  conv_lhs at t => rw [as_sum p.val, map_sum, coeff_sum]
  simpa [act_mono, coeff_monomial, mem_support_iff.mpr h] using t

lemma exgood (i : Fin 8) : 5 ∣ wt (ex i) := by
  fin_cases i <;> decide

def gen (i : Fin 8) : invariants := ⟨monomial (ex i) 1, by
  simp only [invariants, Algebra.mem_iInf]
  intro z hz
  change act z _ = _
  rw [act_mono, show z ^ wt (ex i) = 1 from by
    obtain ⟨m, hm⟩ := exgood i
    rw [hm, pow_mul, hz, one_pow], mul_one]
  rfl⟩

lemma factor (d : E) (hd : 5 ∣ wt d) (hne : d ≠ 0) : ∃ i, ex i ≤ d := by
  have hn : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    fin_cases i <;> simp [h]
  have step (i : Fin 8) (h : ex i 0 ≤ d 0 ∧ ex i 1 ≤ d 1 ∧ ex i 2 ≤ d 2) :
      ∃ j, ex j ≤ d := by
    exact ⟨i, fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  unfold wt at hd
  by_cases h0 : 0 ≤ d 0 ∧ 0 ≤ d 1 ∧ 5 ≤ d 2
  · exact step 0 h0
  by_cases h1 : 0 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2
  · exact step 1 h1
  by_cases h2 : 0 ≤ d 0 ∧ 5 ≤ d 1 ∧ 0 ≤ d 2
  · exact step 2 h2
  by_cases h3 : 1 ≤ d 0 ∧ 0 ≤ d 1 ∧ 3 ≤ d 2
  · exact step 3 h3
  by_cases h4 : 1 ≤ d 0 ∧ 2 ≤ d 1 ∧ 0 ≤ d 2
  · exact step 4 h4
  by_cases h5 : 2 ≤ d 0 ∧ 0 ≤ d 1 ∧ 1 ≤ d 2
  · exact step 5 h5
  by_cases h6 : 3 ≤ d 0 ∧ 1 ≤ d 1 ∧ 0 ≤ d 2
  · exact step 6 h6
  by_cases h7 : 5 ≤ d 0 ∧ 0 ≤ d 1 ∧ 0 ≤ d 2
  · exact step 7 h7
  generalize d 0 = a, d 1 = b, d 2 = c at *
  have ha : a < 5 := by omega
  have hb : b < 5 := by omega
  have hc : c < 5 := by omega
  interval_cases b <;> interval_cases c <;> omega

lemma minimal (i : Fin 8) (d : E) (hd : 5 ∣ wt d) (hne : d ≠ 0)
    (hle : d ≤ ex i) : d = ex i := by
  obtain ⟨j,hj⟩ := factor d hd hne
  have e : ∀ a b, ex a 0 ≤ ex b 0 → ex a 1 ≤ ex b 1 → ex a 2 ≤ ex b 2 → a = b := by
    decide
  have l := hj.trans hle
  obtain rfl := e j i (l 0) (l 1) (l 2)
  exact le_antisymm hle hj

lemma generated (S : Subalgebra ℂ P) (hs : ∀ i, (gen i).val ∈ S)
    (d : E) (hd : 5 ∣ wt d) (r : ℂ) : monomial d r ∈ S := by
  by_cases h : d = 0
  · subst d
    exact S.algebraMap_mem r
  obtain ⟨i,hi⟩ := factor d hd h
  obtain ⟨b,hb⟩ := exists_add_of_le hi
  have hw : wt d = wt (ex i) + wt b := by simp [hb, wt]; omega
  have pos : 0 < wt (ex i) := (by decide : ∀ j, 0 < wt (ex j)) i
  have g := generated S hs b (by rw [hw] at hd; exact (Nat.dvd_add_right (exgood i)).mp hd) r
  rw [hb, ← one_mul r, ← monomial_mul]
  exact S.mul_mem (hs i) g
termination_by wt d
decreasing_by omega

lemma nz (i : Fin 8) : ex i ≠ 0 := by
  intro h
  have t := (by decide : ∀ j, 0 < wt (ex j)) i
  rw [h] at t
  exact (by decide : ¬ 0 < wt 0) t

lemma prodcoeff (p q : invariants) (i : Fin 8) :
    coeff (ex i) (p.val * q.val) =
    coeff 0 p.val * coeff (ex i) q.val + coeff (ex i) p.val * coeff 0 q.val := by
  rw [coeff_mul]
  let s : Finset (E × E) := {(0, ex i), (ex i, 0)}
  have sub : s ⊆ Finset.HasAntidiagonal.antidiagonal (ex i) := by
    intro x hx
    simp [s] at hx
    rcases hx with rfl | rfl <;> simp
  rw [← Finset.sum_subset sub]
  · simp [s, (nz i).symm]
  rintro ⟨a,b⟩ hab h
  have e : a + b = ex i := by simpa using hab
  by_cases ha : coeff a p.val = 0
  · simp [ha]
  exfalso
  apply h
  by_cases he : a = 0
  · subst a
    simp_all [s]
  have he' := minimal i a (good p a ha) he (by rw [← e]; exact le_self_add)
  have hb : b = 0 := add_left_cancel (show a + b = a + 0 by rw [e, he', add_zero])
  simp [s, he', hb]

abbrev V := Fin 8 → ℂ
abbrev D := TrivSqZeroExt ℂ V

def jet : invariants →ₐ[ℂ] D where
  toFun p := ⟨constantCoeff p.val, fun i => coeff (ex i) p.val⟩
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp <;> rfl
  map_one' := by ext i <;> simp [coeff_one, nz, eq_comm]
  map_mul' p q := by
    ext i
    · exact map_mul constantCoeff _ _
    · change coeff (ex i) (p.val * q.val) = _
      rw [prodcoeff]
      rfl
  commutes' r := by
    ext i <;> simp [MvPolynomial.algebraMap_eq, coeff_C, nz, eq_comm] <;> rfl

lemma localD : IsLocalRing D := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

variable {n : ℕ}

abbrev G (n : ℕ) := homogeneousSubmodule (Fin (n+1)) ℂ
abbrev xx (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ := X i
abbrev A (i : Fin (n+1)) := Away (G n) (xx i)

lemma hx (i : Fin (n+1)) : xx i ∈ G n 1 := isHomogeneous_X ℂ i

def base (i : Fin (n+1)) : ℂ →+* A i :=
  (fromZeroRingHom (G n) (Submonoid.powers (xx i))).comp (algebraMap ℂ (G n 0))

def coord (i j : Fin (n+1)) : A i :=
  Away.mk (G n) (hx i) 1 (xx j) (by simpa using isHomogeneous_X ℂ j)

lemma selfcoord (i : Fin (n+1)) : coord i i = 1 := by
  apply val_injective
  rw [coord, Away.val_mk, val_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp [xx]

lemma coverChart (i : Fin (n+1)) :
    Function.Surjective (eval₂Hom (base i) (coord i)) := by
  intro x
  obtain ⟨m,p,hp,rfl⟩ := Away.mk_surjective (G n) (hx i) x
  refine ⟨p, ?_⟩
  apply val_injective
  rw [Away.val_mk, Localization.mk_eq_mk', eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  let L := Localization.Away (xx i)
  let u := algebraMap (A i) L
  let v := algebraMap (MvPolynomial (Fin (n+1)) ℂ) L
  change v p = u (eval₂Hom (base i) (coord i) p) * v (xx i ^ m)
  simp only [G, mem_homogeneousSubmodule, smul_eq_mul, mul_one] at hp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ a b => rw [map_add, map_add, map_add, add_mul, ← a, ← b]
  | monomial d r h =>
    have e : d.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact h
    have hc : ∀ j, u (coord i j) * v (xx i) = v (xx j) := by
      intro j
      change val (coord i j) * v (xx i) = _
      rw [coord, Away.val_mk, Localization.mk_eq_mk']
      have t := IsLocalization.mk'_spec L (xx j)
        (⟨xx i ^ 1, by use 1⟩ : Submonoid.powers (xx i))
      dsimp only at t
      conv_lhs at t => rhs; rw [pow_one]
      exact t
    have hb : u (base i r) = v (C r) := by rfl
    rw [coe_eval₂Hom, eval₂_monomial, map_mul, hb, ← e, map_pow]
    rw [monomial_eq, map_mul]
    rw [show d.degree = ∑ j ∈ d.support, d j from rfl, ← Finset.prod_pow_eq_pow_sum]
    simp only [Finsupp.prod, map_prod, map_pow, mul_assoc, ← Finset.prod_mul_distrib,
      ← mul_pow, hc, xx]

abbrev inc (i : Fin (n+1)) := Proj.awayι (G n) (xx i) (hx i) Nat.one_pos

lemma inc_over (i : Fin (n+1)) :
    inc i ≫ projSpaceStr ℂ n = Spec.map (CommRingCat.ofHom (base i)) := by
  unfold inc projSpaceStr
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

lemma upper : ∃ f : moduliTwo ⟶ projSpace ℂ 8,
    IsImmersion f ∧ f ≫ projSpaceStr ℂ 8 = moduliTwoStr := by
  unfold moduliTwo moduliTwoStr
  let i : Fin (8+1) := 0
  let g := (aeval (R := ℂ) (Fin.cons (1 : invariants) gen)).toRingHom
  have gi : g (xx i) = 1 := by simp [g, xx, i]
  let L := Localization.Away (xx i)
  let v := algebraMap (MvPolynomial (Fin 9) ℂ) L
  let u := algebraMap (A i) L
  let w : L →+* invariants := IsLocalization.Away.lift (xx i) (g := g)
    (gi.symm ▸ isUnit_one)
  let f := w.comp u
  have he (p) : w (v p) = g p := IsLocalization.Away.lift_eq _ _ _
  have hb (r) : f (base i r) = algebraMap ℂ invariants r := by
    change w (v (C r)) = _
    rw [he]
    simp [g]
  have hg (j : Fin 8) : f (coord i j.succ) = gen j := by
    have t := IsLocalization.mk'_spec L (xx j.succ)
      (⟨xx i ^ 1, by use 1⟩ : Submonoid.powers (xx i))
    have hu : u (coord i j.succ) = IsLocalization.mk' L (xx j.succ)
        (⟨xx i ^ 1, by use 1⟩ : Submonoid.powers (xx i)) := by
      change val (coord i j.succ) = _
      rw [coord, Away.val_mk, Localization.mk_eq_mk']
    rw [← hu] at t
    change u (coord i j.succ) * v (xx i ^ 1) = v (xx j.succ) at t
    have e := congrArg w t
    rw [map_mul, he, pow_one, gi, mul_one, he] at e
    change w (u _) = _
    rw [e]
    simp [g, xx]
  have hf : Function.Surjective f := by
    let S : Subalgebra ℂ P := {
      (invariants.val.toRingHom.comp f).range with
      algebraMap_mem' := fun r => ⟨base i r, congrArg Subtype.val (hb r)⟩ }
    intro p
    have h : p.val ∈ S := by
      rw [as_sum p.val]
      exact S.sum_mem fun d hd => generated S
        (fun j => ⟨coord i j.succ, congrArg Subtype.val (hg j)⟩) d
        (good p d (mem_support_iff.mp hd)) _
    obtain ⟨a,ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom f) hf
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ inc i, by unfold inc; infer_instance, ?_⟩
  rw [Category.assoc, inc_over, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext hb)

lemma liftChart (k : Spec (CommRingCat.of D) ⟶ projSpace ℂ n)
    (hk : k ≫ projSpaceStr ℂ n = Spec.map (CommRingCat.ofHom (algebraMap ℂ D))) :
    ∃ (i : Fin (n+1)) (a : A i →+* D),
      Spec.map (CommRingCat.ofHom a) ≫ inc i = k ∧
      ∀ r, a (base i r) = algebraMap ℂ D r := by
  have := localD
  have ha : Algebra.adjoin (G n 0) (Set.range (@xx n)) = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (algebraMap ℂ (G n 0) r)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j,rfl⟩)
  have hc := Proj.iSup_basicOpen_eq_top' (G n) xx (fun i => ⟨1,hx i⟩) ha
  have h : k (IsLocalRing.closedPoint D) ∈ ⨆ i, Proj.basicOpen (G n) (xx i) := by
    rw [hc]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hr : Set.range k ⊆ Set.range (inc i) := by
    rintro _ ⟨x,rfl⟩
    change k x ∈ (inc i).opensRange
    change k x ∈ (Proj.awayι (G n) (xx i) (hx i) Nat.one_pos).opensRange
    rw [Proj.opensRange_awayι]
    exact ((IsLocalRing.specializes_closedPoint x).map k.continuous).mem_open
      (Proj.basicOpen (G n) (xx i)).isOpen hi
  let a := Spec.preimage (IsOpenImmersion.lift (inc i) k hr)
  have eq : Spec.map a ≫ inc i = k := by
    rw [show Spec.map a = _ from Spec.map_preimage _, IsOpenImmersion.lift_fac]
  refine ⟨i,a.hom,eq,?_⟩
  rw [← eq, Category.assoc, inc_over, ← Spec.map_comp] at hk
  intro r
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hk)) r

def dot (v : V) : V →ₗ[ℂ] ℂ where
  toFun x := ∑ j, v j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

abbrev test (v : V) := TrivSqZeroExt.map (dot v)

lemma recover (v : V) (i : Fin 8) : (test v (jet (gen i))).snd = v i := by
  have inj : Function.Injective ex := by
    intro a b h
    exact (by decide : ∀ a b, ex a 0 = ex b 0 → ex a 1 = ex b 1 → ex a 2 = ex b 2 → a = b)
      a b (by rw [h]) (by rw [h]) (by rw [h])
  rw [test, TrivSqZeroExt.snd_map]
  change ∑ j, v j * coeff (ex j) (monomial (ex i) (1 : ℂ)) = v i
  simp [coeff_monomial, inj.eq_iff]

lemma distinguish (i : Fin (n+1)) (a : A i →+* D)
    (ha : ∀ r, a (base i r) = algebraMap ℂ D r)
    (v w : V) (h : ∀ j : Fin n,
      dot v (a (coord i (i.succAbove j))).snd = dot w (a (coord i (i.succAbove j))).snd) :
    (test v).toRingHom.comp a = (test w).toRingHom.comp a := by
  let b := eval₂Hom (base i) (coord i)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := coverChart i x
  suffices ((test v).toRingHom.comp a).comp b = ((test w).toRingHom.comp a).comp b from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [b, ha]
  · intro j
    simp only [RingHom.comp_apply, b, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    by_cases hj : j = i
    · simp [hj, selfcoord]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    apply TrivSqZeroExt.ext
    · simp [test]
    · simpa only [test, TrivSqZeroExt.snd_map] using h k

lemma lower (f : moduliTwo ⟶ projSpace ℂ n) [IsImmersion f]
    (hf : f ≫ projSpaceStr ℂ n = moduliTwoStr) : 8 ≤ n := by
  unfold moduliTwo at *
  let t := Spec.map (CommRingCat.ofHom jet.toRingHom)
  have ht : (t ≫ f) ≫ projSpaceStr ℂ n =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ D)) := by
    rw [Category.assoc, hf]
    unfold t moduliTwoStr
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext jet.commutes))
  obtain ⟨i,a,he,ha⟩ := liftChart (t ≫ f) ht
  let F : V →ₗ[ℂ] (Fin n → ℂ) := {
    toFun := fun v j => dot v (a (coord i (i.succAbove j))).snd
    map_add' := by intros; ext; simp [dot, add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [dot, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective F := by
    intro v w h
    have e := distinguish i a ha v w (congrFun h)
    let s := fun v => Spec.map (CommRingCat.ofHom (test v).toRingHom)
    have eq : s v ≫ t = s w ≫ t := by
      apply (cancel_mono f).mp
      rw [Category.assoc, Category.assoc, ← he, ← Category.assoc, ← Category.assoc]
      unfold s
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun r : A i →+* TrivSqZeroExt ℂ ℂ =>
        Spec.map (CommRingCat.ofHom r) ≫ inc i) e
    unfold s t at eq
    rw [← Spec.map_comp, ← Spec.map_comp] at eq
    have er := congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    funext j
    rw [← recover v j, ← recover w j]
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun er (gen j))
  simpa [V] using LinearMap.finrank_le_finrank_of_injective hinj

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_490542.main := by
  refine ⟨OMA_Helpers.upper, ?_⟩
  rintro n ⟨f,hf,h⟩
  exact OMA_Helpers.lower f h
