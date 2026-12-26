import OMAReductions.R_mo_217638_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_217638_R1_H2_R1_H2_R1_H1

open MvPolynomial
open scoped Polynomial

private lemma natDegree_eq_zero_of_isUnit_poly {K : Type} [Field K] {a : K[X]} (ha : IsUnit a) :
    a.natDegree = 0 := by
  rcases isUnit_iff_exists_inv.mp ha with ⟨b, hab⟩
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact zero_ne_one hab
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact zero_ne_one hab
  have hdeg := Polynomial.natDegree_mul ha0 hb0
  rw [hab, Polynomial.natDegree_one] at hdeg
  omega

private lemma isUnit_of_natDegree_eq_zero_poly {K : Type} [Field K] {a : K[X]}
    (ha0 : a ≠ 0) (hdeg : a.natDegree = 0) : IsUnit a := by
  let c : K := a.coeff 0
  have haC : a = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : c ≠ 0 := by
    intro h0
    apply ha0
    rw [haC, h0, map_zero]
  rw [isUnit_iff_exists_inv]
  refine ⟨Polynomial.C c⁻¹, ?_⟩
  rw [haC, ← map_mul, mul_inv_cancel₀ hc0, map_one]

private lemma exists_irreducible_dvd_not_dvd_natDegree {K : Type} [Field K] (p : ℕ) :
    ∀ d : ℕ, 1 ≤ d → ¬ p ∣ d → ∀ g : K[X], g.natDegree = d →
      ∃ q : K[X], Irreducible q ∧ ¬ p ∣ q.natDegree ∧ q ∣ g := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hndiv g hgdeg
    by_cases hirr : Irreducible g
    · exact ⟨g, hirr, by rwa [hgdeg], dvd_refl g⟩
    · have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hgdeg
        omega
      have hnu : ¬ IsUnit g := fun hu => by
        have h0 := natDegree_eq_zero_of_isUnit_poly hu
        omega
      have hred : ∃ a b : K[X], g = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra h
        apply hirr
        refine ⟨hnu, ?_⟩
        intro a b hab
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · by_cases hb : IsUnit b
          · exact Or.inr hb
          · exact False.elim (h ⟨a, b, hab, ha, hb⟩)
      rcases hred with ⟨a, b, hab, hna, hnb⟩
      have ha0 : a ≠ 0 := fun h0 => hg0 (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => hg0 (by rw [hab, h0, mul_zero])
      have ha_pos : 1 ≤ a.natDegree := by
        by_contra h0
        exact hna (isUnit_of_natDegree_eq_zero_poly ha0 (by omega))
      have hb_pos : 1 ≤ b.natDegree := by
        by_contra h0
        exact hnb (isUnit_of_natDegree_eq_zero_poly hb0 (by omega))
      have hsum : d = a.natDegree + b.natDegree := by
        rw [← hgdeg, hab, Polynomial.natDegree_mul ha0 hb0]
      by_cases ha_div : p ∣ a.natDegree
      · have hb_ndiv : ¬ p ∣ b.natDegree := by
          intro hb_div
          apply hndiv
          rw [hsum]
          exact dvd_add ha_div hb_div
        rcases ih b.natDegree (by omega) hb_pos hb_ndiv b rfl with ⟨q, hqirr, hqndiv, hqdvd⟩
        exact ⟨q, hqirr, hqndiv, hab ▸ dvd_mul_of_dvd_right hqdvd a⟩
      · rcases ih a.natDegree (by omega) ha_pos ha_div a rfl with ⟨q, hqirr, hqndiv, hqdvd⟩
        exact ⟨q, hqirr, hqndiv, hab ▸ dvd_mul_of_dvd_left hqdvd b⟩

private lemma step_kill_poly {p d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (hroot : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F))
    {K : Type} [Field K] [Countable K] (F : MvPolynomial (Fin n0) K)
    (hFhom : F.IsHomogeneous d0) (hFgood : Good K F)
    (g : K[X]) (hd1 : 1 ≤ g.natDegree) (hndiv : ¬ p ∣ g.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
      (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F) := by
  rcases exists_irreducible_dvd_not_dvd_natDegree p g.natDegree hd1 hndiv g rfl with
    ⟨q, hqirr, hqndiv, ⟨h, hgh⟩⟩
  rcases hroot K F hFhom hFgood q hqirr hqndiv with ⟨L, instFL, instCL, φ, ⟨r, hr⟩, hgoodL⟩
  refine ⟨L, instFL, instCL, φ, ⟨r, ?_⟩, hgoodL⟩
  rw [hgh, Polynomial.eval₂_mul, hr, zero_mul]

private lemma countable_polynomial {K : Type} [Semiring K] [Countable K] :
    Countable K[X] := by
  refine Function.Injective.countable
    (f := fun p : K[X] =>
      (Finsupp.onFinset p.support p.coeff (fun _ h => Polynomial.mem_support_iff.mpr h) : ℕ →₀ K)) ?_
  intro a b h
  ext n
  have hn := congr_arg (fun f : ℕ →₀ K => f n) h
  simpa using hn

private structure Stage (d0 n0 : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop) : Type 1 where
  K : Type
  instField : Field K
  instCountable : Countable K
  F : MvPolynomial (Fin n0) K
  F_hom : F.IsHomogeneous d0
  F_good : Good K F

private abbrev StageHom {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s t : Stage d0 n0 Good) : Type :=
  letI : Field s.K := s.instField
  letI : Field t.K := t.instField
  s.K →+* t.K

private noncomputable def enumStage {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s : Stage d0 n0 Good) :
    letI : Field s.K := s.instField
    ℕ → (s.K)[X] :=
  letI : Field s.K := s.instField
  letI : Countable s.K := s.instCountable
  haveI : Nonempty (s.K)[X] := ⟨0⟩
  haveI : Countable (s.K)[X] := countable_polynomial
  Classical.choose (exists_surjective_nat (s.K)[X])

private lemma enumStage_surjective {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s : Stage d0 n0 Good) :
    Function.Surjective (enumStage s) := by
  letI : Field s.K := s.instField
  letI : Countable s.K := s.instCountable
  haveI : Nonempty (s.K)[X] := ⟨0⟩
  haveI : Countable (s.K)[X] := countable_polynomial
  exact Classical.choose_spec (exists_surjective_nat (s.K)[X])

private structure PrefixData (d0 n0 : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop) (m : ℕ) : Type 1 where
  top : Stage d0 n0 Good
  stage : Fin (m + 1) → Stage d0 n0 Good
  toTop : ∀ i : Fin (m + 1), StageHom (stage i) top

private def stageHomCast {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {s1 s2 t : Stage d0 n0 Good} (h : s1 = s2) (ψ : StageHom s2 t) : StageHom s1 t := by
  subst h
  exact ψ

private structure StepOut (p d0 n0 : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop)
    (m : ℕ) (P : PrefixData d0 n0 Good m) : Type 1 where
  next : Stage d0 n0 Good
  φ : StageHom P.top next
  hF :
    letI : Field P.top.K := P.top.instField
    letI : Field next.K := next.instField
    map φ P.top.F = next.F
  hkill :
    letI : Field P.top.K := P.top.instField
    letI : Field next.K := next.instField
    ∀ (hi : (Nat.unpair m).1 < m + 1),
      let si := P.stage ⟨(Nat.unpair m).1, hi⟩
      letI : Field si.K := si.instField
      let g0 := enumStage si (Nat.unpair m).2
      let g := Polynomial.map (P.toTop ⟨(Nat.unpair m).1, hi⟩) g0
      1 ≤ g.natDegree → ¬ p ∣ g.natDegree →
      ∃ r : next.K, Polynomial.eval₂ φ r g = 0

private noncomputable def nextStep {p d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (hroot : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F))
    (m : ℕ) (P : PrefixData d0 n0 Good m) : StepOut p d0 n0 Good m P := by
  letI : Field P.top.K := P.top.instField
  letI : Countable P.top.K := P.top.instCountable
  by_cases hi : (Nat.unpair m).1 < m + 1
  · let si := P.stage ⟨(Nat.unpair m).1, hi⟩
    letI : Field si.K := si.instField
    let g0 := enumStage si (Nat.unpair m).2
    let g := Polynomial.map (P.toTop ⟨(Nat.unpair m).1, hi⟩) g0
    by_cases hcond : 1 ≤ g.natDegree ∧ ¬ p ∣ g.natDegree
    · have hex := step_kill_poly hroot P.top.F P.top.F_hom P.top.F_good g hcond.1 hcond.2
      let L := Classical.choose hex
      have hex1 := Classical.choose_spec hex
      let instFL := Classical.choose hex1
      have hex2 := Classical.choose_spec hex1
      let instCL := Classical.choose hex2
      have hex3 := Classical.choose_spec hex2
      let φ := Classical.choose hex3
      have hspec := Classical.choose_spec hex3
      letI : Field L := instFL
      letI : Countable L := instCL
      let nxt : Stage d0 n0 Good :=
        ⟨L, instFL, instCL, map φ P.top.F, P.top.F_hom.map φ, hspec.2⟩
      exact
        { next := nxt
          φ := φ
          hF := rfl
          hkill := fun hi' _ _ => hspec.1 }
    · exact
        { next := P.top
          φ := RingHom.id P.top.K
          hF := MvPolynomial.map_id _
          hkill := fun hi' h1 h2 => False.elim (hcond ⟨h1, h2⟩) }
  · exact
      { next := P.top
        φ := RingHom.id P.top.K
        hF := MvPolynomial.map_id _
        hkill := fun hi' _ _ => False.elim (hi hi') }

private def extendPrefix {p d0 n0 m : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (P : PrefixData d0 n0 Good m) (out : StepOut p d0 n0 Good m P) :
    PrefixData d0 n0 Good (m + 1) :=
  let st : Fin (m + 2) → Stage d0 n0 Good :=
    fun i => if h : i.1 < m + 1 then P.stage ⟨i.1, h⟩ else out.next
  { top := out.next
    stage := st
    toTop := fun i =>
      if h : i.1 < m + 1 then
        letI : Field (P.stage ⟨i.1, h⟩).K := (P.stage ⟨i.1, h⟩).instField
        letI : Field P.top.K := P.top.instField
        letI : Field out.next.K := out.next.instField
        stageHomCast (dif_pos h : st i = P.stage ⟨i.1, h⟩) (out.φ.comp (P.toTop ⟨i.1, h⟩))
      else
        letI : Field out.next.K := out.next.instField
        stageHomCast (dif_neg h : st i = out.next) (RingHom.id out.next.K) }

private noncomputable def buildPrefix {p d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hroot : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) :
    ∀ m : ℕ, PrefixData d0 n0 Good m
  | 0 =>
    letI : Field s0.K := s0.instField
    { top := s0
      stage := fun _ => s0
      toTop := fun _ => RingHom.id s0.K }
  | m + 1 =>
    extendPrefix (buildPrefix s0 hroot m) (nextStep hroot m (buildPrefix s0 hroot m))

private noncomputable def trans {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) : ∀ (i j : ℕ), i ≤ j → G i →+* G j
  | i, 0, h => by
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi
    exact RingHom.id (G 0)
  | i, j + 1, h =>
    if heq : i = j + 1 then by
      subst heq
      exact RingHom.id (G (j + 1))
    else
      (stepHom j).comp (trans stepHom i j (by omega))

private lemma trans_refl {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) (i : ℕ) :
    trans stepHom i i le_rfl = RingHom.id (G i) := by
  cases i with
  | zero => rfl
  | succ j => simp [trans]

private lemma trans_succ {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) (i j : ℕ) (h : i ≤ j) :
    trans stepHom i (j + 1) (Nat.le_succ_of_le h) =
      (stepHom j).comp (trans stepHom i j h) := by
  have hne : i ≠ j + 1 := by omega
  simp [trans, hne]

private lemma trans_comp {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) :
    ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k),
      (trans stepHom j k hjk).comp (trans stepHom i j hij) =
        trans stepHom i k (le_trans hij hjk) := by
  intro i j k
  induction k with
  | zero =>
    intro hij hjk
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (le_trans hij hjk)
    subst hi; subst hj
    simp [trans_refl]
  | succ k ih =>
    intro hij hjk
    by_cases heq : j = k + 1
    · subst heq
      rw [trans_refl, RingHom.id_comp]
    · have hjk' : j ≤ k := by omega
      have hik' : i ≤ k := le_trans hij hjk'
      rw [trans_succ stepHom j k hjk', trans_succ stepHom i k hik', RingHom.comp_assoc,
        ih hij hjk']

private lemma buildPrefix_stage_eq {p d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hroot : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) :
    ∀ (m i : ℕ) (hi : i ≤ m),
      (buildPrefix s0 hroot m).stage ⟨i, Nat.lt_succ_of_le hi⟩ =
        (buildPrefix s0 hroot i).top := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rfl
  | succ m ih =>
    intro i hi
    by_cases hlt : i < m + 1
    · change (if h : i < m + 1 then (buildPrefix s0 hroot m).stage ⟨i, h⟩ else _) = _
      rw [dif_pos hlt]
      exact ih i (Nat.lt_succ_iff.mp hlt)
    · have heq : i = m + 1 := by omega
      subst heq
      change (if h : m + 1 < m + 1 then _ else (buildPrefix s0 hroot (m + 1)).top) = _
      rw [dif_neg (lt_irrefl _)]

private lemma extendPrefix_toTop_lt {p d0 n0 m : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (P : PrefixData d0 n0 Good m) (out : StepOut p d0 n0 Good m P)
    (i : Fin (m + 2)) (h : i.1 < m + 1) :
    (extendPrefix P out).toTop i =
      letI : Field (P.stage ⟨i.1, h⟩).K := (P.stage ⟨i.1, h⟩).instField
      letI : Field P.top.K := P.top.instField
      letI : Field out.next.K := out.next.instField
      stageHomCast (dif_pos h : (extendPrefix P out).stage i = P.stage ⟨i.1, h⟩)
        (out.φ.comp (P.toTop ⟨i.1, h⟩)) :=
  dif_pos h

private lemma extendPrefix_toTop_neg {p d0 n0 m : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (P : PrefixData d0 n0 Good m) (out : StepOut p d0 n0 Good m P)
    (i : Fin (m + 2)) (h : ¬ i.1 < m + 1) :
    (extendPrefix P out).toTop i =
      letI : Field out.next.K := out.next.instField
      stageHomCast (dif_neg h : (extendPrefix P out).stage i = out.next)
        (RingHom.id out.next.K) :=
  dif_neg h

private lemma buildPrefix_toTop_eq {p d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hroot : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) :
    let P := buildPrefix s0 hroot
    let G : ℕ → Type := fun k => (P k).top.K
    letI : ∀ k, Field (G k) := fun k => (P k).top.instField
    let stepHom : ∀ k, G k →+* G (k + 1) := fun k => (nextStep hroot k (P k)).φ
    ∀ (m i : ℕ) (hi : i ≤ m),
      stageHomCast (buildPrefix_stage_eq s0 hroot m i hi).symm
        ((P m).toTop ⟨i, Nat.lt_succ_of_le hi⟩) = trans stepHom i m hi := by
  intro P G stepHom m
  let : ∀ k, Field (G k) := fun k => (P k).top.instField
  induction m with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rw [trans_refl stepHom 0]
    rfl
  | succ m ih =>
    intro i hi
    by_cases hlt : i < m + 1
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rw [trans_succ stepHom i m him, ← ih i him]
      have hcast : ∀ {s1 s2 s3 t : Stage d0 n0 Good} (h12 : s1 = s2) (h23 : s2 = s3)
          (ψ : StageHom s3 t),
          stageHomCast h12 (stageHomCast h23 ψ) = stageHomCast (h12.trans h23) ψ := by
        intro s1 s2 s3 t h12 h23 ψ
        subst h12; subst h23; rfl
      have hcomp : ∀ {s1 s2 t1 t2 : Stage d0 n0 Good} (h12 : s1 = s2)
          (ψ1 : StageHom s2 t1) (ψ2 : StageHom t1 t2),
          letI : Field s1.K := s1.instField
          letI : Field s2.K := s2.instField
          letI : Field t1.K := t1.instField
          letI : Field t2.K := t2.instField
          ψ2.comp (stageHomCast h12 ψ1) = stageHomCast h12 (ψ2.comp ψ1) := by
        intro s1 s2 t1 t2 h12 ψ1 ψ2
        subst h12; rfl
      rw [show (P (m + 1)).toTop ⟨i, Nat.lt_succ_of_le hi⟩ =
        (extendPrefix (P m) (nextStep hroot m (P m))).toTop ⟨i, Nat.lt_succ_of_le hi⟩ from rfl]
      rw [extendPrefix_toTop_lt (P m) (nextStep hroot m (P m)) ⟨i, Nat.lt_succ_of_le hi⟩ hlt]
      exact (hcast _ _ _).trans (hcomp _ _ _).symm
    · have heq : i = m + 1 := by omega
      subst heq
      rw [trans_refl stepHom (m + 1)]
      have hcast : ∀ {s1 s2 s3 t : Stage d0 n0 Good} (h12 : s1 = s2) (h23 : s2 = s3)
          (ψ : StageHom s3 t),
          stageHomCast h12 (stageHomCast h23 ψ) = stageHomCast (h12.trans h23) ψ := by
        intro s1 s2 s3 t h12 h23 ψ
        subst h12; subst h23; rfl
      rw [show (P (m + 1)).toTop ⟨m + 1, Nat.lt_succ_of_le hi⟩ =
        (extendPrefix (P m) (nextStep hroot m (P m))).toTop ⟨m + 1, Nat.lt_succ_of_le hi⟩ from rfl]
      rw [extendPrefix_toTop_neg (P m) (nextStep hroot m (P m)) ⟨m + 1, Nat.lt_succ_of_le hi⟩
        (lt_irrefl _)]
      exact hcast _ _ _

private lemma directLimit_lift_finset {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1))
    [DirectedSystem G (fun i j h => trans stepHom i j h)]
    {α : Type*} [DecidableEq α] (s : Finset α)
    (u : α → Ring.DirectLimit G (fun i j h => trans stepHom i j h)) :
    ∃ (m : ℕ) (v : α → G m),
      ∀ a ∈ s, Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) m (v a) = u a := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, fun _ ha => absurd ha (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases ih with ⟨m1, v1, hv1⟩
    have hmem : ∃ (i : ℕ) (x : G i),
        Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) i x = u a :=
      Ring.DirectLimit.induction_on (u a) (fun i x => ⟨i, x, rfl⟩)
    rcases hmem with ⟨m2, x2, hx2⟩
    let m := max m1 m2
    have hm1 : m1 ≤ m := le_max_left m1 m2
    have hm2 : m2 ≤ m := le_max_right m1 m2
    refine ⟨m, fun b => if b = a then trans stepHom m2 m hm2 x2 else trans stepHom m1 m hm1 (v1 b),
      ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · simp only [↓reduceIte]
      rw [Ring.DirectLimit.of_f, hx2]
    · have hba : b ≠ a := fun h => ha (h ▸ hbs)
      simp only [hba, ↓reduceIte]
      rw [Ring.DirectLimit.of_f, hv1 b hbs]

private lemma map_stageHomCast_enum {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {s1 s2 t : Stage d0 n0 Good} (h : s1 = s2) (ψ : StageHom s2 t) (j : ℕ) :
    letI : Field s1.K := s1.instField
    letI : Field s2.K := s2.instField
    letI : Field t.K := t.instField
    Polynomial.map (stageHomCast h ψ) (enumStage s1 j) = Polynomial.map ψ (enumStage s2 j) := by
  subst h
  rfl

private lemma step_poly_congr {d0 n0 m : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (P : PrefixData d0 n0 Good m) {i1 i2 j1 j2 : ℕ}
    (hi1 : i1 < m + 1) (hi2 : i2 < m + 1) (hi : i1 = i2) (hj : j1 = j2) :
    letI : Field P.top.K := P.top.instField
    letI : Field (P.stage ⟨i1, hi1⟩).K := (P.stage ⟨i1, hi1⟩).instField
    letI : Field (P.stage ⟨i2, hi2⟩).K := (P.stage ⟨i2, hi2⟩).instField
    Polynomial.map (P.toTop ⟨i1, hi1⟩) (enumStage (P.stage ⟨i1, hi1⟩) j1) =
      Polynomial.map (P.toTop ⟨i2, hi2⟩) (enumStage (P.stage ⟨i2, hi2⟩) j2) := by
  subst hi
  subst hj
  rfl

end OMA.P_mo_217638_R1_H2_R1_H2_R1_H1

open OMA.P_mo_217638_R1_H2_R1_H2_R1_H1
open MvPolynomial
open scoped Polynomial

theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1_H2_R1.H1 := by
  intro p d0 n0 Good hroot hchain K0 instFK0 instCK0 F0 hF0hom hF0good
  let s0 : Stage d0 n0 Good := ⟨K0, instFK0, instCK0, F0, hF0hom, hF0good⟩
  let P := buildPrefix s0 hroot
  let G : ℕ → Type := fun m => (P m).top.K
  let : ∀ m, Field (G m) := fun m => (P m).top.instField
  let : ∀ m, Countable (G m) := fun m => (P m).top.instCountable
  let stepHom : ∀ m, G m →+* G (m + 1) := fun m => (nextStep hroot m (P m)).φ
  have hstepF : ∀ m, map (stepHom m) (P m).top.F = (P (m + 1)).top.F :=
    fun m => (nextStep hroot m (P m)).hF
  let : DirectedSystem G (fun i j h => trans stepHom i j h) :=
    { map_self := fun i x => by simp [trans_refl]
      map_map := fun k j i hij hjk x => by
        simpa [RingHom.comp_apply] using
          congr_arg (fun φ : G i →+* G k => φ x) (trans_comp stepHom i j k hij hjk) }
  let Kinf : Type := Ring.DirectLimit G (fun i j h => trans stepHom i j h)
  let : Field Kinf := Field.DirectLimit.field G (trans stepHom)
  let of : ∀ m, G m →+* Kinf := fun m => Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) m
  have hsurj : Function.Surjective (fun x : Σ m : ℕ, G m => of x.1 x.2) := by
    intro y
    exact Ring.DirectLimit.induction_on y (fun m x => ⟨⟨m, x⟩, rfl⟩)
  let instCKinf : Countable Kinf := hsurj.countable
  have hcompat : ∀ m, (of (m + 1)).comp (stepHom m) = of m := by
    intro m
    ext x
    have htr : trans stepHom m (m + 1) (Nat.le_succ m) x = stepHom m x := by
      rw [trans_succ stepHom m m le_rfl, trans_refl, RingHom.comp_id]
    calc
      (of (m + 1)).comp (stepHom m) x = of (m + 1) (trans stepHom m (m + 1) (Nat.le_succ m) x) := by
        rw [RingHom.comp_apply, htr]
      _ = of m x := Ring.DirectLimit.of_f (Nat.le_succ m) x
  have hgood_inf : Good Kinf (map (of 0) F0) :=
    hchain Kinf G stepHom of hcompat
      (fun x => Ring.DirectLimit.induction_on x (fun m y => ⟨m, y, rfl⟩))
      (fun m => (P m).top.F) hF0hom hstepF (fun m => (P m).top.F_good)
  refine ⟨Kinf, inferInstance, instCKinf, of 0, ?_, hgood_inf⟩
  intro g hg1 hgndiv
  rcases directLimit_lift_finset stepHom g.support (fun k => g.coeff k) with ⟨i, v, hv⟩
  let g0 : (G i)[X] := ∑ k ∈ g.support, Polynomial.monomial k (v k)
  have hg_map : Polynomial.map (of i) g0 = g := by
    dsimp [g0]
    rw [Polynomial.map_sum]
    have hterm : ∀ k ∈ g.support,
        Polynomial.map (of i) (Polynomial.monomial k (v k)) =
          Polynomial.monomial k (g.coeff k) := by
      intro k hk
      rw [Polynomial.map_monomial, hv k hk]
    rw [Finset.sum_congr rfl hterm]
    exact g.as_sum_support.symm
  rcases enumStage_surjective (P i).top g0 with ⟨j, hj⟩
  let m : ℕ := Nat.pair i j
  have hunpair : Nat.unpair m = (i, j) := Nat.unpair_pair i j
  have him : i ≤ m := by
    have h1 := Nat.left_le_pair i j
    exact h1
  have hi_lt : (Nat.unpair m).1 < m + 1 := by
    rw [hunpair]
    omega
  have hstage_eq : (P m).stage ⟨i, Nat.lt_succ_of_le him⟩ = (P i).top :=
    buildPrefix_stage_eq s0 hroot m i him
  have htoTop_eq := buildPrefix_toTop_eq s0 hroot m i him
  let gm : (G m)[X] := Polynomial.map (trans stepHom i m him) g0
  have hgm_eq :
      letI : Field ((P m).stage ⟨(Nat.unpair m).1, hi_lt⟩).K :=
        ((P m).stage ⟨(Nat.unpair m).1, hi_lt⟩).instField
      Polynomial.map ((P m).toTop ⟨(Nat.unpair m).1, hi_lt⟩)
        (enumStage ((P m).stage ⟨(Nat.unpair m).1, hi_lt⟩) (Nat.unpair m).2) = gm := by
    have h1 : Polynomial.map (trans stepHom i m him) (enumStage (P i).top j) =
        letI : Field ((P m).stage ⟨i, Nat.lt_succ_of_le him⟩).K :=
          ((P m).stage ⟨i, Nat.lt_succ_of_le him⟩).instField
        Polynomial.map ((P m).toTop ⟨i, Nat.lt_succ_of_le him⟩)
          (enumStage ((P m).stage ⟨i, Nat.lt_succ_of_le him⟩) j) := by
      rw [← htoTop_eq]
      exact map_stageHomCast_enum hstage_eq.symm ((P m).toTop ⟨i, Nat.lt_succ_of_le him⟩) j
    have hpair1 : (Nat.unpair m).1 = i := congr_arg Prod.fst hunpair
    have hpair2 : (Nat.unpair m).2 = j := congr_arg Prod.snd hunpair
    dsimp [gm]
    rw [← hj]
    exact (step_poly_congr (P m) hi_lt (Nat.lt_succ_of_le him) hpair1 hpair2).trans h1.symm
  have hgm_deg : gm.natDegree = g.natDegree := by
    have h1 : gm.natDegree = g0.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (trans stepHom i m him).injective g0
    have h2 : g.natDegree = g0.natDegree := by
      rw [← hg_map]
      exact Polynomial.natDegree_map_eq_of_injective (of i).injective g0
    omega
  have hroot_m : ∃ r : G (m + 1), Polynomial.eval₂ (stepHom m) r gm = 0 := by
    have hk := (nextStep hroot m (P m)).hkill hi_lt
    dsimp only at hk
    rw [hgm_eq, hgm_deg] at hk
    exact hk hg1 hgndiv
  rcases hroot_m with ⟨r, hr⟩
  refine ⟨of (m + 1) r, ?_⟩
  have hof_comp : (of (m + 1)).comp ((stepHom m).comp (trans stepHom i m him)) = of i := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply (stepHom m),
      ← trans_succ stepHom i m him]
    exact Ring.DirectLimit.of_f (Nat.le_succ_of_le him) x
  rw [← hg_map, Polynomial.eval_map, ← hof_comp]
  rw [← Polynomial.hom_eval₂ g0 ((stepHom m).comp (trans stepHom i m him)) (of (m + 1)) r]
  rw [← Polynomial.eval₂_map (trans stepHom i m him) (stepHom m) r]
  change of (m + 1) (Polynomial.eval₂ (stepHom m) r gm) = 0
  rw [hr, map_zero]
