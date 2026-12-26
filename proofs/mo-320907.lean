import OMAStatements.S_mo_320907
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.LinearAlgebra.Matrix.Transvection

namespace OMA.P_mo_320907
open Bundle Filter InnerProductSpace OMA.S_mo_320907
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section
abbrev DC := @DoubleCover
abbrev CM := @CoverMap
abbrev TH := @TwistedCohomology
abbrev SH := @SingularCohomology
abbrev TK := @TwistedCochain
abbrev SK := @SingularCochain
abbrev SD := @StdSimplex
abbrev HB := RealHilbert
abbrev xF := @simplexFace
abbrev tD := @twistedCoboundary
abbrev sD := @singularCoboundary
abbrev cO := @chartTangentOrient
abbrev tO := @tangentOrientCover
abbrev tF := @tangentOrientFlip
abbrev tS := @tangentFrameSetoid
abbrev bO := @boOrientCover
abbrev bT := @boTautologicalSubspace
abbrev bE := @boSetoid
abbrev sE := @bsoSetoid
abbrev I2 := @IsTwoSheetedCover
abbrev TO := @TangentOrientation
abbrev TC := @TangentClassifyingMap
abbrev IC := @IsTwistedCup
abbrev IB := @IsBockstein
abbrev ID := @IsBDetCoverMap
abbrev eF := @euclideanFlip
abbrev pM := @twoPowMulMap
abbrev pH := @twoPowSubOneHom
abbrev csv := @continuous_subtype_val
abbrev cCt := @continuous_const
abbrev cF1 := @continuous_fst
abbrev cS2 := @continuous_snd
abbrev cSC {α : Type*} {s t : Set α} (h : s ⊆ t) : tᶜ ⊆ sᶜ := Set.compl_subset_compl.2 h
abbrev sUL {α : Type*} {s t : Set α} : s ⊆ s ∪ t := Set.subset_union_left
abbrev sUR {α : Type*} {s t : Set α} : t ⊆ s ∪ t := Set.subset_union_right
abbrev sIL {α : Type*} {s t : Set α} : s ∩ t ⊆ s := Set.inter_subset_left
abbrev sIR {α : Type*} {s t : Set α} : s ∩ t ⊆ t := Set.inter_subset_right
abbrev sRf {α : Type*} {s : Set α} : s ⊆ s := Set.Subset.rfl
abbrev eSb {α : Type*} (s : Set α) : ∅ ⊆ s := Set.empty_subset s
abbrev uSb {α : Type*} {s t u : Set α} := @Set.union_subset α s t u
abbrev EucS (d : ℕ) := EuclideanSpace ℝ (Fin d)
def sV {k : ℕ} (i : Fin (k + 1)) : StdSimplex k := ⟨fun j => if j = i then (1 : ℝ) else 0, ⟨fun j => by dsimp; split_ifs <;> norm_num, by simp⟩⟩
lemma sFv {k : ℕ} (i : Fin (k + 2)) (t : SD k) (r : Fin (k + 2)) :
  xF i t r = if hr1 : r.1 < i.1 then t ⟨r.1, by omega⟩
   else if r.1 = i.1 then 0
   else t ⟨r.1 - 1, by omega⟩ := by
 change i.insertNth (α := fun _ => ℝ) (0 : ℝ) t.1 r = _
 refine Fin.succAboveCases i ?_ ?_ r
 ·rw [Fin.insertNth_apply_same, dif_neg (lt_irrefl _), if_pos rfl]
 ·intro j
  rw [Fin.insertNth_apply_succAbove]
  by_cases hji : j.castSucc < i
  ·have hj : (i.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt i j hji]; rfl
   have hlt : (i.succAbove j).1 < i.1 := by rw [hj]; exact hji
   rw [dif_pos hlt]; exact congrArg t.1 (Fin.ext hj.symm)
  ·have hj : (i.succAbove j).1 = j.1 + 1 := by
    rw [Fin.succAbove_of_le_castSucc i j (not_lt.1 hji)]; rfl
   have hij : i.1 ≤ j.1 := not_lt.1 hji
   rw [dif_neg (by omega), if_neg (by omega)]; exact congrArg t.1 (Fin.ext (by dsimp; omega))
lemma sFO {d : ℕ} (hd : 1 ≤ d) (t : SD 1) (r : Fin (d + 1)) :
  simplexFrontOne hd t r = if r.1 = 0 then t 0 else if r.1 = 1 then t 1 else 0 := rfl
lemma sBS {d : ℕ} (hd : 1 ≤ d) (t : SD (d - 1)) (r : Fin (d + 1)) :
  simplexBackSubOne hd t r = if hr : r.1 = 0 then 0 else t ⟨r.1 - 1, by omega⟩ := rfl
lemma sVv {k : ℕ} (i j : Fin (k + 1)) :
  sV i j = if j = i then (1 : ℝ) else 0 := rfl
lemma sF0 {k : ℕ} (i : Fin (k + 2)) (a : Fin (k + 1)) :
  xF i (sV a) = sV (i.succAbove a) := by
 ext r
 simp only [sFv, sVv, Fin.ext_iff]
 by_cases hai : a.castSucc < i
 ·have hval : (i.succAbove a).1 = a.1 := by
   rw [Fin.succAbove_of_castSucc_lt i a hai]; rfl
  have hai' : a.1 < i.1 := hai
  rw [hval]
  by_cases h1 : r.1 < i.1
  ·rw [dif_pos h1]
  ·rw [dif_neg h1]; split_ifs <;> first | rfl | omega
 ·have hval : (i.succAbove a).1 = a.1 + 1 := by
   rw [Fin.succAbove_of_le_castSucc i a (not_lt.1 hai)]; rfl
  have hai' : i.1 ≤ a.1 := not_lt.1 hai
  rw [hval]
  by_cases h1 : r.1 < i.1
  ·rw [dif_pos h1]; split_ifs <;> first | rfl | omega
  ·rw [dif_neg h1]
   by_cases h2 : r.1 = i.1
   ·rw [if_pos h2, if_neg (by omega)]
   ·rw [if_neg h2]; split_ifs <;> first | rfl | omega
lemma sFc {k : ℕ} (i j : Fin (k + 2)) (hij : i ≤ j) : (xF j.succ).comp (xF i) = (xF i.castSucc).comp (xF j) := by
 have hij' : i.1 ≤ j.1 := hij
 ext t r
 simp only [ContinuousMap.comp_apply, sFv, Fin.val_succ, Fin.val_castSucc]
 split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | omega
lemma rc {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] (k : ℕ) (c : C(SD k, E) → A) (σ : C(SD (k + 2), E)) : (∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c ((σ.comp (xF j)).comp (xF i))) = 0 := by
 simp_rw [Finset.smul_sum, smul_smul, ← pow_add, ContinuousMap.comp_assoc]
 let F : Fin (k + 3) × Fin (k + 2) → A := fun p =>
  (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • c (σ.comp ((xF p.1).comp (xF p.2)))
 rw [← Finset.sum_product']
 change ∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))), F p = 0
 let S₁ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter fun p => p.1.1 ≤ p.2.1
 let S₂ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter fun p => ¬ p.1.1 ≤ p.2.1
 rw [← Finset.filter_union_filter_not_eq (fun p : Fin (k + 3) × Fin (k + 2) => p.1.1 ≤ p.2.1) Finset.univ, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
 let sw : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
  if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, lt_of_le_of_lt h p.2.2⟩)
  else (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
 have hbij : ∑ p ∈ S₁, F p = ∑ q ∈ S₂, -F q := by
  refine Finset.sum_nbij' sw sw ?_ ?_ ?_ ?_ ?_
  ·intro p hp
   have h : p.1.1 ≤ p.2.1 := (Finset.mem_filter.1 hp).2
   simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, sw, dif_pos h, Fin.val_succ]
   omega
  ·intro q hq
   have h : ¬ q.1.1 ≤ q.2.1 := (Finset.mem_filter.1 hq).2
   simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, sw, dif_neg h, Fin.val_castSucc]
   omega
  ·intro p hp
   have h : p.1.1 ≤ p.2.1 := (Finset.mem_filter.1 hp).2
   have h2 : ¬ p.2.1 + 1 ≤ p.1.1 := by omega
   simp only [sw, dif_pos h, Fin.val_succ, dif_neg h2]
   ext <;> simp
  ·intro q hq
   have h : ¬ q.1.1 ≤ q.2.1 := (Finset.mem_filter.1 hq).2
   have h2 : q.2.1 ≤ q.1.1 - 1 := by omega
   simp only [sw, dif_neg h, Fin.val_castSucc, dif_pos h2]
   refine Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp))
  ·intro p hp
   have h : p.1.1 ≤ p.2.1 := (Finset.mem_filter.1 hp).2
   let i : Fin (k + 2) := ⟨p.1.1, lt_of_le_of_lt h p.2.2⟩
   have hp1 : p.1 = i.castSucc := Fin.ext rfl
   simp only [sw, dif_pos h, F]
   have hface : (xF p.2.succ).comp (xF i) = (xF p.1).comp (xF p.2) := by
    rw [hp1]; exact sFc i p.2 h
   rw [hface]
   have hexp : (p.2.succ : ℕ) + (i : ℕ) = (p.1.1 + p.2.1) + 1 := by
    simp [i, Fin.val_succ]; omega
   rw [hexp, pow_succ]
   have hsign : (-1 : ℤ) ^ (p.1.1 + p.2.1) = -((-1 : ℤ) ^ (p.1.1 + p.2.1) * -1) := by ring
   rw [← neg_smul]; congr 1
 change ∑ p ∈ S₁, F p + ∑ q ∈ S₂, F q = 0
 rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
lemma sCc (X : Type*) [TopologicalSpace X] (k : ℕ) (A : Type*) [AddCommGroup A] (c : SK X k A) : sD X (k + 1) A (sD X k A c) = 0 := funext fun σ => rc k c σ
lemma tCc {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(TK P k A)) : tD P (k + 1) A (tD P k A c) = 0 := Subtype.ext (funext fun σ => rc k c.1 σ)
lemma sCe {X : Type*} [TopologicalSpace X] {k : ℕ} {A : Type*} [AddCommGroup A] (u : ↥(SingularCocycle X k A)) : singularClass u = 0 ↔ u.1 ∈ SingularCoboundary X k A := QuotientAddGroup.eq_zero_iff u
lemma tCe {X : Type} [TopologicalSpace X] {P : DC X} {k : ℕ} {A : Type*} [AddCommGroup A] (u : ↥(TwistedCocycle P k A)) : twistedClass u = 0 ↔ u.1 ∈ TwistedCoboundary P k A := QuotientAddGroup.eq_zero_iff u
lemma sCs {X : Type*} [TopologicalSpace X] {k : ℕ} {A : Type*} [AddCommGroup A] :
  Function.Surjective (singularClass (X := X) (k := k) (A := A)) :=
 QuotientAddGroup.mk'_surjective _
lemma tCs {X : Type} [TopologicalSpace X] {P : DC X} {k : ℕ} {A : Type*} [AddCommGroup A] :
  Function.Surjective (twistedClass (P := P) (k := k) (A := A)) :=
 QuotientAddGroup.mk'_surjective _
lemma bI (n r : ℕ) :
  bocksteinInc n (r : ZMod 2) = ((r * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
 unfold bocksteinInc
 dsimp only
 have hr : (r : ZMod 2) = ((r : ℤ) : ZMod 2) := (Int.cast_natCast r).symm
 rw [hr, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
lemma bIi (n : ℕ) : Function.Injective (bocksteinInc n) := by
 intro a b hab
 rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, bI, bI] at hab
 have ha : a.val * 2 ^ n < 2 ^ (n + 1) := by
  have := ZMod.val_lt a; rw [Nat.pow_succ']; nlinarith [Nat.one_le_two_pow (n := n)]
 have hb : b.val * 2 ^ n < 2 ^ (n + 1) := by
  have := ZMod.val_lt b; rw [Nat.pow_succ']; nlinarith [Nat.one_le_two_pow (n := n)]
 have hv := congrArg ZMod.val hab
 rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
 exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right (by positivity) hv)
lemma bP (n m : ℕ) :
  bocksteinProj n (m : ZMod (2 ^ (n + 1))) = (m : ZMod (2 ^ n)) := by
 simp [bocksteinProj]
lemma be (n : ℕ) (z : ZMod (2 ^ (n + 1))) (hz : bocksteinProj n z = 0) :
  bocksteinInc n ((z.val / 2 ^ n : ℕ) : ZMod 2) = z := by
 have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
 rw [← ZMod.natCast_zmod_val z, bP] at hz
 have hdvd : 2 ^ n ∣ z.val := (ZMod.natCast_eq_zero_iff z.val (2 ^ n)).1 hz
 rw [bI, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
lemma bIn (n : ℕ) (a : ZMod 2) :
  -bocksteinInc n a = bocksteinInc n a := by
 rw [neg_eq_iff_add_eq_zero, ← map_add]
 have h2 : a + a = 0 := by fin_cases a <;> rfl
 rw [h2, map_zero]
lemma tP {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
  pH hn (r : ZMod 2) = ((r * 2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
 unfold pH twoPowSubOneHom
 have hr : (r : ZMod 2) = ((r : ℤ) : ZMod 2) := (Int.cast_natCast r).symm
 rw [hr, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
lemma tP0 {n : ℕ} (hn : 1 ≤ n) :
  Function.Injective (pH hn) := by
 have : NeZero (2 ^ n) := ⟨by positivity⟩
 have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.pow_succ']
 intro a b hab
 have ha : a.val * 2 ^ (n - 1) < 2 ^ n := by
  have := ZMod.val_lt a; nlinarith [Nat.one_le_two_pow (n := n - 1)]
 have hb : b.val * 2 ^ (n - 1) < 2 ^ n := by
  have := ZMod.val_lt b; nlinarith [Nat.one_le_two_pow (n := n - 1)]
 rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, tP, tP] at hab
 have hv := congrArg ZMod.val hab
 rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
 exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right (by positivity) hv)
def mTH (n : ℕ) : ZMod (2 ^ n) →+ ZMod (2 ^ (n + 1)) := ZMod.lift (2 ^ n) ⟨zmultiplesHom (ZMod (2 ^ (n + 1))) ((2 : ℕ) : ZMod (2 ^ (n + 1))), by
   rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← Nat.pow_succ', ZMod.natCast_self]⟩
lemma mT0 (n r : ℕ) :
  mTH n (r : ZMod (2 ^ n)) = ((2 * r : ℕ) : ZMod (2 ^ (n + 1))) := by
 unfold mTH
 have hr : (r : ZMod (2 ^ n)) = ((r : ℤ) : ZMod (2 ^ n)) := (Int.cast_natCast r).symm
 rw [hr, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]
lemma mT3 (n : ℕ) : Function.Injective (mTH n) := by
 have : NeZero (2 ^ n) := ⟨by positivity⟩
 have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
 intro a b hab
 have ha : 2 * a.val < 2 ^ (n + 1) := by have := ZMod.val_lt a; rw [Nat.pow_succ']; omega
 have hb : 2 * b.val < 2 ^ (n + 1) := by have := ZMod.val_lt b; rw [Nat.pow_succ']; omega
 rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, mT0, mT0] at hab
 have hv := congrArg ZMod.val hab
 rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
 exact ZMod.val_injective (2 ^ n) (by omega)
lemma mT1 (n : ℕ) (a : ZMod (2 ^ (n + 1))) :
  mTH n (bocksteinProj n a) = (2 : ℤ) • a := by
 have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
 rw [← ZMod.natCast_zmod_val a, bP, mT0]
 change ((2 * a.val : ℕ) : ZMod (2 ^ (n + 1))) = ((2 : ℕ) : ℤ) • ((a.val : ℕ) : ZMod (2 ^ (n + 1)))
 rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
lemma mT2 {n : ℕ} (hn : 1 ≤ n) (a : ZMod 2) :
  mTH n (pH hn a) = bocksteinInc n a := by
 obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
 rw [← ZMod.natCast_zmod_val a, tP hn, mT0, bI]
 congr 1
 simp only [Nat.add_sub_cancel, Nat.pow_succ']
 ring
lemma eU0 (X : Type*) [TopologicalSpace X] (n : ℕ) {k m : ℕ} (h : k + 1 = m) (x : SH X k (ZMod (2 ^ n))) :
  ∃! y : SH X m (ZMod 2), IB X n h x y := by
 subst h
 have : NeZero (2 ^ n) := ⟨by positivity⟩
 have hcastId : ∀ (b : SK X (k + 1) (ZMod 2)) (σ : C(SD (k + 1), X)), b (σ.comp ⟨Equiv.cast (congrArg SD (rfl : k + 1 = k + 1)), continuous_id⟩) = b σ := fun _ _ => rfl
 obtain ⟨u, rfl⟩ := sCs x
 let uLift : SK X k (ZMod (2 ^ (n + 1))) := fun σ => ((u.1 σ).val : ZMod _)
 have huLift : ∀ σ, bocksteinProj n (uLift σ) = u.1 σ := fun σ => by
  rw [bP, ZMod.natCast_zmod_val]
 let bFun : SK X (k + 1) (ZMod 2) := fun σ =>
  (((sD X k (ZMod (2 ^ (n + 1))) uLift σ).val / 2 ^ n : ℕ) : ZMod 2)
 have hbEq : ∀ σ, sD X k (ZMod (2 ^ (n + 1))) uLift σ = bocksteinInc n (bFun σ) := fun σ => by
  symm
  apply be
  change bocksteinProj n (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • uLift (σ.comp (xF i))) = 0
  rw [map_sum]; simp_rw [map_zsmul, huLift]
  exact congrFun u.2 σ
 have hbCoc : bFun ∈ SingularCocycle X (k + 1) (ZMod 2) := by
  ext σ
  apply bIi n
  change bocksteinInc n (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • bFun (σ.comp (xF i))) = bocksteinInc n 0
  rw [map_zero, map_sum]; simp_rw [map_zsmul, ← hbEq]
  exact congrFun (sCc X k (ZMod (2 ^ (n + 1))) uLift) σ
 let b : ↥(SingularCocycle X (k + 1) (ZMod 2)) := ⟨bFun, hbCoc⟩
 refine ⟨singularClass b, ⟨u, uLift, b, rfl, rfl, huLift, fun σ => by rw [hcastId b.1 σ]; exact hbEq σ⟩, ?_⟩
 rintro y' ⟨u', uLift', b', hu', rfl, huLift', hbEq'⟩
 have hbEq'' : ∀ σ, sD X k (ZMod (2 ^ (n + 1))) uLift' σ = bocksteinInc n (b'.1 σ) := fun σ => by rw [← hcastId b'.1 σ]; exact hbEq' σ
 have hdiff : u'.1 - u.1 ∈ SingularCoboundary X k (ZMod (2 ^ n)) := by
  refine (sCe (u' - u)).1 ?_
  rw [map_sub, hu', sub_self]
 suffices hcb : b'.1 - b.1 ∈ SingularCoboundary X (k + 1) (ZMod 2) by
  have hz : singularClass (b' - b) = 0 := (sCe (b' - b)).2 hcb
  exact sub_eq_zero.1 ((map_sub singularClass b' b).symm.trans hz)
 cases k with
 | zero =>
  have huEq : u'.1 = u.1 := sub_eq_zero.1 (AddSubgroup.mem_bot.1 hdiff)
  let e : SK X 0 (ZMod 2) := fun σ =>
   (((uLift' σ - uLift σ).val / 2 ^ n : ℕ) : ZMod 2)
  have he : ∀ σ, bocksteinInc n (e σ) = uLift' σ - uLift σ := fun σ =>
   be n _ (by rw [map_sub, huLift', huLift, huEq, sub_self])
  refine ⟨e, funext fun σ => bIi n ?_⟩
  change bocksteinInc n (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • e (σ.comp (xF i))) = bocksteinInc n (b'.1 σ - b.1 σ)
  rw [map_sum, map_sub, ← hbEq'', ← hbEq]
  simp_rw [map_zsmul, he]
  exact congrFun (map_sub (sD X 0 _) uLift' uLift) σ
 | succ r =>
  obtain ⟨w, hw⟩ := hdiff
  let wLift : SK X r (ZMod (2 ^ (n + 1))) := fun σ => ((w σ).val : ZMod _)
  have hwLift : ∀ σ, bocksteinProj n (wLift σ) = w σ := fun σ => by
   rw [bP, ZMod.natCast_zmod_val]
  let dLift := uLift' - uLift - sD X r (ZMod (2 ^ (n + 1))) wLift
  let e : SK X (r + 1) (ZMod 2) := fun σ =>
   (((dLift σ).val / 2 ^ n : ℕ) : ZMod 2)
  have he : ∀ σ, bocksteinInc n (e σ) = dLift σ := fun σ => by
   apply be
   simp only [dLift, Pi.sub_apply, map_sub, huLift', huLift]
   have hdw : bocksteinProj n (sD X r (ZMod (2 ^ (n + 1))) wLift σ) = sD X r (ZMod (2 ^ n)) w σ := by
    change bocksteinProj n (∑ i : Fin (r + 2), _) = _
    rw [map_sum]; simp_rw [map_zsmul, hwLift]; rfl
   rw [hdw, congrFun hw σ]; exact sub_self _
  refine ⟨e, funext fun σ => bIi n ?_⟩
  change bocksteinInc n (∑ i : Fin (r + 3), (-1 : ℤ) ^ (i : ℕ) • e (σ.comp (xF i))) = bocksteinInc n (b'.1 σ - b.1 σ)
  rw [map_sum, map_sub, ← hbEq'', ← hbEq]
  simp_rw [map_zsmul, he]
  change sD X (r + 1) _ dLift σ = _
  simp only [dLift, map_sub, sCc, sub_zero]
  rfl
def sFT (k : ℕ) : C(SD 2, SD (k + 2)) where
 toFun t := let f : Fin (k + 3) → ℝ := fun j =>
   if j.1 = 0 then t.1 0 else if j.1 = 1 then t.1 1 else if j.1 = 2 then t.1 2 else 0
  ⟨f, ⟨fun j => by
    dsimp [f]; split_ifs <;> [exact t.2.1 0; exact t.2.1 1; exact t.2.1 2; exact le_rfl],
   by
    let j0 : Fin (k + 3) := ⟨0, by omega⟩
    let j1 : Fin (k + 3) := ⟨1, by omega⟩
    let j2 : Fin (k + 3) := ⟨2, by omega⟩
    have h10 : j1 ≠ j0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    have h20 : j2 ≠ j0 := fun h => (by norm_num : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
    have h21 : j2 ≠ j1 := fun h => (by norm_num : (2 : ℕ) ≠ 1) (congrArg Fin.val h)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h10, Finset.mem_univ j1⟩), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h21, Finset.mem_erase.2 ⟨h20, Finset.mem_univ j2⟩⟩)]
    have hrest : ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2, f j = 0 := by
     refine Finset.sum_eq_zero fun j hj => ?_
     have hj2 : j.1 ≠ 2 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
     have hj1 : j.1 ≠ 1 := fun h =>
      (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
     have hj0 : j.1 ≠ 0 := fun h =>
      (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).2).1 (Fin.ext h)
     dsimp [f]; rw [if_neg hj0, if_neg hj1, if_neg hj2]
    rw [hrest, add_zero]
    have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
    dsimp [f, j0, j1, j2]; linarith⟩⟩
 continuous_toFun := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  split_ifs <;> first
   | exact (continuous_apply _).comp csv
   | exact cCt
lemma bSO (k : ℕ) :
  simplexBackSubOne (d := k + 1) (Nat.succ_pos k) = xF 0 := by
 ext t r
 rw [sBS, sFv]
 by_cases hr : r.1 = 0
 ·simp [hr]
 ·have hnl : ¬ r.1 < (0 : Fin (k + 2)).1 := by simp
  have hne0 : r.1 ≠ (0 : Fin (k + 2)).1 := hr
  rw [dif_neg hr, dif_neg hnl, if_neg hne0]
lemma sF1 (k : ℕ) (t : SD 2) (j : Fin (k + 3)) :
  sFT k t j = if j.1 = 0 then t 0 else if j.1 = 1 then t 1 else if j.1 = 2 then t 2 else 0 := rfl
lemma fT (k : ℕ) (r : Fin 3) : (sFT k).comp (xF r) = (xF ⟨r.1, by omega⟩).comp (simplexFrontOne (Nat.succ_pos k)) := by
 ext t j
 simp only [ContinuousMap.comp_apply, sF1, sFv, sFO]
 fin_cases r <;> (dsimp; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | omega)
lemma fs (k : ℕ) (l : Fin (k + 1)) : (xF l.succ.succ).comp (simplexFrontOne (Nat.succ_pos k)) = simplexFrontOne (Nat.succ_pos (k + 1)) := by
 ext t j
 simp only [ContinuousMap.comp_apply, sFv, sFO, Fin.val_succ]
 split_ifs <;> first | rfl | omega
lemma tC3 {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) {A : Type*} [AddCommGroup A] (u : ↥(TK P 1 ℤ)) (v : SK X k A) (σ : C(SD (k + 2), P.Total)) : (tD P (k + 1) A (twistedCupCochain P (Nat.succ_pos k) u v)).1 σ = ((tD P 1 ℤ u).1 (σ.comp (sFT k))) • v (P.proj.comp (σ.comp ((xF 0).comp (xF 0)))) - (u.1 (σ.comp (simplexFrontOne (Nat.succ_pos (k + 1))))) • (sD X k A v (P.proj.comp (σ.comp (xF 0)))) := by
 change (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • (u.1 ((σ.comp (xF i)).comp (simplexFrontOne (Nat.succ_pos k))) • v (P.proj.comp ((σ.comp (xF i)).comp (simplexBackSubOne (Nat.succ_pos k)))))) = (∑ r : Fin 3, (-1 : ℤ) ^ (r : ℕ) • u.1 ((σ.comp (sFT k)).comp (xF r))) • v (P.proj.comp (σ.comp ((xF 0).comp (xF 0)))) - u.1 (σ.comp (simplexFrontOne (Nat.succ_pos (k + 1)))) • (∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) • v ((P.proj.comp (σ.comp (xF 0))).comp (xF j)))
 rw [Fin.sum_univ_succ, Fin.sum_univ_three, Fin.sum_univ_succ (f := fun j : Fin (k + 2) =>
   (-1 : ℤ) ^ (j : ℕ) • v ((P.proj.comp (σ.comp (xF 0))).comp (xF j))),
  Fin.sum_univ_succ (f := fun j : Fin (k + 2) =>
   (-1 : ℤ) ^ (j.succ : ℕ) • (u.1 ((σ.comp (xF j.succ)).comp (simplexFrontOne (Nat.succ_pos k))) • v (P.proj.comp ((σ.comp (xF j.succ)).comp (simplexBackSubOne (Nat.succ_pos k))))))]
 simp only [bSO, ContinuousMap.comp_assoc, fT k]
 have hf1 : (xF (1 : Fin (k + 3))).comp (xF 0) = (xF (0 : Fin (k + 3))).comp (xF 0) := sFc (0 : Fin (k + 2)) (0 : Fin (k + 2)) le_rfl
 have hu2 : (xF (⟨(2 : Fin 3).1, by omega⟩ : Fin (k + 3))).comp
   (simplexFrontOne (Nat.succ_pos k)) = simplexFrontOne (Nat.succ_pos (k + 1)) :=
  fs k 0
 have hsum_eq : (∑ l : Fin (k + 1), (-1 : ℤ) ^ (l.succ.succ : ℕ) • (u.1 (σ.comp ((xF l.succ.succ).comp (simplexFrontOne (Nat.succ_pos k)))) • v (P.proj.comp (σ.comp ((xF l.succ.succ).comp (xF 0)))))) = -(u.1 (σ.comp (simplexFrontOne (Nat.succ_pos (k + 1)))) • ∑ l : Fin (k + 1), (-1 : ℤ) ^ (l.succ : ℕ) • v (P.proj.comp (σ.comp ((xF 0).comp (xF l.succ))))) := by
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fs k l, sFc (0 : Fin (k + 2)) l.succ (Fin.zero_le _), smul_comm ((-1 : ℤ) ^ (l.succ.succ : ℕ)), ← smul_neg, ← neg_smul]
  have hpow : (-1 : ℤ) ^ (l.succ.succ : ℕ) = -((-1 : ℤ) ^ (l.succ : ℕ)) := by
   rw [Fin.val_succ, pow_succ]; ring
  have hc0 : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
  rw [hpow, hc0]
 rw [hsum_eq, hu2]
 have h1eq : Fin.succ (0 : Fin (k + 2)) = (1 : Fin (k + 3)) := rfl
 have h0f : (⟨(0 : Fin 3).1, by omega⟩ : Fin (k + 3)) = 0 := rfl
 have h1f : (⟨(1 : Fin 3).1, by omega⟩ : Fin (k + 3)) = 1 := rfl
 have h2v : ((2 : Fin 3) : ℕ) = 2 := rfl
 rw [h1eq, h0f, h1f, hf1, h2v]
 simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, even_two, Even.neg_pow, one_pow, one_smul, add_smul, neg_smul, smul_add, sub_eq_add_neg, neg_add_rev]
 abel
def tCZ {X : Type} [TopologicalSpace X] (P : DC X) {k : ℕ} {A : Type*} [AddCommGroup A] (f : ↥(TK P 0 ℤ)) (v : SK X k A) : ↥(TK P k A) := ⟨fun σ =>
  f.1 (σ.comp (ContinuousMap.const _ (sV 0))) • v (P.proj.comp σ),
  fun σ => by
   have hproj : P.proj.comp (P.inv.comp σ) = P.proj.comp σ := ContinuousMap.ext fun t => P.proj_inv (σ t)
   change f.1 (P.inv.comp (σ.comp (ContinuousMap.const _ (sV 0)))) • v (P.proj.comp (P.inv.comp σ)) = _
   rw [f.2, hproj, neg_smul]⟩
lemma ct {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) {A : Type*} [AddCommGroup A] (f : ↥(TK P 0 ℤ)) (v : SK X k A) (σ : C(SD (k + 1), P.Total)) : (tD P k A (tCZ P f v)).1 σ = (twistedCupCochain P (Nat.succ_pos k) (tD P 0 ℤ f) v).1 σ + f.1 (σ.comp (ContinuousMap.const _ (sV 0))) • (sD X k A v (P.proj.comp σ)) := by
 let c0 {r : ℕ} (i : Fin (r + 1)) : C(SD 0, SD r) := ContinuousMap.const _ (sV i)
 have hfv0 : (xF (0 : Fin (k + 2))).comp (c0 0) = c0 1 := by
  ext t j
  change (xF (0 : Fin (k + 2)) (sV 0)).1 j = (sV 1).1 j
  rw [sF0]; rfl
 have hfvs : ∀ l : Fin (k + 1), (xF l.succ).comp (c0 0) = c0 0 := fun l => by
  ext t j
  change (xF l.succ (sV 0)).1 j = (sV 0).1 j
  rw [sF0]
  have : l.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos l)
  rw [this]
 have hfr0 : (simplexFrontOne (Nat.succ_pos k)).comp (xF 0) = c0 1 := by
  ext t j
  have ht0 : t 0 = 1 := by simp
  simp only [c0, ContinuousMap.comp_apply, ContinuousMap.const_apply, sFO, sFv, sVv, Fin.val_zero, Fin.ext_iff]
  have h1val : (1 : Fin (k + 2)).1 = 1 := Fin.val_one' (k + 2)
  rw [h1val]
  by_cases hj0 : j.1 = 0
  ·rw [if_pos hj0]; simp [hj0]
  ·rw [if_neg hj0]; by_cases hj1 : j.1 = 1 <;> simp [hj1, ht0]
 have hfr1 : (simplexFrontOne (Nat.succ_pos k)).comp (xF 1) = c0 0 := by
  ext t j
  have ht0 : t 0 = 1 := by simp
  simp only [c0, ContinuousMap.comp_apply, ContinuousMap.const_apply, sFO, sFv, sVv, Fin.val_zero, Fin.ext_iff]
  by_cases hj0 : j.1 = 0
  ·rw [if_pos hj0, if_pos hj0]
   have h01 : (0 : ℕ) < (1 : Fin 2).1 := Nat.zero_lt_one
   rw [dif_pos h01]; exact ht0
  ·rw [if_neg hj0, if_neg hj0]
   by_cases hj1 : j.1 = 1
   ·rw [if_pos hj1]; simp
   ·rw [if_neg hj1]
 change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (f.1 ((σ.comp (xF i)).comp (c0 0)) • v (P.proj.comp (σ.comp (xF i))))) = (∑ r : Fin 2, (-1 : ℤ) ^ (r : ℕ) • f.1 ((σ.comp (simplexFrontOne (Nat.succ_pos k))).comp (xF r))) • v (P.proj.comp (σ.comp (simplexBackSubOne (Nat.succ_pos k)))) + f.1 (σ.comp (c0 0)) • (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • v ((P.proj.comp σ).comp (xF i)))
 rw [Fin.sum_univ_succ, Fin.sum_univ_two, Fin.sum_univ_succ (f := fun i : Fin (k + 2) =>
   (-1 : ℤ) ^ (i : ℕ) • v ((P.proj.comp σ).comp (xF i)))]
 simp only [ContinuousMap.comp_assoc, hfv0, hfvs, hfr0, hfr1, bSO, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, add_smul, neg_smul, smul_add]
 have htail : (∑ x : Fin (k + 1), (-1 : ℤ) ^ (x.succ : ℕ) • (f.1 (σ.comp (c0 0)) • v (P.proj.comp (σ.comp (xF x.succ))))) = f.1 (σ.comp (c0 0)) • (∑ x : Fin (k + 1), (-1 : ℤ) ^ (x.succ : ℕ) • v (P.proj.comp (σ.comp (xF x.succ)))) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
 rw [htail]; abel
lemma eUi {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) {A : Type*} [AddCommGroup A] (α : TH P 1 ℤ) (x : SH X k A) :
  ∃! z : TH P (k + 1) A, IC P (Nat.succ_pos k) α x z := by
 obtain ⟨u, rfl⟩ := tCs α
 obtain ⟨v, rfl⟩ := sCs (X := X) (k := k) (A := A) x
 have hcoc : ∀ (u' : ↥(TwistedCocycle P 1 ℤ)) (v' : ↥(SingularCocycle X k A)), twistedCupCochain P (Nat.succ_pos k) u'.1 v'.1 ∈ TwistedCocycle P (k + 1) A := fun u' v' => by
   ext σ
   change (tD P (k + 1) A (twistedCupCochain P (Nat.succ_pos k) u'.1 v'.1)).1 σ = 0
   rw [tC3 P k u'.1 v'.1 σ]
   have hu0 : (tD P 1 ℤ u'.1).1 (σ.comp (sFT k)) = 0 := congrFun (congrArg Subtype.val u'.2) (σ.comp (sFT k))
   have hv0 : sD X k A v'.1 (P.proj.comp (σ.comp (xF 0))) = 0 := congrFun v'.2 (P.proj.comp (σ.comp (xF 0)))
   rw [hu0, hv0, zero_smul, smul_zero, sub_zero]
 let w : ↥(TwistedCocycle P (k + 1) A) := ⟨twistedCupCochain P (Nat.succ_pos k) u.1 v.1, hcoc u v⟩
 refine ⟨twistedClass w, ⟨u, v, w, rfl, rfl, rfl, rfl⟩, ?_⟩
 rintro z' ⟨u', v'0, w', hu', hv', rfl, hw'⟩
 let v' : ↥(SingularCocycle X k A) := v'0
 have hdu : u'.1 - u.1 ∈ TwistedCoboundary P 1 ℤ := (tCe (u' - u)).1 (by rw [map_sub, hu', sub_self])
 have hdv : v'.1 - v.1 ∈ SingularCoboundary X k A := (sCe (v' - v)).1 (by rw [map_sub]; exact sub_eq_zero.2 hv')
 suffices hcb : w'.1 - w.1 ∈ TwistedCoboundary P (k + 1) A by
  exact sub_eq_zero.1 ((map_sub twistedClass w' w).symm.trans ((tCe (w' - w)).2 hcb))
 have hsplit : w'.1 - w.1 = twistedCupCochain P (Nat.succ_pos k) (u'.1 - u.1) v'.1 + twistedCupCochain P (Nat.succ_pos k) u.1 (v'.1 - v.1) := by
  ext σ
  simp only [hw', w, twistedCupCochain, AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply, Pi.sub_apply, sub_smul, smul_sub]
  abel
 rw [hsplit]
 refine AddSubgroup.add_mem _ ?_ ?_
 ·obtain ⟨f, hf⟩ := hdu
  refine ⟨tCZ P f v'.1, ?_⟩
  ext σ
  rw [ct P k f v'.1 σ, hf]
  have hv0 : sD X k A v'.1 (P.proj.comp σ) = 0 := congrFun v'.2 _
  rw [hv0, smul_zero, add_zero]
 ·cases k with
  | zero =>
   have hvEq : v'.1 - v.1 = 0 := AddSubgroup.mem_bot.1 hdv
   have hzero : twistedCupCochain P (Nat.succ_pos 0) u.1 (v'.1 - v.1) = 0 := by
    ext σ; change _ • (v'.1 - v.1) _ = 0; rw [hvEq]; exact smul_zero _
   rw [hzero]; exact AddSubgroup.zero_mem _
  | succ m =>
   obtain ⟨g, hg⟩ := hdv
   refine ⟨-twistedCupCochain P (Nat.succ_pos m) u.1 g, ?_⟩
   ext σ
   rw [map_neg, AddSubgroup.coe_neg, Pi.neg_apply, tC3 P m u.1 g σ]
   have hu0 : (tD P 1 ℤ u.1).1 (σ.comp (sFT m)) = 0 := congrFun (congrArg Subtype.val u.2) _
   rw [hu0, zero_smul, zero_sub, neg_neg, hg]
   change _ = u.1.1 _ • (v'.1 - v.1) (P.proj.comp (σ.comp (simplexBackSubOne (Nat.succ_pos (m + 1)))))
   rw [bSO]
lemma eU {X : Type} [TopologicalSpace X] (P : DC X) {d : ℕ} (hd : 1 ≤ d) {A : Type*} [AddCommGroup A] (α : TH P 1 ℤ) (x : SH X (d - 1) A) :
  ∃! z : TH P d A, IC P hd α x z := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
 exact eUi P k α x
theorem oN {X : Type} [TopologicalSpace X] (P : DC X) (s : Set P.Total) (hs : ∃ e, s = {e, P.inv e}) : s.Nonempty := let e := Classical.choose hs; ⟨e, (Classical.choose_spec hs).symm ▸ Set.mem_insert e {P.inv e}⟩
def eS1 {X : Type} [TopologicalSpace X] (P : DC X) (e : P.Total) : ℤ := open scoped Classical in if Classical.choose (oN P {e, P.inv e} ⟨e, rfl⟩) = e then 1 else -1
lemma eSp {X : Type} [TopologicalSpace X] (P : DC X) (e : P.Total) :
  eS1 P e = 1 ∨ eS1 P e = -1 := by
 classical
 unfold eS1
 split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
lemma eSi {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) (e : P.Total) :
  eS1 P (P.inv e) = -eS1 P e := by
 classical
 have hpair : ({P.inv e, P.inv (P.inv e)} : Set P.Total) = {e, P.inv e} := by
  rw [P.inv_inv, Set.pair_comm]
 have hch : Classical.choose (oN P {P.inv e, P.inv (P.inv e)} ⟨P.inv e, rfl⟩) = Classical.choose (oN P {e, P.inv e} ⟨e, rfl⟩) := by
  generalize_proofs h1 h2
  revert h1 h2
  rw [hpair]
  intro _ _; rfl
 have hmem : Classical.choose (oN P {e, P.inv e} ⟨e, rfl⟩) ∈ ({e, P.inv e} : Set P.Total) := Classical.choose_spec (oN P {e, P.inv e} ⟨e, rfl⟩)
 unfold eS1
 rw [hch]
 have hne : P.inv e ≠ e := hfree e
 rcases hmem with h1 | h2
 ·rw [if_pos h1, if_neg (by rw [h1]; exact hne.symm)]
 ·have h2' : Classical.choose (oN P {e, P.inv e} ⟨e, rfl⟩) = P.inv e := h2
  rw [if_pos h2', if_neg (by rw [h2']; exact hne)]; norm_num
lemma eSs {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
  2 * ((a - b) / 2) = a - b := by
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
def tC0 {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) : ↥(TK P 1 ℤ) := ⟨fun γ => (eS1 P (γ (sV 1)) - eS1 P (γ (sV 0))) / 2, fun γ => by
   simp only [ContinuousMap.comp_apply, eSi P hfree]
   rcases eSp P (γ (sV 1)) with h1 | h1 <;>
    rcases eSp P (γ (sV 0)) with h0 | h0 <;> simp [h1, h0]⟩
lemma tm {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) (γ : C(SD 1, P.Total)) : 2 * (tC0 P hfree).1 γ = eS1 P (γ (sV 1)) - eS1 P (γ (sV 0)) := eSs (eSp P _) (eSp P _)
def tC4 {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) : ↥(TwistedCocycle P 1 ℤ) := ⟨tC0 P hfree, by
  ext σ
  suffices h2 : 2 * ((tD P 1 ℤ (tC0 P hfree)).1 σ) = 0 from (mul_eq_zero.1 h2).resolve_left (by norm_num)
  change 2 * (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • (tC0 P hfree).1 (σ.comp (xF i))) = 0
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow, one_pow, one_smul, neg_one_smul, mul_add, mul_neg, tm P hfree, ContinuousMap.comp_apply, sF0]
  have s00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have s01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have s10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have s11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have s20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have s21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  rw [s00, s01, s10, s11, s20, s21]; ring⟩
def tC6 {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) : TH P 1 ℤ := twistedClass (tC4 P hfree)
lemma tz {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) :
  (2 : ℤ) • tC6 P hfree = 0 := by
 unfold tC6
 rw [← map_zsmul, tCe]
 let epsC : ↥(TK P 0 ℤ) := ⟨fun σ => eS1 P (σ (sV 0)), fun σ => eSi P hfree (σ (sV 0))⟩
 refine ⟨epsC, ?_⟩
 ext γ
 change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • epsC.1 (γ.comp (xF i))) = 2 * (tC0 P hfree).1 γ
 rw [Fin.sum_univ_two, tm P hfree]
 simp only [epsC, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ContinuousMap.comp_apply, sF0]
 exact sub_eq_add_neg _ _
lemma ptC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (hP : ∀ e, P.inv e ≠ e) (hQ : ∀ e, Q.inv e ≠ e) (F : CM P Q) :
  F.pullback 1 ℤ (tC6 Q hQ) = tC6 P hP := by
 let diffC : ↥(TwistedCocycle P 1 ℤ) := ⟨F.pullbackCochain 1 ℤ (tC0 Q hQ) - tC0 P hP, by
   change tD P 1 ℤ _ = 0
   rw [map_sub]
   have h1 : tD P 1 ℤ (F.pullbackCochain 1 ℤ (tC0 Q hQ)) = 0 := Subtype.ext (funext fun σ =>
     congrFun (congrArg Subtype.val (tC4 Q hQ).2) (F.total.comp σ))
   have h2 : tD P 1 ℤ (tC0 P hP) = 0 := (tC4 P hP).2
   rw [h1, h2, sub_self]⟩
 have hcl : F.pullback 1 ℤ (tC6 Q hQ) - tC6 P hP = twistedClass diffC := rfl
 refine sub_eq_zero.1 (hcl.trans ((tCe diffC).2 ?_))
 let h0 : ↥(TK P 0 ℤ) := ⟨fun σ => (eS1 Q (F.total (σ (sV 0))) - eS1 P (σ (sV 0))) / 2, fun σ => by
    simp only [ContinuousMap.comp_apply, F.inv_comp, eSi Q hQ, eSi P hP]
    rcases eSp Q (F.total (σ (sV 0))) with h1 | h1 <;>
     rcases eSp P (σ (sV 0)) with h2 | h2 <;> simp [h1, h2]⟩
 refine ⟨h0, ?_⟩
 ext γ
 suffices h2 : 2 * (tD P 0 ℤ h0).1 γ = 2 * diffC.1.1 γ from mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
 change 2 * (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • h0.1 (γ.comp (xF i))) = 2 * ((tC0 Q hQ).1 (F.total.comp γ) - (tC0 P hP).1 γ)
 rw [Fin.sum_univ_two, mul_add, mul_sub, tm Q hQ, tm P hP]
 have heps : ∀ e : P.Total, 2 * ((eS1 Q (F.total e) - eS1 P e) / 2) = eS1 Q (F.total e) - eS1 P e := fun e => eSs (eSp Q (F.total e)) (eSp P e)
 simp only [h0, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ContinuousMap.comp_apply, sF0, mul_neg, heps]
 have s0 : (0 : Fin 2).succAbove 0 = 1 := rfl
 have s1 : (1 : Fin 2).succAbove 0 = 0 := rfl
 change (eS1 Q (F.total (γ (sV ((0 : Fin 2).succAbove 0)))) - eS1 P (γ (sV ((0 : Fin 2).succAbove 0)))) + -(eS1 Q (F.total (γ (sV ((1 : Fin 2).succAbove 0)))) - eS1 P (γ (sV ((1 : Fin 2).succAbove 0)))) = _
 rw [s0, s1]; ring
def tCC {X : Type} [TopologicalSpace X] (P : DC X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) : ↥(TK P k A) →+ ↥(TK P k B) where
 toFun c := ⟨fun σ => φ (c.1 σ), fun σ => (congrArg φ (c.2 σ)).trans (map_neg φ (c.1 σ))⟩
 map_zero' := Subtype.ext (funext fun _ => map_zero φ)
 map_add' c₁ c₂ := Subtype.ext (funext fun σ => map_add φ (c₁.1 σ) (c₂.1 σ))
lemma tC1 {X : Type} [TopologicalSpace X] (P : DC X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (c : ↥(TK P k A)) : tD P k B (tCC P φ k c) = tCC P φ (k + 1) (tD P k A c) := by
 ext σ
 change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • φ (c.1 (σ.comp (xF i)))) = φ (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 (σ.comp (xF i)))
 rw [map_sum]; simp_rw [map_zsmul]
def tCM {X : Type} [TopologicalSpace X] (P : DC X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) : TH P k A →+ TH P k B := let cm : ∀ r : ℕ, ↥(TwistedCocycle P r A) →+ ↥(TwistedCocycle P r B) := fun r =>
  {toFun := fun c =>
    ⟨tCC P φ r c.1, by
     rw [TwistedCocycle, AddMonoidHom.mem_ker, tC1, c.2, map_zero]⟩
   map_zero' := Subtype.ext (map_zero _)
   map_add' := fun c₁ c₂ => Subtype.ext (map_add (tCC P φ r) c₁.1 c₂.1) }
 match k with
 | 0 =>
  QuotientAddGroup.map _ _ (cm 0) fun c hc => by
   have hc0 : c = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hc)
   show cm 0 c ∈ (TwistedCoboundary P 0 B).comap (TwistedCocycle P 0 B).subtype
   rw [hc0, map_zero]; exact AddSubgroup.zero_mem _
 | m + 1 =>
  QuotientAddGroup.map _ _ (cm (m + 1)) fun _ ⟨b, hb⟩ =>
   ⟨tCC P φ m b, (tC1 P φ m b).trans (congrArg _ hb)⟩
lemma mTw {X : Type} [TopologicalSpace X] (P : DC X) (hfree : ∀ e, P.inv e ≠ e) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (x : SH X (d - 1) (ZMod (2 ^ n))) (y : SH X d (ZMod 2)) (z : TH P d (ZMod (2 ^ n))) (hy : IB X n (Nat.sub_add_cancel hd) x y) (hz : IC P hd (tC6 P hfree) x z) :
  tCM P (mTH n) d (pM P hn d y - z) = 0 := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
 obtain ⟨u, uLift, b, rfl, rfl, huLift, hbEq⟩ := hy
 have hbEq' : ∀ σ : C(SD (k + 1), X), sD X k (ZMod (2 ^ (n + 1))) uLift σ = bocksteinInc n (b.1 σ) := fun σ => hbEq σ
 have hcupCoc : twistedCupCochain P (Nat.succ_pos k) (tC0 P hfree) u.1 ∈ TwistedCocycle P (k + 1) (ZMod (2 ^ n)) := by
  ext σ
  change (tD P (k + 1) _ _).1 σ = 0
  rw [tC3 P k (tC0 P hfree) u.1 σ]
  have h1 : (tD P 1 ℤ (tC0 P hfree)).1 (σ.comp (sFT k)) = 0 := congrFun (congrArg Subtype.val (tC4 P hfree).2) (σ.comp (sFT k))
  have h2 : sD X k (ZMod (2 ^ n)) u.1 (P.proj.comp (σ.comp (xF 0))) = 0 := congrFun u.2 (P.proj.comp (σ.comp (xF 0)))
  rw [h1, h2, zero_smul, smul_zero, sub_zero]
 let wCup : ↥(TwistedCocycle P (k + 1) (ZMod (2 ^ n))) := ⟨twistedCupCochain P (Nat.succ_pos k) (tC0 P hfree) u.1, hcupCoc⟩
 have hzEq : z = twistedClass wCup := (eU P (Nat.succ_pos k) (tC6 P hfree) (singularClass u)).unique hz ⟨tC4 P hfree, u, wCup, rfl, rfl, rfl, rfl⟩
 subst hzEq
 let epsC : ↥(TK P 0 ℤ) := ⟨fun σ => eS1 P (σ (sV 0)), fun σ => eSi P hfree (σ (sV 0))⟩
 let g : ↥(TK P k (ZMod (2 ^ (n + 1)))) := tCZ P epsC uLift
 have hdeps : tD P 0 ℤ epsC = (2 : ℤ) • tC0 P hfree := by
  ext γ
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • epsC.1 (γ.comp (xF i))) = 2 * (tC0 P hfree).1 γ
  rw [Fin.sum_univ_two, tm P hfree]
  simp only [epsC, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ContinuousMap.comp_apply, sF0]
  have s0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have s1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  rw [s0, s1]; ring
 have hcob : tD P k (ZMod (2 ^ (n + 1))) (-g) = tCC P (mTH n) (k + 1)
    (twoPowMulCochain P hn (k + 1) b.1 - wCup.1) := by
  ext σ
  rw [map_neg, AddSubgroup.coe_neg, Pi.neg_apply, ct P k epsC uLift σ, hdeps, hbEq' (P.proj.comp σ)]
  have hterm1 : (twistedCupCochain P (Nat.succ_pos k) ((2 : ℤ) • tC0 P hfree) uLift).1 σ = mTH n (wCup.1.1 σ) := by
   change (2 * (tC0 P hfree).1 (σ.comp (simplexFrontOne (Nat.succ_pos k)))) • uLift (P.proj.comp (σ.comp (simplexBackSubOne (Nat.succ_pos k)))) = mTH n ((tC0 P hfree).1 (σ.comp (simplexFrontOne (Nat.succ_pos k))) • u.1 (P.proj.comp (σ.comp (simplexBackSubOne (Nat.succ_pos k)))))
   rw [mul_comm 2 _, mul_smul, ← mT1 n, huLift, map_zsmul]
  have hterm2 : epsC.1 (σ.comp (ContinuousMap.const _ (sV 0))) • bocksteinInc n (b.1 (P.proj.comp σ)) = -mTH n ((twoPowMulCochain P hn (k + 1) b.1).1 σ) := by
   change eS1 P (σ (sV 0)) • bocksteinInc n (b.1 (P.proj.comp σ)) = -mTH n (pH hn (b.1 (P.proj.comp σ)))
   rw [mT2 hn]
   rcases eSp P (σ (sV 0)) with he | he <;>
    simp [he, bIn]
  rw [hterm1, hterm2]
  change -(mTH n (wCup.1.1 σ) + -mTH n ((twoPowMulCochain P hn (k + 1) b.1).1 σ)) = mTH n ((twoPowMulCochain P hn (k + 1) b.1).1 σ - wCup.1.1 σ)
  rw [map_sub]; abel
 let bTw : ↥(TwistedCocycle P (k + 1) (ZMod (2 ^ n))) := ⟨twoPowMulCochain P hn (k + 1) b.1, by
   ext σ
   change (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • pH hn (b.1 (P.proj.comp (σ.comp (xF i))))) = 0
   have hs : (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • pH hn (b.1 (P.proj.comp (σ.comp (xF i))))) = pH hn (sD X (k + 1) (ZMod 2) b.1 (P.proj.comp σ)) := by
    change _ = pH hn (∑ i : Fin (k + 3), _)
    rw [map_sum]; simp_rw [map_zsmul]; rfl
   rw [hs, congrFun b.2 (P.proj.comp σ)]; exact map_zero _⟩
 have hbt : pM P hn (k + 1) (singularClass b) = twistedClass bTw := rfl
 let dTw : ↥(TwistedCocycle P (k + 1) (ZMod (2 ^ (n + 1)))) := ⟨tCC P (mTH n) (k + 1) (bTw.1 - wCup.1), by
   rw [TwistedCocycle, AddMonoidHom.mem_ker, tC1, map_sub, bTw.2, wCup.2, sub_self, map_zero]⟩
 have hdt : tCM P (mTH n) (k + 1) (twistedClass (bTw - wCup)) = twistedClass dTw := rfl
 rw [hbt, ← map_sub, hdt]
 exact (tCe dTw).2 ⟨-g, hcob⟩
def z20 {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) : SK X k (ZMod 2) →+ ↥(TK P k (ZMod 2)) := twoPowMulCochain P (n := 1) le_rfl k
def z2P {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) : SH X k (ZMod 2) →+ TH P k (ZMod 2) := pM P (n := 1) le_rfl k
lemma tPS (a : ZMod 2) :
  pH (n := 1) le_rfl a = a := by
 fin_cases a <;> rfl
lemma tPM {X : Type} [TopologicalSpace X] (P : DC X) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : pM P hn k = (tCM P (pH hn) k).comp (z2P P k) := by
 ext x
 obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
 cases k <;>
 ·apply congrArg twistedClass
  ext σ
  change pH hn (u.1 (P.proj.comp σ)) = pH hn (pH (n := 1) le_rfl (u.1 (P.proj.comp σ)))
  rw [tPS]
lemma ch {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (H : C(Y × Set.Icc (0 : ℝ) 1, X)) (g₀ : C(Y, E)) (hg₀ : ∀ y, p (g₀ y) = H (y, ⟨0, by norm_num⟩)) :
  ∃ G : C(Y × Set.Icc (0 : ℝ) 1, E), (∀ z, p (G z) = H z) ∧ (∀ y, G (y, ⟨0, by norm_num⟩) = g₀ y) := by
 classical
 have hfib : ∀ x : X, Nonempty (p ⁻¹' {x}) := fun x =>
  let ⟨e, he⟩ := hsurj x; ⟨⟨e, he⟩⟩
 let getTriv (x : X) : Bundle.Trivialization (p ⁻¹' {x}) p := by
  have := hfib x; exact (hp x).toTrivialization
 have hmem_triv : ∀ x : X, x ∈ (getTriv x).baseSet := fun x => by
  have := hfib x; exact (hp x).mem_toTrivialization_baseSet
 have hlocal : ∀ y₀ : Y, ∃ (W : Set Y), IsOpen W ∧ y₀ ∈ W ∧ ∃ Gw : C(↥W × Set.Icc (0 : ℝ) 1, E), (∀ z, p (Gw z) = H (z.1.1, z.2)) ∧ (∀ y : ↥W, Gw (y, ⟨0, by norm_num⟩) = g₀ y.1) := by
  intro y₀
  have hpt : ∀ t : Set.Icc (0 : ℝ) 1, ∃ (Wt : Set Y) (Vt : Set (Set.Icc (0 : ℝ) 1)) (x : X), IsOpen Wt ∧ y₀ ∈ Wt ∧ IsOpen Vt ∧ t ∈ Vt ∧ ∀ y ∈ Wt, ∀ s ∈ Vt, H (y, s) ∈ (getTriv x).baseSet := by
   intro t
   let x := H (y₀, t)
   have hopen : IsOpen (H ⁻¹' (getTriv x).baseSet) := (getTriv x).open_baseSet.preimage H.continuous
   have hmem : (y₀, t) ∈ H ⁻¹' (getTriv x).baseSet := hmem_triv x
   obtain ⟨Wt, Vt, hWt, hVt, hyWt, htVt, hsub⟩ := isOpen_prod_iff.1 hopen y₀ t hmem
   exact ⟨Wt, Vt, x, hWt, hyWt, hVt, htVt, fun y hy s hs => hsub ⟨hy, hs⟩⟩
  choose Wt Vt xpt hWt hyWt hVt htVt hsub using hpt
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hVt (fun t _ => Set.mem_iUnion.2 ⟨t, htVt t⟩)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M := N + 1
  have hMpos : (0 : ℝ) < M := by positivity
  have hstep : ∀ r : Fin M, ∃ t : Set.Icc (0 : ℝ) 1, ∀ s : Set.Icc (0 : ℝ) 1, (r : ℝ) / M ≤ s.1 → s.1 ≤ ((r : ℝ) + 1) / M → s ∈ Vt t := by
   intro r
   let s0 : Set.Icc (0 : ℝ) 1 := ⟨(r : ℝ) / M, by positivity, (div_le_one hMpos).2 (by exact_mod_cast le_of_lt r.2)⟩
   obtain ⟨t, ht⟩ := hleb s0 trivial
   refine ⟨t, fun s hs1 hs2 => ht ?_⟩
   rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
   have hdiff : |s.1 - (r : ℝ) / M| ≤ 1 / (M : ℝ) := by
    rw [abs_le]
    have hstep1 : ((r : ℝ) + 1) / M - (r : ℝ) / M = 1 / (M : ℝ) := by ring
    have h1M : 0 ≤ 1 / (M : ℝ) := by positivity
    constructor <;> linarith
   have hle : 1 / (M : ℝ) = 1 / ((N : ℝ) + 1) := by simp [M]
   exact lt_of_le_of_lt (hle ▸ hdiff) hN
  choose tstep htstep using hstep
  let W : Set Y := ⋂ r : Fin M, Wt (tstep r)
  have hWopen : IsOpen W := isOpen_iInter_of_finite fun r => hWt (tstep r)
  have hyW : y₀ ∈ W := Set.mem_iInter.2 fun r => hyWt (tstep r)
  have hind : ∀ k : ℕ, k ≤ M → ∃ Gk : C(↥W × { s : Set.Icc (0 : ℝ) 1 // s.1 ≤ (k : ℝ) / M }, E), (∀ z, p (Gk z) = H (z.1.1, z.2.1)) ∧ (∀ (y : ↥W) (h0 : (0 : ℝ) ≤ (k : ℝ) / M), Gk (y, ⟨⟨0, by norm_num⟩, h0⟩) = g₀ y.1) := by
   intro k
   induction k with
   | zero =>
    intro _
    refine ⟨⟨fun z => g₀ z.1.1, g₀.continuous.comp (csv.comp cF1)⟩, ?_, fun _ _ => rfl⟩
    rintro ⟨y, ⟨⟨sv, hs0, _⟩, hle⟩⟩
    have hsv : sv = 0 := le_antisymm (by simpa using hle) hs0
    subst hsv; exact hg₀ y.1
   | succ k ih =>
    intro hk
    obtain ⟨Gk, hGkp, hGk0⟩ := ih (Nat.le_of_succ_le hk)
    let r : Fin M := ⟨k, hk⟩
    let tr := tstep r
    let triv := getTriv (xpt tr)
    let sk : Set.Icc (0 : ℝ) 1 := ⟨(k : ℝ) / M, by positivity, (div_le_one hMpos).2 (by exact_mod_cast le_of_lt hk)⟩
    have hbase : ∀ (y : ↥W) (s : Set.Icc (0 : ℝ) 1), (k : ℝ) / M ≤ s.1 → s.1 ≤ ((k + 1 : ℕ) : ℝ) / M → H (y.1, s) ∈ triv.baseSet := fun y s hs1 hs2 =>
      hsub tr y.1 (Set.mem_iInter.1 y.2 r) s (htstep r s hs1 (by push_cast at hs2; exact hs2))
    let gk : C(↥W, E) := ⟨fun y => Gk (y, ⟨sk, le_rfl⟩), Gk.continuous.comp (Continuous.prodMk_left _)⟩
    have hgk_src : ∀ y : ↥W, gk y ∈ triv.source := fun y => by
     rw [triv.mem_source]; change p (Gk (y, ⟨sk, le_rfl⟩)) ∈ triv.baseSet; rw [hGkp]
     exact hbase y sk le_rfl (by rw [div_le_div_iff_of_pos_right hMpos]; norm_cast; omega)
    let fiberMap : C(↥W, p ⁻¹' {xpt tr}) := ⟨fun y => (triv (gk y)).2, cS2.comp (triv.continuousOn_toFun.comp_continuous gk.continuous hgk_src)⟩
    let Dom := { s : Set.Icc (0 : ℝ) 1 // s.1 ≤ ((k + 1 : ℕ) : ℝ) / M }
    let C₁ : Set (↥W × Dom) := { z | z.2.1.1 ≤ (k : ℝ) / M }
    let C₂ : Set (↥W × Dom) := { z | (k : ℝ) / M ≤ z.2.1.1 }
    have hC₁ : IsClosed C₁ := isClosed_le (csv.comp (csv.comp cS2)) cCt
    have hC₂ : IsClosed C₂ := isClosed_le cCt (csv.comp (csv.comp cS2))
    let f₁ : C₁ → E := fun z => Gk (z.1.1, ⟨z.1.2.1, z.2⟩)
    let f₂ : C₂ → E := fun z => triv.invFun (H (z.1.1.1, z.1.2.1), fiberMap z.1.1)
    have hf₁ : Continuous f₁ := Gk.continuous.comp ((cF1.comp csv).prodMk (Continuous.subtype_mk (csv.comp (cS2.comp csv)) _))
    have hf₂ : Continuous f₂ := triv.continuousOn_invFun.comp_continuous ((H.continuous.comp ((csv.comp (cF1.comp csv)).prodMk (csv.comp (cS2.comp csv)))).prodMk (fiberMap.continuous.comp (cF1.comp csv))) fun z => by
       rw [triv.target_eq]; exact ⟨hbase z.1.1 z.1.2.1 z.2 z.1.2.2, trivial⟩
    have hagree : ∀ z (h1 : z ∈ C₁) (h2 : z ∈ C₂), f₁ ⟨z, h1⟩ = f₂ ⟨z, h2⟩ := by
     intro z h1 h2
     have hseq : z.2.1 = sk := Subtype.ext (le_antisymm h1 h2)
     dsimp [f₁, f₂, fiberMap, gk]
     have harg : (⟨z.2.1, h1⟩ : { s : Set.Icc (0 : ℝ) 1 // s.1 ≤ (k : ℝ) / M }) = ⟨sk, le_rfl⟩ := Subtype.ext hseq
     rw [harg, hseq]
     have hp_eq : H (z.1.1, sk) = (triv (Gk (z.1, ⟨sk, le_rfl⟩))).1 := (hGkp (z.1, ⟨sk, le_rfl⟩)).symm.trans (triv.coe_fst (hgk_src z.1)).symm
     rw [hp_eq]
     exact (triv.left_inv (hgk_src z.1)).symm
    let combined : ↥W × Dom → E := fun z =>
     if h1 : z ∈ C₁ then f₁ ⟨z, h1⟩
     else f₂ ⟨z, (le_total z.2.1.1 ((k : ℝ) / M)).resolve_left h1⟩
    have hcomb_cont : Continuous combined := by
     refine continuous_iff_isClosed.2 fun F hF => ?_
     have heq : combined ⁻¹' F = Subtype.val '' (f₁ ⁻¹' F) ∪ Subtype.val '' (f₂ ⁻¹' F) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
      constructor
      ·intro hz
       by_cases h1 : z ∈ C₁
       ·exact Or.inl ⟨z, h1, by simpa [combined, dif_pos h1] using hz, rfl⟩
       ·exact Or.inr ⟨z, (le_total z.2.1.1 ((k : ℝ) / M)).resolve_left h1,
         by simpa [combined, dif_neg h1] using hz, rfl⟩
      ·rintro (⟨w, h1, hz, rfl⟩ | ⟨w, h2, hz, rfl⟩)
       ·simpa [combined, dif_pos h1] using hz
       ·by_cases h1 : w ∈ C₁
        ·dsimp [combined]; rw [dif_pos h1, hagree w h1 h2]; exact hz
        ·dsimp [combined]; rw [dif_neg h1]; exact hz
     rw [heq]
     exact (hC₁.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hf₁)).union (hC₂.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hf₂))
    refine ⟨⟨combined, hcomb_cont⟩, fun z => ?_, fun y h0 => ?_⟩
    ·dsimp [combined]
     split_ifs with h1
     ·exact hGkp _
     ·dsimp [f₂]
      have hbt : (H (z.1.1, z.2.1), fiberMap z.1) ∈ triv.target := by
       rw [triv.target_eq]
       exact ⟨hbase z.1 z.2.1 ((le_total z.2.1.1 ((k : ℝ) / M)).resolve_left h1) z.2.2, trivial⟩
      exact (triv.coe_fst (triv.map_target hbt)).symm.trans (congr_arg Prod.fst (triv.right_inv hbt))
    ·have hk0 : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
     dsimp [combined]; split_ifs with h1
     ·exact hGk0 y h1
     ·exact (h1 hk0).elim
  obtain ⟨GM, hGMp, hGM0⟩ := hind M le_rfl
  have hdiv1 : (M : ℝ) / M = 1 := div_self (ne_of_gt hMpos)
  let emb : C(↥W × Set.Icc (0 : ℝ) 1, ↥W × { s : Set.Icc (0 : ℝ) 1 // s.1 ≤ (M : ℝ) / M }) := ⟨fun z => (z.1, ⟨z.2, hdiv1.symm ▸ z.2.2.2⟩), cF1.prodMk (Continuous.subtype_mk cS2 _)⟩
  exact ⟨W, hWopen, hyW, GM.comp emb, fun z => hGMp (emb z), fun y => hGM0 y (by positivity)⟩
 choose W hWopen hyW Gw hGwp hGw0 using hlocal
 have huniq : ∀ (y y₁ y₂ : Y) (hy₁ : y ∈ W y₁) (hy₂ : y ∈ W y₂) (s : Set.Icc (0 : ℝ) 1), Gw y₁ (⟨y, hy₁⟩, s) = Gw y₂ (⟨y, hy₂⟩, s) := by
  intro y y₁ y₂ hy₁ hy₂
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact congrFun (hp.eq_of_comp_eq ((Gw y₁).continuous.comp (Continuous.prodMk_right _)) ((Gw y₂).continuous.comp (Continuous.prodMk_right _)) (funext fun s => (hGwp y₁ (⟨y, hy₁⟩, s)).trans (hGwp y₂ (⟨y, hy₂⟩, s)).symm) ⟨0, by norm_num⟩
   ((hGw0 y₁ ⟨y, hy₁⟩).trans (hGw0 y₂ ⟨y, hy₂⟩).symm))
 let G : Y × Set.Icc (0 : ℝ) 1 → E := fun z => Gw z.1 (⟨z.1, hyW z.1⟩, z.2)
 have hGcont : Continuous G := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, s₀⟩
  have hopen : IsOpen (W y₀ ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) := (hWopen y₀).prod isOpen_univ
  let G' : Y × Set.Icc (0 : ℝ) 1 → E := fun z =>
   if h : z.1 ∈ W y₀ then Gw y₀ (⟨z.1, h⟩, z.2) else G z
  let locMap : ↥(W y₀ ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) → E := fun z => Gw y₀ (⟨z.1.1, z.2.1⟩, z.1.2)
  have hloc : Continuous locMap := (Gw y₀).continuous.comp ((Continuous.subtype_mk (cF1.comp csv) _).prodMk (cS2.comp csv))
  have hca : ContinuousOn G' (W y₀ ×ˢ Set.univ) := continuousOn_iff_continuous_domRestrict.2 (hloc.congr fun z => by dsimp [locMap, G']; rw [dif_pos z.2.1])
  refine (hca.continuousAt (hopen.mem_nhds ⟨hyW y₀, trivial⟩)).congr ?_
  filter_upwards [hopen.mem_nhds ⟨hyW y₀, trivial⟩] with z hz
  show G' z = G z
  dsimp [G']; rw [dif_pos hz.1]
  exact (huniq z.1 z.1 y₀ (hyW z.1) hz.1 z.2).symm
 exact ⟨⟨G, hGcont⟩, fun z => hGwp z.1 _, fun y => hGw0 y ⟨y, hyW y⟩⟩
lemma iT {X : Type} [TopologicalSpace X] {P : DC X} (hP : I2 P) {k : ℕ} (σ : C(SD k, X)) :
  ∃ σ' : C(SD k, P.Total), P.proj.comp σ' = σ := by
 let v0 : SD k := sV 0
 obtain ⟨e0, he0⟩ := hP.2.1 (σ v0)
 let H : C(SD k × Set.Icc (0 : ℝ) 1, X) := ⟨fun z =>
   σ ⟨(1 - z.2.1) • v0.1 + z.2.1 • z.1.1, (convex_stdSimplex ℝ (Fin (k + 1))) v0.2 z.1.2 (by linarith [z.2.2.2]) z.2.2.1 (by ring)⟩,
   σ.continuous.comp (Continuous.subtype_mk (((cCt.sub (csv.comp cS2)).smul cCt).add ((csv.comp cS2).smul (csv.comp cF1))) _)⟩
 obtain ⟨G, hGp, _⟩ := ch hP.1 hP.2.1 H (ContinuousMap.const _ e0) fun _ => by
  simp [H, he0]
 refine ⟨⟨fun t => G (t, ⟨1, by norm_num⟩), G.continuous.comp (Continuous.prodMk_left _)⟩, ?_⟩
 ext t
 simpa [H] using hGp (t, ⟨1, by norm_num⟩)
lemma iTS {X : Type} [TopologicalSpace X] {P : DC X} (hP : I2 P) {k : ℕ} (σ₁ σ₂ : C(SD k, P.Total)) (h : P.proj.comp σ₁ = P.proj.comp σ₂) :
  σ₂ = σ₁ ∨ σ₂ = P.inv.comp σ₁ := by
 have : PreconnectedSpace (SD k) := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
 have h0 : P.proj (σ₁ (sV 0)) = P.proj (σ₂ (sV 0)) := congrFun (congrArg DFunLike.coe h) (sV 0)
 rcases hP.2.2.2 _ _ h0 with heq | hinv
 ·exact Or.inl (ContinuousMap.ext (congrFun (hP.1.eq_of_comp_eq σ₂.continuous σ₁.continuous (funext fun t => (congrFun (congrArg DFunLike.coe h) t).symm) (sV 0) heq)))
 ·exact Or.inr (ContinuousMap.ext (congrFun (hP.1.eq_of_comp_eq σ₂.continuous (P.inv.comp σ₁).continuous (funext fun t => by
     simp only [Function.comp_apply, ContinuousMap.comp_apply, P.proj_inv]
     exact (congrFun (congrArg DFunLike.coe h) t).symm)
    (sV 0) hinv)))
lemma z2 {X : Type} [TopologicalSpace X] {P : DC X} (hP : I2 P) (k : ℕ) :
  Function.Injective (z2P P k) := by
 have hinv2 : ∀ (r : ℕ) (c : ↥(TK P r (ZMod 2))) (σ : C(SD r, P.Total)), c.1 (P.inv.comp σ) = c.1 σ := fun _ c σ => by
  rw [c.2]; generalize c.1 σ = a; fin_cases a <;> rfl
 let desc (r : ℕ) (c : ↥(TK P r (ZMod 2))) : SK X r (ZMod 2) := fun σ => c.1 (Classical.choose (iT hP σ))
 have hdesc : ∀ (r : ℕ) (c : ↥(TK P r (ZMod 2))) (σ' : C(SD r, P.Total)), desc r c (P.proj.comp σ') = c.1 σ' := fun r c σ' => by
  dsimp [desc]
  set σ₀ := Classical.choose (iT hP (P.proj.comp σ'))
  have hspec : P.proj.comp σ₀ = P.proj.comp σ' := Classical.choose_spec (iT hP (P.proj.comp σ'))
  rcases iTS hP σ₀ σ' hspec with h | h
  ·rw [h]
  ·rw [h, hinv2]
 rw [injective_iff_map_eq_zero]
 intro x hx
 obtain ⟨u, rfl⟩ := sCs x
 rw [sCe]
 cases k with
 | zero =>
  have h0 : z20 P 0 u.1 = 0 := (tCe _).1 hx
  change u.1 = 0
  ext σ
  obtain ⟨σ', rfl⟩ := iT hP σ
  have h1 : pH (n := 1) le_rfl (u.1 (P.proj.comp σ')) = 0 := congrFun (congrArg Subtype.val h0) σ'
  rwa [tPS] at h1
 | succ m =>
  obtain ⟨b, hb⟩ := (tCe _).1 hx
  refine ⟨desc m b, funext fun σ => ?_⟩
  obtain ⟨σ', rfl⟩ := iT hP σ
  have hbσ : (tD P m (ZMod 2) b).1 σ' = u.1 (P.proj.comp σ') := by
   have h1 : (tD P m (ZMod 2) b).1 σ' = pH (n := 1) le_rfl (u.1 (P.proj.comp σ')) := congrFun (congrArg Subtype.val hb) σ'
   rwa [tPS] at h1
  rw [← hbσ]
  change (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • desc m b (P.proj.comp (σ'.comp (xF i)))) = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • b.1 (σ'.comp (xF i))
  simp_rw [hdesc]
def hBV (k : ℕ) : HB := lp.single 2 k (1 : ℝ)
lemma hB1 (k m : ℕ) :
  hBV k m = if m = k then (1 : ℝ) else 0 := by
 unfold hBV
 rw [lp.single_apply, Pi.single_apply]
lemma hB0 (k : ℕ) : ‖hBV k‖ = 1 := by
 unfold hBV
 rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
 norm_num
lemma hB2 (k l : ℕ) : @inner ℝ HB _ (hBV k) (hBV l) = if k = l then 1 else 0 := by
 rw [show hBV k = lp.single 2 k (1 : ℝ) from rfl, lp.inner_single_left, hB1]
 split_ifs with h
 ·subst h; simp
 ·simp
lemma cl (m : ℕ) : Continuous (fun u : HB => u m) := by
 have heq : (fun u : HB => u m) = fun u => @inner ℝ HB _ (hBV m) u := by
  ext u; change u m = @inner ℝ HB _ (lp.single 2 m (1 : ℝ)) u
  rw [lp.inner_single_left]; simp
 rw [heq]; exact cCt.inner continuous_id
lemma cgS {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (f : X → Fin d → E) (hf : ∀ j : Fin d, Continuous fun x => f x j) (hli : ∀ x : X, LinearIndependent ℝ (f x)) :
  ∀ j : Fin d, Continuous fun x => gramSchmidt ℝ (f x) j := by
 intro j
 induction j using Fin.strong_induction_on with
 | h j ih =>
  have heq : (fun x => gramSchmidt ℝ (f x) j) = fun x =>
    f x j - ∑ i ∈ Finset.Iio j, (@inner ℝ E _ (gramSchmidt ℝ (f x) i) (f x j) / ‖gramSchmidt ℝ (f x) i‖ ^ 2) • gramSchmidt ℝ (f x) i := by
   ext x
   exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (f x) j).symm
  rw [heq]
  refine (hf j).sub (continuous_finsetSum _ fun i hi => ?_)
  have hlt : i < j := Finset.mem_Iio.1 hi
  have hci := ih i hlt
  refine Continuous.smul ?_ hci
  refine Continuous.div (Continuous.inner hci (hf j)) (hci.norm.pow 2) fun x => ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i (hli x)))
lemma cg {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (f : X → Fin d → E) (hf : ∀ j : Fin d, Continuous fun x => f x j) (hli : ∀ x : X, LinearIndependent ℝ (f x)) :
  ∀ j : Fin d, Continuous fun x => gramSchmidtNormed ℝ (f x) j := by
 intro j
 have hcj := cgS f hf hli j
 change Continuous fun x => ‖gramSchmidt ℝ (f x) j‖⁻¹ • gramSchmidt ℝ (f x) j
 refine Continuous.smul ?_ hcj
 exact hcj.norm.inv₀ fun x => norm_ne_zero_iff.2 (gramSchmidt_ne_zero j (hli x))
lemma gS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {g : Fin d → E} (hli : LinearIndependent ℝ g) :
  0 < (Matrix.of fun i j : Fin d => @inner ℝ E _ (gramSchmidtNormed ℝ g i) (g j)).det := by
 let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => @inner ℝ E _ (gramSchmidtNormed ℝ g i) (g j)
 have htri : M.BlockTriangular id := by
  intro i j hij
  change @inner ℝ E _ (‖gramSchmidt ℝ g i‖⁻¹ • gramSchmidt ℝ g i) (g j) = 0
  rw [real_inner_smul_left, gramSchmidt_inv_triangular (𝕜 := ℝ) g (show j < i from hij), mul_zero]
 rw [Matrix.det_of_isUpperTriangular htri]
 refine Finset.prod_pos fun i _ => ?_
 change 0 < @inner ℝ E _ (‖gramSchmidt ℝ g i‖⁻¹ • gramSchmidt ℝ g i) (g i)
 have hne : gramSchmidt ℝ g i ≠ 0 := gramSchmidt_ne_zero i hli
 have hnorm : 0 < ‖gramSchmidt ℝ g i‖ := norm_pos_iff.2 hne
 have hgi : @inner ℝ E _ (gramSchmidt ℝ g i) (g i) = ‖gramSchmidt ℝ g i‖ ^ 2 := by
  have hsub := gramSchmidt_def'' ℝ g i
  refine (congrArg (@inner ℝ E _ (gramSchmidt ℝ g i)) hsub).trans ?_
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  refine add_eq_left.2 (Finset.sum_eq_zero fun k hk => ?_)
  rw [real_inner_smul_right, gramSchmidt_orthogonal (𝕜 := ℝ) g (ne_of_gt (Finset.mem_Iio.1 hk)), mul_zero]
 rw [real_inner_smul_left, hgi]
 have : ‖gramSchmidt ℝ g i‖⁻¹ * ‖gramSchmidt ℝ g i‖ ^ 2 = ‖gramSchmidt ℝ g i‖ := by
  field_simp [ne_of_gt hnorm]
 rw [this]; exact hnorm
def fI {d : ℕ} (v w : Fin d → HB) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => @inner ℝ HB _ (v i) (w j)
lemma oe {d : ℕ} (v : Stiefel d) {x : HB} (hx : x ∈ frameSpan v) :
  x = ∑ j : Fin d, @inner ℝ HB _ (v.1 j) x • v.1 j := by
 refine Submodule.span_induction (p := fun x _ => x = ∑ j, ⟪v.1 j, x⟫_ℝ • v.1 j) ?_ ?_ ?_ ?_ hx
 ·rintro _ ⟨i, rfl⟩
  symm
  refine (Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ i)).elim)).trans ?_
  ·rw [v.2.2 hji, zero_smul]
  ·rw [real_inner_self_eq_norm_sq, v.2.1 i, one_pow, one_smul]
 ·simp
 ·intro a b _ _ ha hb
  conv_lhs => rw [ha, hb]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_add_right, add_smul]
 ·intro r a _ ha
  conv_lhs => rw [ha]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_smul]
lemma fI0 {d : ℕ} {v w : Stiefel d} (h : frameSpan v = frameSpan w) : (fI v.1 w.1).transpose * fI v.1 w.1 = 1 ∧ (∀ j, w.1 j = ∑ i, fI v.1 w.1 i j • v.1 i) := by
 have hexp : ∀ j, w.1 j = ∑ i, fI v.1 w.1 i j • v.1 i := fun j =>
  oe v (h.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
 refine ⟨Matrix.ext fun a b => ?_, hexp⟩
 simp only [Matrix.mul_apply, Matrix.transpose_apply, fI, Matrix.of_apply, Matrix.one_apply]
 have hw : @inner ℝ HB _ (w.1 a) (w.1 b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  ·subst hab; rw [if_pos rfl, real_inner_self_eq_norm_sq, w.2.1 a, one_pow]
  ·rw [if_neg hab, w.2.2 hab]
 rw [← hw, show @inner ℝ HB _ (w.1 a) (w.1 b) = @inner ℝ HB _ (∑ i, fI v.1 w.1 i a • v.1 i) (w.1 b) from congrArg (fun z => @inner ℝ HB _ z (w.1 b)) (hexp a)]
 rw [sum_inner]
 exact Finset.sum_congr rfl fun i _ => by
  rw [real_inner_smul_left]; rfl
lemma fI1 {d : ℕ} {v w : Stiefel d} (h : frameSpan v = frameSpan w) :
  (fI v.1 w.1).det = 1 ∨ (fI v.1 w.1).det = -1 := by
 have hsq : (fI v.1 w.1).det ^ 2 = 1 := by
  have h1 := congrArg Matrix.det (fI0 h).1
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
 exact sq_eq_one_iff.1 hsq
lemma fIM {d : ℕ} (u : Fin d → HB) (v : Stiefel d) (w : Fin d → HB) (hw : ∀ j, w j ∈ frameSpan v) :
  fI u w = fI u v.1 * fI v.1 w := by
 ext i j
 simp only [fI, Matrix.of_apply, Matrix.mul_apply]
 conv_lhs => rw [oe v (hw j)]
 rw [inner_sum]
 exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right, mul_comm]
lemma fI2 {d : ℕ} (hd : 1 ≤ d) (u : Fin d → HB) (v : Stiefel d) :
  (fI u (stiefelFlip hd v).1).det = -(fI u v.1).det := by
 let sgn : Fin d → ℝ := fun j => if j = ⟨0, hd⟩ then (-1 : ℝ) else 1
 have hmat : fI u (stiefelFlip hd v).1 = fI u v.1 * Matrix.diagonal sgn := by
  ext i j
  simp only [fI, Matrix.of_apply, Matrix.mul_diagonal, stiefelFlip, sgn]
  split_ifs <;> simp [inner_neg_right]
 have hsgn_det : (Matrix.diagonal sgn).det = -1 := by
  rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
  ·simp [sgn]
  ·intro j _ hj; simp [sgn, hj]
  ·intro h; exact (h (Finset.mem_univ _)).elim
 rw [hmat, Matrix.det_mul, hsgn_det, mul_neg_one]
lemma bS {d : ℕ} (v w : Stiefel d) :
  (sE d).r v w ↔ frameSpan v = frameSpan w ∧ 0 < (fI v.1 w.1).det := by
 constructor
 ·rintro ⟨A, hAdet, hA⟩
  have hAT : fI v.1 w.1 = A.transpose := by
   ext i j
   simp only [fI, Matrix.of_apply, Matrix.transpose_apply, hA j, inner_sum]
   rw [Finset.sum_eq_single i]
   ·rw [real_inner_smul_right, real_inner_self_eq_norm_sq, v.2.1 i, one_pow, mul_one]
   ·intro k _ hki; rw [real_inner_smul_right, v.2.2 hki.symm, mul_zero]
   ·intro hi; exact (hi (Finset.mem_univ i)).elim
  refine ⟨?_, by rw [hAT, Matrix.det_transpose]; exact hAdet⟩
  rcases (sE d).iseqv.symm ⟨A, hAdet, hA⟩ with ⟨B, _, hB⟩
  refine le_antisymm ?_ ?_ <;> refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
  ·rw [hB i]; exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  ·rw [hA i]; exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
 ·rintro ⟨hspan, hdet⟩
  refine ⟨(fI v.1 w.1).transpose, by rwa [Matrix.det_transpose], ?_⟩
  exact (fI0 hspan).2
lemma bOC {d : ℕ} (hd : 1 ≤ d) :
  ∀ e : (bO hd).Total, (bO hd).inv e ≠ e := by
 intro e
 refine Quotient.inductionOn e fun v h => ?_
 have hrel : (sE d).r v (stiefelFlip hd v) := Quotient.exact h.symm
 have hpos := ((bS v (stiefelFlip hd v)).1 hrel).2
 have hid : fI v.1 v.1 = 1 := by
  ext i j
  simp only [fI, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  ·subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, v.2.1 i, one_pow]
  ·rw [if_neg hij, v.2.2 hij]
 rw [fI2 hd, hid, Matrix.det_one] at hpos
 linarith
lemma bO0 {d : ℕ} (hd : 1 ≤ d) :
  I2 (bO hd) := by
 have hsurj : Function.Surjective (bO hd).proj := fun W =>
  Quotient.inductionOn W fun v => ⟨Quotient.mk (sE d) v, rfl⟩
 have hfree := bOC hd
 have hfib : ∀ e₁ e₂ : BSO d, (bO hd).proj e₁ = (bO hd).proj e₂ → e₂ = e₁ ∨ e₂ = (bO hd).inv e₁ := by
  intro e₁ e₂
  refine Quotient.inductionOn₂ e₁ e₂ fun v w h => ?_
  have hspan : frameSpan v = frameSpan w := Quotient.exact h
  rcases fI1 hspan with h1 | hm1
  ·left; exact (Quotient.sound ((bS v w).2 ⟨hspan, by linarith⟩)).symm
  ·right
   symm; refine Quotient.sound ((bS (stiefelFlip hd v) w).2 ?_)
   have hspan' : frameSpan (stiefelFlip hd v) = frameSpan v := Quotient.exact ((bO hd).proj_inv (Quotient.mk (sE d) v))
   have hdet' : (fI (stiefelFlip hd v).1 w.1).det = 1 := by
    have htr : fI (stiefelFlip hd v).1 w.1 = (fI w.1 (stiefelFlip hd v).1).transpose := by
     ext i j; simp [fI, real_inner_comm]
    have htr2 : fI w.1 v.1 = (fI v.1 w.1).transpose := by
     ext i j; simp [fI, real_inner_comm]
    rw [htr, Matrix.det_transpose, fI2 hd, htr2, Matrix.det_transpose, hm1, neg_neg]
   exact ⟨hspan'.trans hspan, by linarith⟩
 refine ⟨?_, hsurj, hfree, hfib⟩
 intro W₀
 obtain ⟨v₀, rfl⟩ := Quotient.exists_rep W₀
 let detSq : BO d → ℝ := Quotient.lift (fun w : Stiefel d => (fI v₀.1 w.1).det ^ 2) fun w₁ w₂ h => by
   have hm := fIM v₀.1 w₁ w₂.1 fun j => h.symm ▸ Submodule.subset_span ⟨j, rfl⟩
   rw [hm, Matrix.det_mul, mul_pow]
   rcases fI1 h with h1 | h1 <;> simp [h1]
 have hcont_mat : Continuous fun w : Stiefel d => fI v₀.1 w.1 := continuous_matrix fun i j =>
   @Continuous.inner ℝ HB _ _ _ (Stiefel d) instTopologicalSpaceSubtype _ _ cCt ((continuous_apply j).comp csv)
 have hcont_det : Continuous fun w : Stiefel d => (fI v₀.1 w.1).det := hcont_mat.matrix_det
 have hcont_detSq : Continuous detSq := (hcont_det.pow 2).quotient_lift _
 let U : Set (BO d) := { W | 0 < detSq W }
 have hUopen : IsOpen U := isOpen_lt cCt hcont_detSq
 have hW₀U : (Quotient.mk (bE d) v₀ : BO d) ∈ U := by
  change 0 < (fI v₀.1 v₀.1).det ^ 2
  have hid : fI v₀.1 v₀.1 = 1 := by
   ext i j; simp only [fI, Matrix.of_apply, Matrix.one_apply]
   by_cases h : i = j
   ·subst h; rw [if_pos rfl, real_inner_self_eq_norm_sq, v₀.2.1 i, one_pow]
   ·rw [if_neg h, v₀.2.2 h]
  rw [hid, Matrix.det_one]; norm_num
 let projVec (j : Fin d) : BO d → HB := Quotient.lift (fun w : Stiefel d => ∑ k : Fin d, @inner ℝ HB _ (w.1 k) (v₀.1 j) • w.1 k) fun w₁ w₂ h => by
    obtain ⟨horth, hexp⟩ := fI0 h
    have hmul : fI w₁.1 w₂.1 * (fI w₁.1 w₂.1).transpose = 1 := mul_eq_one_comm.1 horth
    symm
    calc
     ∑ k, @inner ℝ HB _ (w₂.1 k) (v₀.1 j) • w₂.1 k
      = ∑ k, ∑ a, ((∑ b, fI w₁.1 w₂.1 b k * @inner ℝ HB _ (w₁.1 b) (v₀.1 j)) * fI w₁.1 w₂.1 a k) • w₁.1 a := by
       refine Finset.sum_congr rfl fun k _ => ?_
       rw [hexp k, sum_inner, Finset.smul_sum]
       exact Finset.sum_congr rfl fun a _ => by
        rw [smul_smul]; refine congrArg (fun x => (x * _) • w₁.1 a) (Finset.sum_congr rfl fun b _ => real_inner_smul_left _ _ _)
     _ = ∑ a, (∑ b, (∑ k, fI w₁.1 w₂.1 a k * fI w₁.1 w₂.1 b k) * @inner ℝ HB _ (w₁.1 b) (v₀.1 j)) • w₁.1 a := by
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun a _ => ?_
       simp_rw [Finset.sum_mul, Finset.sum_smul]
       rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => congrArg (· • w₁.1 a) (by ring)
     _ = ∑ a, @inner ℝ HB _ (w₁.1 a) (v₀.1 j) • w₁.1 a := by
       symm
       refine Finset.sum_congr rfl fun a _ => congrArg (· • w₁.1 a) ?_
       have hent : ∀ b, (∑ k, fI w₁.1 w₂.1 a k * fI w₁.1 w₂.1 b k) = if a = b then 1 else 0 := fun b => by
        have := congrFun (congrFun hmul a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
       simp_rw [hent]; simp
 have hcont_projVec : ∀ j, Continuous (projVec j) := fun j => by
  have hnum : Continuous fun w : Stiefel d =>
    ∑ k : Fin d, @inner ℝ HB _ (w.1 k) (v₀.1 j) • w.1 k :=
   continuous_finsetSum _ fun k _ => by
    have hwk : Continuous fun w : Stiefel d => w.1 k := (continuous_apply k).comp csv
    have hin : Continuous fun w : Stiefel d => @inner ℝ HB _ (w.1 k) (v₀.1 j) := @Continuous.inner ℝ HB _ _ _ (Stiefel d) instTopologicalSpaceSubtype _ _ hwk cCt
    exact hin.smul hwk
  exact hnum.quotient_lift _
 have hinner_proj : ∀ (w : Stiefel d), fI v₀.1 (fun j => projVec j (Quotient.mk (bE d) w)) = fI v₀.1 w.1 * (fI v₀.1 w.1).transpose := by
  intro w; ext i j
  simp only [fI, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, projVec, Quotient.lift_mk, inner_sum, real_inner_smul_right, real_inner_comm (w.1 _) (v₀.1 j)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
 have hli_U : ∀ W : ↥U, LinearIndependent ℝ (fun j => projVec j W.1) := by
  rintro ⟨W, hW⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep W
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmv : (fI v₀.1 (fun j => projVec j (Quotient.mk (bE d) w))).mulVec c = 0 := by
   ext a
   simp only [Matrix.mulVec, dotProduct, fI, Matrix.of_apply, Pi.zero_apply]
   have : @inner ℝ HB _ (v₀.1 a)
     (∑ j, c j • projVec j (Quotient.mk (bE d) w)) = 0 := by rw [hc, inner_zero_right]
   rw [inner_sum] at this
   simpa only [real_inner_smul_right, mul_comm] using this
  have hdet_pos : 0 < (fI v₀.1 (fun j => projVec j (Quotient.mk (bE d) w))).det := by
   rw [hinner_proj, Matrix.det_mul, Matrix.det_transpose, ← sq]; exact hW
  have hunit : IsUnit (fI v₀.1 (fun j => projVec j (Quotient.mk (bE d) w))).det := isUnit_iff_ne_zero.2 (ne_of_gt hdet_pos)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_pos.ne' hmv) i
 let gsFrame : C(↥U, Stiefel d) := ⟨fun W => ⟨gramSchmidtNormed ℝ (fun j => projVec j W.1), gramSchmidtNormed_orthonormal (hli_U W)⟩, Continuous.subtype_mk (continuous_pi (cg (fun W : ↥U => fun j => projVec j W.1) (fun j => (hcont_projVec j).comp csv) hli_U)) _⟩
 have hgs_span : ∀ W : ↥U, frameSpan (gsFrame W) = bT W.1 := by
  rintro ⟨W, hW⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep W
  change Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ _)) = frameSpan w
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hle : Submodule.span ℝ (Set.range fun j => projVec j (Quotient.mk (bE d) w)) ≤ frameSpan w := Submodule.span_le.2 (Set.range_subset_iff.2 fun j =>
    Submodule.sum_mem _ fun k _ =>
     Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hfin : FiniteDimensional ℝ (frameSpan w) := FiniteDimensional.span_of_finite ℝ (Set.finite_range w.1)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  change Module.finrank ℝ (Submodule.span ℝ (Set.range _)) = Module.finrank ℝ (Submodule.span ℝ (Set.range w.1))
  rw [finrank_span_eq_card (hli_U ⟨_, hW⟩), finrank_span_eq_card w.2.linearIndependent]
 have hgs_pos : ∀ W : ↥U, 0 < (fI v₀.1 (gsFrame W).1).det := by
  rintro ⟨W, hW⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep W
  let u : Fin d → HB := fun j => projVec j (Quotient.mk (bE d) w)
  have hmem : ∀ j, u j ∈ frameSpan (gsFrame ⟨_, hW⟩) := fun j => by
   change u j ∈ Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ u))
   rw [span_gramSchmidtNormed_range, span_gramSchmidt]; exact Submodule.subset_span ⟨j, rfl⟩
  have hm := fIM v₀.1 (gsFrame ⟨_, hW⟩) u hmem
  have hprod : 0 < (fI v₀.1 u).det := by
   rw [hinner_proj, Matrix.det_mul, Matrix.det_transpose, ← sq]; exact hW
  rw [hm, Matrix.det_mul] at hprod
  exact pos_of_mul_pos_left hprod (le_of_lt (gS (hli_U ⟨_, hW⟩)))
 let sec : C(↥U, BSO d) := ⟨fun W => Quotient.mk (sE d) (gsFrame W), continuous_coinduced_rng.comp gsFrame.continuous⟩
 let sgnBSO : BSO d → Bool := Quotient.lift (fun w : Stiefel d => if 0 < (fI v₀.1 w.1).det then false else true) fun w₁ w₂ h => by
    obtain ⟨hspan, hpos⟩ := (bS w₁ w₂).1 h
    have hm := fIM v₀.1 w₁ w₂.1 fun j => hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩
    have hd12 : (fI w₁.1 w₂.1).det = 1 := (fI1 hspan).resolve_right (by linarith)
    rw [hm, Matrix.det_mul, hd12, mul_one]
 let p := (bO hd).proj
 let src : Set (BSO d) := p ⁻¹' U
 have hsrc_open : IsOpen src := hUopen.preimage p.continuous
 have hsgn_cont : ContinuousOn sgnBSO src := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_def]
  intro B _
  have hpos_open : IsOpen { e : BSO d | e ∈ src ∧ sgnBSO e = false } := by
   refine isOpen_coinduced.2 ?_
   have : (@Quotient.mk' (Stiefel d) (sE d)) ⁻¹' { e : BSO d | e ∈ src ∧ sgnBSO e = false } =
     {w : Stiefel d | 0 < (fI v₀.1 w.1).det } := by
    ext w
    change (0 < (fI v₀.1 w.1).det ^ 2 ∧ (if 0 < (fI v₀.1 w.1).det then false else true) = false) ↔ _
    constructor
    ·rintro ⟨_, h2⟩; split_ifs at h2 with hp; exact hp
    ·intro hp; exact ⟨sq_pos_of_pos hp, if_pos hp⟩
   exact (by
    have ho : IsOpen { w : Stiefel d | 0 < (fI v₀.1 w.1).det } := isOpen_lt cCt hcont_det
    rwa [← this] at ho)
  have hneg_open : IsOpen { e : BSO d | e ∈ src ∧ sgnBSO e = true } := by
   refine isOpen_coinduced.2 ?_
   have : (@Quotient.mk' (Stiefel d) (sE d)) ⁻¹' { e : BSO d | e ∈ src ∧ sgnBSO e = true } =
     {w : Stiefel d | (fI v₀.1 w.1).det < 0 } := by
    ext w
    change (0 < (fI v₀.1 w.1).det ^ 2 ∧ (if 0 < (fI v₀.1 w.1).det then false else true) = true) ↔ _
    constructor
    ·rintro ⟨h1, h2⟩
     split_ifs at h2 with hp
     have hne : (fI v₀.1 w.1).det ≠ 0 := fun hz => by simp [hz] at h1
     exact lt_of_le_of_ne (not_lt.1 hp) hne
    ·intro hn; exact ⟨sq_pos_of_neg hn, if_neg (not_lt.2 (le_of_lt hn))⟩
   exact (by
    have ho : IsOpen { w : Stiefel d | (fI v₀.1 w.1).det < 0 } := isOpen_lt hcont_det cCt
    rwa [← this] at ho)
  rw [isOpen_induced_iff]
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
  ·refine ⟨Set.univ, isOpen_univ, Set.ext fun ⟨e, _⟩ => ⟨fun _ => ?_, fun _ => trivial⟩⟩
   show sgnBSO e ∈ B; cases sgnBSO e; exact hf; exact ht
  ·refine ⟨{ e | e ∈ src ∧ sgnBSO e = false }, hpos_open, Set.ext fun ⟨e, he⟩ => ?_⟩
   show (e ∈ src ∧ sgnBSO e = false) ↔ sgnBSO e ∈ B
   cases hs : sgnBSO e
   ·exact ⟨fun _ => hf, fun _ => ⟨he, rfl⟩⟩
   ·exact ⟨fun h => Bool.noConfusion h.2, fun h => (ht h).elim⟩
  ·refine ⟨{ e | e ∈ src ∧ sgnBSO e = true }, hneg_open, Set.ext fun ⟨e, he⟩ => ?_⟩
   show (e ∈ src ∧ sgnBSO e = true) ↔ sgnBSO e ∈ B
   cases hs : sgnBSO e
   ·exact ⟨fun h => Bool.noConfusion h.2, fun h => (hf h).elim⟩
   ·exact ⟨fun _ => ht, fun _ => ⟨he, rfl⟩⟩
  ·refine ⟨∅, isOpen_empty, Set.ext fun ⟨e, _⟩ => ⟨False.elim, fun h => ?_⟩⟩
   change sgnBSO e ∈ B at h; cases hs : sgnBSO e <;> rw [hs] at h
   ·exact hf h
   ·exact ht h
 let invF : BO d × Bool → BSO d := fun q =>
  if hW : q.1 ∈ U then match q.2 with
   | false => sec ⟨q.1, hW⟩
   | true => (bO hd).inv (sec ⟨q.1, hW⟩)
  else Quotient.mk (sE d) v₀
 have hinvF_cont : ContinuousOn invF (U ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : ↥(U ×ˢ (Set.univ : Set Bool)) → BSO d := fun z =>
   match z.1.2 with
   | false => sec ⟨z.1.1, z.2.1⟩
   | true => (bO hd).inv (sec ⟨z.1.1, z.2.1⟩)
  have hg : Continuous g := by
   have hu : Continuous fun z : ↥(U ×ˢ (Set.univ : Set Bool)) =>
     (⟨z.1.1, z.2.1⟩ : ↥U) :=
    Continuous.subtype_mk (cF1.comp csv) _
   refine continuous_iff_continuousAt.2 fun z => ?_
   cases hb : z.1.2 with
   | false =>
    have hopen : IsOpen { z' : ↥(U ×ˢ (Set.univ : Set Bool)) | z'.1.2 = false } := (isOpen_discrete {false}).preimage (cS2.comp csv)
    refine (sec.continuous.comp hu).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hb] with z' hz'
    change sec ⟨z'.1.1, z'.2.1⟩ = g z'; simp [g, hz']
   | true =>
    have hopen : IsOpen { z' : ↥(U ×ˢ (Set.univ : Set Bool)) | z'.1.2 = true } := (isOpen_discrete {true}).preimage (cS2.comp csv)
    refine (((bO hd).inv.continuous.comp sec.continuous).comp hu).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hb] with z' hz'
    change (boOrientCover hd).inv (sec ⟨z'.1.1, z'.2.1⟩) = g z'; simp [g, hz']
  exact hg.congr fun z => show g z = invF z.1 by have hi : invF z.1 = _ := dif_pos z.2.1; rw [hi]
 have hsec_proj : ∀ W : ↥U, p (sec W) = W.1 := by
  rintro ⟨W, hW⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep W
  exact Quotient.sound (hgs_span ⟨_, hW⟩)
 let triv : Trivialization Bool p :=
  {toFun := fun e => (p e, sgnBSO e)
   invFun := invF
   source := src
   target := U ×ˢ Set.univ
   map_source' := fun _ he => ⟨he, trivial⟩
   map_target' := fun q hq => by
    change p (invF q) ∈ U
    have hi : invF q = _ := dif_pos hq.1; change p (invF q) ∈ U; rw [hi]
    cases q.2
    ·rw [hsec_proj]; exact hq.1
    ·exact ((bO hd).proj_inv (sec ⟨q.1, hq.1⟩)).trans ((hsec_proj ⟨q.1, hq.1⟩).trans rfl) ▸ hq.1
   left_inv' := fun e he => by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep e
    have hW : p (Quotient.mk (sE d) w) ∈ U := he
    let g := gsFrame ⟨p (Quotient.mk (sE d) w), hW⟩
    have hspan : frameSpan g = frameSpan w := hgs_span ⟨_, hW⟩
    have hgpos : 0 < (fI v₀.1 g.1).det := hgs_pos ⟨_, hW⟩
    have hm := fIM v₀.1 g w.1 fun j => hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩
    have hne0 : (fI v₀.1 w.1).det ≠ 0 := fun hz => by
     change 0 < (fI v₀.1 w.1).det ^ 2 at hW; simp [hz] at hW
    have hi : invF (p (Quotient.mk (sE d) w), sgnBSO (Quotient.mk (sE d) w)) = _ := dif_pos hW
    change invF _ = _; rw [hi]
    change (match if 0 < (fI v₀.1 w.1).det then false else true with
     | false => Quotient.mk (sE d) g
     | true => Quotient.mk (sE d) (stiefelFlip hd g)) =
     Quotient.mk (sE d) w
    split_ifs with hwpos
    ·refine Quotient.sound ((bS g w).2 ⟨hspan, ?_⟩)
     rw [hm, Matrix.det_mul] at hwpos
     exact pos_of_mul_pos_right hwpos (le_of_lt hgpos)
    ·have hwneg : (fI v₀.1 w.1).det < 0 := lt_of_le_of_ne (not_lt.1 hwpos) hne0
     have hgw_neg : (fI g.1 w.1).det = -1 := by
      rcases fI1 hspan with h1 | hm1
      ·exfalso; rw [hm, Matrix.det_mul, h1, mul_one] at hwneg; linarith
      ·exact hm1
     rcases hfib (Quotient.mk (sE d) g) (Quotient.mk (sE d) w) (Quotient.sound hspan) with heq | hinv
     ·exfalso
      have := ((bS g w).1 (Quotient.exact heq.symm)).2
      linarith
     ·exact hinv.symm
   right_inv' := fun ⟨W, b⟩ hq => by
    have hi : invF (W, b) = _ := dif_pos hq.1
    change (p (invF (W, b)), sgnBSO (invF (W, b))) = (W, b); rw [hi]
    have hgpos := hgs_pos ⟨W, hq.1⟩
    cases b
    ·refine Prod.ext (hsec_proj ⟨W, hq.1⟩) ?_
     change (if 0 < (fI v₀.1 (gsFrame ⟨W, hq.1⟩).1).det then false else true) = false
     rw [if_pos hgpos]
    ·refine Prod.ext (((bO hd).proj_inv _).trans (hsec_proj ⟨W, hq.1⟩)) ?_
     change (if 0 < (fI v₀.1 (stiefelFlip hd (gsFrame ⟨W, hq.1⟩)).1).det then false else true) = true
     rw [fI2 hd, if_neg (by linarith)]
   open_source := hsrc_open
   open_target := hUopen.prod isOpen_univ
   continuousOn_toFun := p.continuous.continuousOn.prodMk hsgn_cont
   continuousOn_invFun := hinvF_cont
   baseSet := U
   open_baseSet := hUopen
   source_eq := rfl
   target_eq := rfl
   proj_toFun := fun _ _ => rfl }
 let W0 : BO d := Quotient.mk (bE d) v₀
 let eFib : Bool ≃ ↥(p ⁻¹' ({W0} : Set (BO d))) :=
  {toFun := fun b => ⟨invF (W0, b), by
    have h := triv.right_inv (x := (W0, b)) ⟨hW₀U, trivial⟩
    exact (Prod.mk.inj h).1⟩
   invFun := fun z => sgnBSO z.1
   left_inv := fun b => (Prod.mk.inj (triv.right_inv (x := (W0, b)) ⟨hW₀U, trivial⟩)).2
   right_inv := fun z => Subtype.ext <| by
    have hz : p z.1 = W0 := z.2
    have hmemz : z.1 ∈ src := by change p z.1 ∈ U; rw [hz]; exact hW₀U
    have h := triv.left_inv (x := z.1) hmemz
    change invF (p z.1, sgnBSO z.1) = z.1 at h
    rwa [hz] at h }
 have : DiscreteTopology ↥(p ⁻¹' ({W0} : Set (BO d))) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun z => ?_
  let b := sgnBSO z.1
  have hzb : z = eFib b := (eFib.right_inv z).symm
  rw [hzb]
  have hO : IsOpen (src ∩ sgnBSO ⁻¹' ({b} : Set Bool)) := hsgn_cont.isOpen_inter_preimage hsrc_open (isOpen_discrete {b})
  refine isOpen_induced_iff.2 ⟨_, hO, ?_⟩
  ext w; simp only [Set.mem_singleton_iff]
  constructor
  ·rintro ⟨_, hwb⟩
   rw [← hwb]; exact (eFib.right_inv w).symm
  ·rintro rfl
   have hpw : p (eFib b).1 = W0 := (eFib b).2
   exact ⟨by change p (eFib b).1 ∈ U; rw [hpw]; exact hW₀U, eFib.left_inv b⟩
 let eFibH : Bool ≃ₜ ↥(p ⁻¹' ({W0} : Set (BO d))) := ⟨eFib, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
 exact IsEvenlyCovered.of_trivialization (t := triv.transFiberHomeomorph eFibH) hW₀U
lemma bSo (v w : Stiefel 1) : (sE 1).r v w ↔ v = w := by
 refine ⟨fun ⟨A, hdet, hA⟩ => ?_, fun h => h ▸ (sE 1).iseqv.refl v⟩
 have hpos : 0 < A 0 0 := by simpa [Matrix.det_fin_one] using hdet
 have hw0 : w.1 0 = A 0 0 • v.1 0 := by simpa using hA 0
 have hnorm : |A 0 0| = 1 := by
  have := congrArg norm hw0
  rw [w.2.1 0, norm_smul, v.2.1 0, mul_one, Real.norm_eq_abs] at this
  exact this.symm
 have hA1 : A 0 0 = 1 := by rw [abs_of_pos hpos] at hnorm; exact hnorm
 refine Subtype.ext (funext fun i => ?_); fin_cases i
 change v.1 0 = w.1 0; rw [hw0, hA1, one_smul]
def uT (u : HB) (hu : ‖u‖ = 1) : Stiefel 1 := ⟨fun _ => u, ⟨fun _ => hu, fun {i j} hij => (hij (Subsingleton.elim i j)).elim⟩⟩
def hSF (u : HB) : ℕ → ℝ
 | 0 => 0
 | m + 1 => u m
def hS0 (u : HB) : HB := ⟨hSF u, by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem := (memℓp_gen_iff h2pos).1 u.2
  refine (memℓp_gen_iff h2pos).2 ?_
  exact (summable_nat_add_iff (f := fun k : ℕ =>
   ‖hSF u k‖ ^ (2 : ENNReal).toReal) 1).1 hmem⟩
lemma hSn (u : HB) : ‖hS0 u‖ = ‖u‖ := by
 have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (hS0 u)
 have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u
 simp only [ENNReal.toReal_ofNat] at h1 h2
 have hsum : (∑' k : ℕ, ‖(hS0 u : ℕ → ℝ) k‖ ^ (2 : ℝ)) = ∑' m : ℕ, ‖(u : ℕ → ℝ) m‖ ^ (2 : ℝ) := by
  have hs : Summable fun k : ℕ => ‖(hS0 u : ℕ → ℝ) k‖ ^ (2 : ℝ) := by
   have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1 (hS0 u).2
   simpa using hm
  rw [hs.tsum_eq_zero_add]
  have hz : ‖(hS0 u : ℕ → ℝ) 0‖ ^ (2 : ℝ) = 0 := by
   change ‖(0 : ℝ)‖ ^ (2 : ℝ) = 0; norm_num
  rw [hz, zero_add]; rfl
 have hsq : ‖hS0 u‖ ^ 2 = ‖u‖ ^ 2 := by
  have : ‖hS0 u‖ ^ (2 : ℝ) = ‖u‖ ^ (2 : ℝ) := h1.trans (hsum.trans h2.symm)
  simpa [Real.rpow_two] using this
 exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
lemma hSl : Continuous (hS0 : HB → HB) := by
 let L : HB →ₗ[ℝ] HB :=
  {toFun := hS0
   map_add' := fun u v => lp.ext (funext fun k => by rw [lp.coeFn_add]; cases k <;> [exact (zero_add 0).symm; rfl])
   map_smul' := fun r u => lp.ext (funext fun k => by rw [lp.coeFn_smul]; cases k <;> [exact (smul_zero r).symm; rfl]) }
 let hli : HB →ₗᵢ[ℝ] HB :=
  {toLinearMap := L, norm_map' := hSn }
 exact hli.continuous
lemma bOc :
  let e0 : BSO 1 := Quotient.mk (sE 1) (uT (hBV 0) (hB0 0))
  ∃ H : C(BSO 1 × Set.Icc (0 : ℝ) 1, BSO 1), (∀ e, H (e, ⟨0, by norm_num⟩) = e0) ∧ (∀ e, H (e, ⟨1, by norm_num⟩) = e) := by
 let u0 := hBV 0
 let v0 := uT u0 (hB0 0)
 have hne1 : ∀ (v : Stiefel 1) (s : ℝ), 0 ≤ s → s ≤ 1 → (1 - s) • hS0 (v.1 0) + s • v.1 0 ≠ 0 := by
  intro v s hs0 hs1 hz
  by_cases hs1' : s = 1
  ·subst hs1'; simp at hz; have := v.2.1 0; simp [hz] at this
  ·by_cases hs0' : s = 0
   ·subst hs0'; simp at hz
    have h0 : ‖hS0 (v.1 0)‖ = 0 := by rw [hz, norm_zero]
    rw [hSn, v.2.1 0] at h0; norm_num at h0
   ·have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
    have h1s : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs1']
    have hcoord : ∀ k : ℕ, v.1 0 k = 0 := by
     intro k
     induction k with
     | zero =>
      have h0 := congrFun (congrArg Subtype.val hz) 0
      change (1 - s) * 0 + s * v.1 0 0 = 0 at h0
      nlinarith
     | succ k ih =>
      have hk := congrFun (congrArg Subtype.val hz) (k + 1)
      change (1 - s) * v.1 0 k + s * v.1 0 (k + 1) = 0 at hk
      rw [ih] at hk; nlinarith
    have hvz : v.1 0 = 0 := lp.ext (funext hcoord)
    have := v.2.1 0; simp [hvz] at this
 have hne2 : ∀ (v : Stiefel 1) (s : ℝ), 0 ≤ s → s ≤ 1 → (1 - s) • u0 + s • hS0 (v.1 0) ≠ 0 := by
  intro v s hs0 hs1 hz
  have horth : @inner ℝ HB _ u0 (hS0 (v.1 0)) = 0 := by
   unfold u0 hBV
   rw [lp.inner_single_left]; simp [hS0, hSF]
  have hnsq : ‖(1 - s) • u0 + s • hS0 (v.1 0)‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 := by
   rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
   have horth' : @inner ℝ HB _ (hS0 (v.1 0)) u0 = 0 := by
    rw [real_inner_comm]; exact horth
   rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hB0 0, hSn, v.2.1 0]
   ring
  rw [hz, norm_zero] at hnsq
  nlinarith [sq_nonneg (2 * s - 1)]
 let raw (v : Stiefel 1) (t : Set.Icc (0 : ℝ) 1) : HB := if t.1 ≤ 1 / 2 then (1 - 2 * t.1) • u0 + (2 * t.1) • hS0 (v.1 0) else (2 - 2 * t.1) • hS0 (v.1 0) + (2 * t.1 - 1) • v.1 0
 have hraw_ne : ∀ v t, raw v t ≠ 0 := by
  intro v t; dsimp [raw]
  split_ifs with ht
  ·exact hne2 v (2 * t.1) (by linarith [t.2.1]) (by linarith)
  ·have h1 := hne1 v (2 * t.1 - 1) (by linarith) (by linarith [t.2.2])
   have h2 : 2 - 2 * t.1 = 1 - (2 * t.1 - 1) := by ring
   rw [h2]; exact h1
 have hraw_cont : Continuous fun z : Stiefel 1 × Set.Icc (0 : ℝ) 1 => raw z.1 z.2 := by
  let C₁ : Set (Stiefel 1 × Set.Icc (0 : ℝ) 1) := { z | z.2.1 ≤ 1 / 2 }
  let C₂ : Set (Stiefel 1 × Set.Icc (0 : ℝ) 1) := { z | 1 / 2 ≤ z.2.1 }
  have ht : Continuous fun z : Stiefel 1 × Set.Icc (0 : ℝ) 1 => z.2.1 := csv.comp cS2
  have hv : Continuous fun z : Stiefel 1 × Set.Icc (0 : ℝ) 1 => z.1.1 0 := (continuous_apply 0).comp (csv.comp cF1)
  let g₁ : Stiefel 1 × Set.Icc (0 : ℝ) 1 → HB := fun z =>
   (1 - 2 * z.2.1) • u0 + (2 * z.2.1) • hS0 (z.1.1 0)
  let g₂ : Stiefel 1 × Set.Icc (0 : ℝ) 1 → HB := fun z =>
   (2 - 2 * z.2.1) • hS0 (z.1.1 0) + (2 * z.2.1 - 1) • z.1.1 0
  have hg₁ : Continuous g₁ := ((cCt.sub (cCt.mul ht)).smul cCt).add ((cCt.mul ht).smul (hSl.comp hv))
  have hg₂ : Continuous g₂ := ((cCt.sub (cCt.mul ht)).smul (hSl.comp hv)).add (((cCt.mul ht).sub cCt).smul hv)
  have hC₁ : IsClosed C₁ := isClosed_le ht cCt
  have hC₂ : IsClosed C₂ := isClosed_le cCt ht
  refine continuous_iff_isClosed.2 fun F hF => ?_
  have heq : (fun z => raw z.1 z.2) ⁻¹' F = (C₁ ∩ g₁ ⁻¹' F) ∪ (C₂ ∩ g₂ ⁻¹' F) := by
   ext z
   simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, C₁, C₂, Set.mem_ofPred_eq]
   by_cases h1 : z.2.1 ≤ 1 / 2
   ·by_cases h2 : (1 : ℝ) / 2 ≤ z.2.1
    ·have hmid : z.2.1 = 1 / 2 := le_antisymm h1 h2
     have hag : g₁ z = g₂ z := by simp [g₁, g₂, hmid]; norm_num
     dsimp only [raw]; rw [if_pos h1]
     exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => h.elim And.right fun h' => by show g₁ z ∈ F; rw [hag]; exact h'.2⟩
    ·dsimp only [raw]; rw [if_pos h1]
     exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => h.elim And.right fun h' => (h2 h'.1).elim⟩
   ·have h2 : (1 : ℝ) / 2 ≤ z.2.1 := le_of_not_ge h1
    dsimp only [raw]; rw [if_neg h1]
    exact ⟨fun h => Or.inr ⟨h2, h⟩, fun h => h.elim (fun h' => (h1 h'.1).elim) And.right⟩
  rw [heq]
  exact (hC₁.inter (hF.preimage hg₁)).union (hC₂.inter (hF.preimage hg₂))
 let normRaw : C(Stiefel 1 × Set.Icc (0 : ℝ) 1, Stiefel 1) := ⟨fun z => uT (‖raw z.1 z.2‖⁻¹ • raw z.1 z.2) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hraw_ne z.1 z.2))]),
   Continuous.subtype_mk (continuous_pi fun _ =>
    (hraw_cont.norm.inv₀ fun z => norm_ne_zero_iff.2 (hraw_ne z.1 z.2)).smul hraw_cont) _⟩
 let unquot : BSO 1 → Stiefel 1 := Quotient.lift id fun v w h => (bSo v w).1 h
 have hunquot : Continuous unquot := continuous_id.quotient_lift _
 refine ⟨⟨fun z => Quotient.mk (sE 1) (normRaw (unquot z.1, z.2)), continuous_coinduced_rng.comp (normRaw.continuous.comp (hunquot.comp cF1 |>.prodMk cS2))⟩, ?_, ?_⟩
 ·intro e
  refine Quotient.inductionOn e fun v => congrArg (Quotient.mk (sE 1)) ?_
  apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  change (‖raw v ⟨0, _⟩‖⁻¹ • raw v ⟨0, _⟩) m = u0 m
  have hr : raw v ⟨0, by norm_num⟩ = u0 := by simp [raw]
  rw [hr, hB0 0, inv_one, one_smul]
 ·intro e
  refine Quotient.inductionOn e fun v => congrArg (Quotient.mk (sE 1)) ?_
  apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  change (‖raw v ⟨1, _⟩‖⁻¹ • raw v ⟨1, _⟩) m = v.1 0 m
  have hr : raw v ⟨1, by norm_num⟩ = v.1 0 := by norm_num [raw]
  rw [hr, v.2.1 0, inv_one, one_smul]
lemma eUw :
  (∃! w1One : TH (bO (d := 1) le_rfl) 1 ℤ, w1One ≠ 0) ∧ ∀ w1One : TH (bO (d := 1) le_rfl) 1 ℤ, w1One ≠ 0 → w1One = tC6 (bO (d := 1) le_rfl) (bOC le_rfl) := by
 let P := bO (d := 1) le_rfl
 have hfree := bOC (d := 1) le_rfl
 let τ := tC6 P hfree
 let u0 := hBV 0
 let u1 := hBV 1
 let e0 : BSO 1 := Quotient.mk (sE 1) (uT u0 (hB0 0))
 have hsemi_norm : ∀ θ : ℝ, ‖Real.cos θ • u0 + Real.sin θ • u1‖ = 1 := by
  intro θ
  have horth : @inner ℝ HB _ u0 u1 = 0 := by
   simp [u0, u1, hB2]
  have hsq : ‖Real.cos θ • u0 + Real.sin θ • u1‖ ^ 2 = 1 := by
   rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
   have horth' : @inner ℝ HB _ u1 u0 = 0 := by rw [real_inner_comm]; exact horth
   have hn0 : ‖u0‖ = 1 := hB0 0
   have hn1 : ‖u1‖ = 1 := hB0 1
   rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn0, hn1]
   nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (Real.cos θ • u0 + Real.sin θ • u1)]
 let semi : C(SD 1, BSO 1) := ⟨fun t =>
   let θ := Real.pi * t 1
   Quotient.mk (sE 1) (uT (Real.cos θ • u0 + Real.sin θ • u1) (hsemi_norm θ)),
   continuous_coinduced_rng.comp (Continuous.subtype_mk (continuous_pi fun _ =>
    let hθ : Continuous fun t : SD 1 => Real.pi * t 1 := cCt.mul ((continuous_apply 1).comp csv)
    ((Real.continuous_cos.comp hθ).smul cCt).add ((Real.continuous_sin.comp hθ).smul cCt)) _)⟩
 have hsemi0 : semi (sV 0) = e0 := by
  change Quotient.mk (sE 1) _ = e0
  congr 1; apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  simp [uT, sVv]
 have hsemi1 : semi (sV 1) = P.inv e0 := by
  change Quotient.mk (sE 1) _ = Quotient.mk (sE 1) _
  congr 1; apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  simp [uT, sVv, stiefelFlip]
 have htau_ne : τ ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ := (tCe (tC4 P hfree)).1 h0
  have heval := congrFun (congrArg Subtype.val hf) semi
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • f.1 (semi.comp (xF i))) = (tC0 P hfree).1 semi at heval
  let pt0 (e : BSO 1) : C(SD 0, BSO 1) := ContinuousMap.const _ e
  have hc0 : semi.comp (xF 0) = P.inv.comp (pt0 e0) := by
   ext t; change semi (xF 0 t) = P.inv e0
   have ht : xF 0 t = sV 1 := by
    have ht0 : t 0 = 1 := by simp
    ext j; fin_cases j <;> simp [sFv, sVv, ht0]
   rw [ht, hsemi1]
  have hc1 : semi.comp (xF 1) = pt0 e0 := by
   ext t; change semi (xF 1 t) = e0
   have ht : xF 1 t = sV 0 := by
    have ht0 : t 0 = 1 := by simp
    ext j; fin_cases j <;> simp [sFv, sVv, ht0]
   rw [ht, hsemi0]
  rw [Fin.sum_univ_two, hc0, hc1, f.2 (pt0 e0)] at heval
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at heval
  have h2 := congrArg (2 * ·) heval
  rw [tm P hfree semi] at h2
  change _ = eS1 P (semi (sV 1)) - eS1 P (semi (sV 0)) at h2
  have hs0' : eS1 P (semi (sV 0)) = eS1 P e0 := congrArg (eS1 P) hsemi0
  have hs1' : eS1 P (semi (sV 1)) = -eS1 P e0 := (congrArg (eS1 P) hsemi1).trans (eSi P hfree e0)
  rw [hs0', hs1'] at h2
  rcases eSp P e0 with he | he <;> (rw [he] at h2; omega)
 obtain ⟨H, hH0, hH1⟩ := bOc
 let conePath (e : BSO 1) : C(SD 1, BSO 1) := ⟨fun t => H (e, ⟨t 1, t.2.1 1, by
    have h1 := t.2.2; rw [Fin.sum_univ_two] at h1; have h0 := t.2.1 0; change 0 ≤ t.1 0 at h0; change t.1 0 + t.1 1 = 1 at h1; exact (by linarith : t.1 1 ≤ 1)⟩),
   H.continuous.comp ((cCt).prodMk (Continuous.subtype_mk ((continuous_apply 1).comp csv) _))⟩
 have hcone_eval : ∀ (c : ↥(TwistedCocycle P 1 ℤ)) (γ : C(SD 1, BSO 1)), c.1.1 γ = c.1.1 (conePath (γ (sV 1))) - c.1.1 (conePath (γ (sV 0))) := by
  intro c γ
  let bigF : SD 2 → BSO 1 := fun s =>
   let r := s 1 + s 2
   if hr : r = 0 then e0
   else have hrpos : 0 < r := lt_of_le_of_ne (add_nonneg (s.2.1 1) (s.2.1 2)) (Ne.symm hr)
    have hr1 : r ≤ 1 := by
     have h1 := s.2.2; rw [Fin.sum_univ_three] at h1; have h0 : 0 ≤ s.1 0 := s.2.1 0; exact (by linarith : s.1 1 + s.1 2 ≤ 1)
    let u : StdSimplex 1 := ⟨fun i => if i = 0 then s 1 / r else s 2 / r, ⟨fun i => by dsimp; split_ifs <;> exact div_nonneg (s.2.1 _) hrpos.le,
      by rw [Fin.sum_univ_two]; dsimp; rw [← add_div, div_self hr]⟩⟩
    H (γ u, ⟨r, hrpos.le, hr1⟩)
  have hbigScont : Continuous bigF := by
   rw [continuous_iff_continuousAt]
   intro s₀
   by_cases hr0 : s₀ 1 + s₀ 2 = 0
   ·
    rw [continuousAt_def]
    intro V hV
    have hV' : e0 ∈ V := by simpa [bigF, dif_pos hr0] using mem_of_mem_nhds hV
    obtain ⟨V₀, hV₀sub, hV₀open, hbigV₀⟩ := mem_nhds_iff.1 hV
    have he0V₀ : e0 ∈ V₀ := by simpa [bigF, hr0] using hbigV₀
    let g : SD 1 × Set.Icc (0 : ℝ) 1 → BSO 1 := fun z => H (γ z.1, z.2)
    have hg : Continuous g := H.continuous.comp ((γ.continuous.comp cF1).prodMk cS2)
    have hslice : ∀ u : SD 1, ∃ (Wu : Set (SD 1)) (δu : ℝ), IsOpen Wu ∧ u ∈ Wu ∧ 0 < δu ∧ ∀ u' ∈ Wu, ∀ r : Set.Icc (0 : ℝ) 1, r.1 < δu → g (u', r) ∈ V₀ := by
     intro u
     have hmem : (u, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ g ⁻¹' V₀ := by
      show H (γ u, ⟨0, by norm_num⟩) ∈ V₀; rw [hH0]; exact he0V₀
     obtain ⟨Wu, Ru, hWu, hRu, huW, h0R, hsub⟩ := isOpen_prod_iff.1 (hV₀open.preimage hg) u ⟨0, by norm_num⟩ hmem
     obtain ⟨δu, hδu, hball⟩ := Metric.isOpen_iff.1 hRu ⟨0, by norm_num⟩ h0R
     refine ⟨Wu, δu, hWu, huW, hδu, fun u' hu' r hr => hsub ⟨hu', hball ?_⟩⟩
     rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg r.2.1]
     exact hr
    choose Wu δu hWu huW hδu hsub using hslice
    obtain ⟨F, hcov⟩ := isCompact_univ.elim_finite_subcover Wu hWu fun u _ => Set.mem_iUnion.2 ⟨u, huW u⟩
    have hFne : F.Nonempty := by
     obtain ⟨u, hu⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ (sV 0)))
     exact ⟨u, hu.1⟩
    let δ := F.inf' hFne δu
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hFne).2 fun u _ => hδu u
    have hr_cont : Continuous fun s : SD 2 => s 1 + s 2 := ((continuous_apply 1).comp csv).add ((continuous_apply 2).comp csv)
    have hev : ∀ᶠ s : SD 2 in nhds s₀, s 1 + s 2 < δ := (isOpen_lt hr_cont cCt).mem_nhds (by change s₀ 1 + s₀ 2 < δ; linarith)
    filter_upwards [hev] with s hs
    apply hV₀sub
    dsimp only [bigF]
    by_cases hr : s 1 + s 2 = 0
    ·rw [dif_pos hr]; exact he0V₀
    ·rw [dif_neg hr]
     have hrp : 0 < s 1 + s 2 := lt_of_le_of_ne (add_nonneg (s.2.1 1) (s.2.1 2)) (Ne.symm hr)
     let us : StdSimplex 1 := ⟨fun i => if i = 0 then s 1 / (s 1 + s 2) else s 2 / (s 1 + s 2), ⟨fun i => by dsimp; split_ifs <;> exact div_nonneg (s.2.1 _) hrp.le,
       by rw [Fin.sum_univ_two]; dsimp; rw [← add_div, div_self hr]⟩⟩
     obtain ⟨u, huF, huWu⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ us))
     exact hsub u us huWu ⟨s 1 + s 2, hrp.le, by
      have h1 := s.2.2; rw [Fin.sum_univ_three] at h1; have h0 : 0 ≤ s.1 0 := s.2.1 0
      exact (by linarith : s.1 1 + s.1 2 ≤ 1)⟩ (show s 1 + s 2 < δu u from lt_of_lt_of_le hs (Finset.inf'_le δu huF))
   ·have hr_cont : Continuous fun s : SD 2 => s 1 + s 2 := ((continuous_apply 1).comp csv).add ((continuous_apply 2).comp csv)
    let Upos : Set (SD 2) := { s | s 1 + s 2 ≠ 0 }
    have hUopen : IsOpen Upos := isOpen_ne_fun hr_cont cCt
    let loc : ↥Upos → BSO 1 := fun s =>
     let r := s.1 1 + s.1 2
     have hrpos : 0 < r := lt_of_le_of_ne (add_nonneg (s.1.2.1 1) (s.1.2.1 2)) s.2.symm
     have hr1 : r ≤ 1 := by
      have h1 := s.1.2.2; rw [Fin.sum_univ_three] at h1; have h0 : 0 ≤ s.1.1 0 := s.1.2.1 0; exact (by linarith : s.1.1 1 + s.1.1 2 ≤ 1)
     H (γ ⟨fun i => if i = 0 then s.1 1 / r else s.1 2 / r, ⟨fun i => by dsimp; split_ifs <;> exact div_nonneg (s.1.2.1 _) hrpos.le,
        by rw [Fin.sum_univ_two]; dsimp; rw [← add_div, div_self s.2]⟩⟩,
      ⟨r, hrpos.le, hr1⟩)
    have hloc : Continuous loc := by
     have hs1 : Continuous fun s : ↥Upos => s.1 1 := (continuous_apply 1).comp (csv.comp csv)
     have hs2 : Continuous fun s : ↥Upos => s.1 2 := (continuous_apply 2).comp (csv.comp csv)
     have hr : Continuous fun s : ↥Upos => s.1 1 + s.1 2 := hs1.add hs2
     refine H.continuous.comp ((γ.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)).prodMk (Continuous.subtype_mk hr _))
     split_ifs
     ·exact hs1.div hr fun s => s.2
     ·exact hs2.div hr fun s => s.2
    have hca : ContinuousOn bigF Upos := continuousOn_iff_continuous_domRestrict.2 (hloc.congr fun s => show loc s = bigF s.1 by dsimp [bigF, loc]; rw [dif_neg s.2])
    exact hca.continuousAt (hUopen.mem_nhds hr0)
  let bigSmap : C(SD 2, BSO 1) := ⟨bigF, hbigScont⟩
  have hf0 : bigSmap.comp (xF 0) = γ := by
   ext t
   have h1 : simplexFace (0 : Fin 3) t 1 = t 0 := by simp [sFv]
   have h2 : simplexFace (0 : Fin 3) t 2 = t 1 := by simp [sFv]
   have hr : t 0 + t 1 = 1 := by have h1 := t.2.2; rwa [Fin.sum_univ_two] at h1
   change bigF (xF 0 t) = γ t
   dsimp [bigF]
   have hr' : xF (0 : Fin 3) t 1 + xF (0 : Fin 3) t 2 = 1 := by
    rw [h1, h2, hr]
   have hne : xF (0 : Fin 3) t 1 + xF (0 : Fin 3) t 2 ≠ 0 := by linarith
   rw [dif_neg hne]
   have hu : (⟨fun i : Fin 2 =>
     if i = 0 then xF (0 : Fin 3) t 1 / (xF (0 : Fin 3) t 1 + xF (0 : Fin 3) t 2)
     else xF (0 : Fin 3) t 2 / (xF (0 : Fin 3) t 1 + xF (0 : Fin 3) t 2), by
      refine ⟨fun i => ?_, ?_⟩
      ·dsimp; split_ifs <;> rw [hr', div_one] <;> [rw [h1]; rw [h2]] <;> exact t.2.1 _
      ·rw [Fin.sum_univ_two]; dsimp; rw [hr', div_one, div_one, h1, h2, hr]⟩ : StdSimplex 1) = t := by
    refine Subtype.ext (funext fun i => ?_); fin_cases i <;> (dsimp; rw [hr', div_one]) <;> [exact h1; exact h2]
   have hs : (⟨xF (0 : Fin 3) t 1 + xF (0 : Fin 3) t 2,
     by linarith, by linarith⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ :=
    Subtype.ext hr'
   rw [hu, hs, hH1]
  have hf1 : bigSmap.comp (xF 1) = conePath (γ (sV 1)) := by
   ext t
   have h1 : simplexFace (1 : Fin 3) t 1 = 0 := by simp [sFv]
   have h2 : simplexFace (1 : Fin 3) t 2 = t 1 := by simp [sFv]
   change bigF (xF 1 t) = conePath (γ (sV 1)) t
   dsimp [bigF, conePath]
   by_cases ht1 : t 1 = 0
   ·have hr : xF (1 : Fin 3) t 1 + xF (1 : Fin 3) t 2 = 0 := by
     rw [h1, h2, ht1, add_zero]
    rw [dif_pos hr]
    have hs : (⟨t 1, t.2.1 1, by
      have := t.2.2; rw [Fin.sum_univ_two] at this; linarith [t.2.1 0]⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext ht1
    rw [hs, hH0]
   ·have hr : xF (1 : Fin 3) t 1 + xF (1 : Fin 3) t 2 = t 1 := by
     rw [h1, h2, zero_add]
    have hne : xF (1 : Fin 3) t 1 + xF (1 : Fin 3) t 2 ≠ 0 := by
     rw [hr]; exact ht1
    rw [dif_neg hne]
    congr 1
    ·apply Prod.ext
     ·refine congrArg γ (Subtype.ext (funext fun i => ?_)); fin_cases i <;> (dsimp [sV]; simp [h1, h2, div_self ht1])
     ·exact Subtype.ext hr
  have hf2 : bigSmap.comp (xF 2) = conePath (γ (sV 0)) := by
   ext t
   have h1 : simplexFace (2 : Fin 3) t 1 = t 1 := by simp [sFv]
   have h2 : simplexFace (2 : Fin 3) t 2 = 0 := by simp [sFv]
   change bigF (xF 2 t) = conePath (γ (sV 0)) t
   dsimp [bigF, conePath]
   by_cases ht1 : t 1 = 0
   ·have hr : xF (2 : Fin 3) t 1 + xF (2 : Fin 3) t 2 = 0 := by
     rw [h1, h2, ht1, add_zero]
    rw [dif_pos hr]
    have hs : (⟨t 1, t.2.1 1, by
      have := t.2.2; rw [Fin.sum_univ_two] at this; linarith [t.2.1 0]⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext ht1
    rw [hs, hH0]
   ·have hr : xF (2 : Fin 3) t 1 + xF (2 : Fin 3) t 2 = t 1 := by
     rw [h1, h2, add_zero]
    have hne : xF (2 : Fin 3) t 1 + xF (2 : Fin 3) t 2 ≠ 0 := by
     rw [hr]; exact ht1
    rw [dif_neg hne]
    apply congrArg H
    apply Prod.ext
    ·refine congrArg γ (Subtype.ext (funext fun i => ?_)); fin_cases i <;> (dsimp [sV]; simp [h1, h2, div_self ht1])
    ·exact Subtype.ext hr
  have hcoc : (tD P 1 ℤ c.1).1 bigSmap = 0 := congrFun (congrArg Subtype.val c.2) bigSmap
  change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • c.1.1 (bigSmap.comp (xF i))) = 0 at hcoc
  rw [Fin.sum_univ_three, hf0, hf1, hf2] at hcoc
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow, one_pow, one_smul, neg_one_smul] at hcoc
  linarith
 have hzero_of_even : ∀ c : ↥(TwistedCocycle P 1 ℤ), Even (c.1.1 (conePath (P.inv e0))) → twistedClass c = 0 := by
  intro c ⟨q, hq⟩
  have hFe0 : c.1.1 (conePath e0) = 0 := by
   have := hcone_eval c (conePath e0)
   have hv0 : conePath e0 (sV 0) = e0 := by
    change H (e0, ⟨0, _⟩) = e0; exact hH0 e0
   have hv1 : conePath e0 (sV 1) = e0 := by
    change H (e0, ⟨1, _⟩) = e0; exact hH1 e0
   rw [hv0, hv1, sub_self] at this; exact this
  have hsum : ∀ e : BSO 1, c.1.1 (conePath e) + c.1.1 (conePath (P.inv e)) = 2 * q := by
   intro e
   have h1 := hcone_eval c (P.inv.comp (conePath e))
   have hv0' : c.1.1 (conePath ((P.inv.comp (conePath e)) (sV 0))) = c.1.1 (conePath (P.inv e0)) := congrArg (fun z => c.1.1 (conePath z)) (show P.inv (H (e, ⟨0, _⟩)) = P.inv e0 from congrArg P.inv (hH0 e))
   have hv1' : c.1.1 (conePath ((P.inv.comp (conePath e)) (sV 1))) = c.1.1 (conePath (P.inv e)) := congrArg (fun z => c.1.1 (conePath z)) (show P.inv (H (e, ⟨1, _⟩)) = P.inv e from congrArg P.inv (hH1 e))
   have hinv : c.1.1 (P.inv.comp (conePath e)) = -c.1.1 (conePath e) := c.1.2 (conePath e)
   have heq1 : -c.1.1 (conePath e) = c.1.1 (conePath (P.inv e)) - (q + q) := by
    have ht := hinv.symm.trans h1
    have ha : c.1.1 (conePath ((P.inv.comp (conePath e)) (sV 1))) - c.1.1 (conePath ((P.inv.comp (conePath e)) (sV 0))) = c.1.1 (conePath (P.inv e)) - (q + q) := by
     rw [hv1', hv0', hq]
    exact ht.trans ha
   linarith
  let f : ↥(TK P 0 ℤ) := ⟨fun σ => c.1.1 (conePath (σ (sV 0))) - q, fun σ => by have hs := hsum (σ (sV 0)); change c.1.1 (conePath (P.inv (σ (sV 0)))) - q = -(c.1.1 (conePath (σ (sV 0))) - q); linarith⟩
  refine (tCe c).2 ⟨f, ?_⟩
  ext γ
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • f.1 (γ.comp (xF i))) = c.1.1 γ
  rw [Fin.sum_univ_two, hcone_eval c γ]
  simp only [f, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ContinuousMap.comp_apply, sF0]
  have s0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have s1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  rw [s0, s1]; abel
 have htau_odd : ¬ Even ((tC4 P hfree).1.1 (conePath (P.inv e0))) := fun hev => htau_ne (hzero_of_even (tC4 P hfree) hev)
 have huniq : ∀ w : TH P 1 ℤ, w ≠ 0 → w = τ := by
  intro w hw
  obtain ⟨c, rfl⟩ := tCs w
  by_cases hev : Even (c.1.1 (conePath (P.inv e0)))
  ·exact (hw (hzero_of_even c hev)).elim
  ·have hdiff_ev : Even ((c - tC4 P hfree).1.1 (conePath (P.inv e0))) := by
    change Even (c.1.1 (conePath (P.inv e0)) - (tC4 P hfree).1.1 (conePath (P.inv e0)))
    exact (Int.not_even_iff_odd.1 hev).sub_odd (Int.not_even_iff_odd.1 htau_odd)
   exact sub_eq_zero.1 ((map_sub twistedClass c (tC4 P hfree)).symm.trans (hzero_of_even (c - tC4 P hfree) hdiff_ev))
 exact ⟨⟨τ, htau_ne, huniq⟩, huniq⟩
lemma stp {d : ℕ} (s : Fin d → ℕ) (hs : StrictMono s) (M : ℕ) (hM : ∀ k : Fin d, s k < M) :
  (∑ k : Fin d, 2 ^ (s k)) < 2 ^ M := by
 have hinj : Function.Injective s := hs.injective
 have hle : (∑ k : Fin d, 2 ^ (s k)) ≤ ∑ m ∈ Finset.range M, 2 ^ m := by
  rw [← Finset.sum_image (f := fun m => 2 ^ m) (fun a _ b _ h => hinj h)]
  refine Finset.sum_le_sum_of_subset fun m hm => ?_
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hm
  exact Finset.mem_range.2 (hM k)
 have hgeom : ∀ M : ℕ, (∑ m ∈ Finset.range M, 2 ^ m) < 2 ^ M := fun M => by
  induction M with
  | zero => norm_num
  | succ M ih => rw [Finset.sum_range_succ, Nat.pow_succ']; omega
 exact lt_of_le_of_lt hle (hgeom M)
lemma st : ∀ {d : ℕ} {s₁ s₂ : Fin d → ℕ}, StrictMono s₁ → StrictMono s₂ → (∑ k : Fin d, 2 ^ (s₁ k)) = (∑ k : Fin d, 2 ^ (s₂ k)) → s₁ = s₂
 | 0, s₁, s₂, _, _, _ => funext fun i => i.elim0
 | m + 1, s₁, s₂, hs₁, hs₂, heq => by
  let last : Fin (m + 1) := Fin.last m
  have hlast : s₁ last = s₂ last := by
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   ·have h1 : (∑ k : Fin (m + 1), 2 ^ (s₁ k)) < 2 ^ (s₂ last) := stp s₁ hs₁ (s₂ last) fun k =>
      lt_of_le_of_lt (hs₁.monotone (Fin.le_last k)) hlt
    have h2 : 2 ^ (s₂ last) ≤ ∑ k : Fin (m + 1), 2 ^ (s₂ k) := Finset.single_le_sum (f := fun k => 2 ^ _) (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
    omega
   ·have h1 : (∑ k : Fin (m + 1), 2 ^ (s₂ k)) < 2 ^ (s₁ last) := stp s₂ hs₂ (s₁ last) fun k =>
      lt_of_le_of_lt (hs₂.monotone (Fin.le_last k)) hgt
    have h2 : 2 ^ (s₁ last) ≤ ∑ k : Fin (m + 1), 2 ^ (s₁ k) := Finset.single_le_sum (f := fun k => 2 ^ _) (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
    omega
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
  have hinit : (∑ k : Fin m, 2 ^ (s₁ k.castSucc)) = ∑ k : Fin m, 2 ^ (s₂ k.castSucc) := by
   change (∑ k : Fin m, 2 ^ (s₁ k.castSucc)) + 2 ^ (s₁ last) = (∑ k : Fin m, 2 ^ (s₂ k.castSucc)) + 2 ^ (s₂ last) at heq
   rw [hlast] at heq; omega
  have heq_init := st (fun a b hab => hs₁ (Fin.castSucc_lt_castSucc_iff.2 hab)) (fun a b hab => hs₂ (Fin.castSucc_lt_castSucc_iff.2 hab)) hinit
  ext k
  refine Fin.lastCases hlast (fun i => congrFun heq_init i) k
lemma cb {d M : ℕ} (B : Matrix (Fin d) (Fin M) ℝ) : (B * B.transpose).det = ∑ s ∈ (Finset.univ : Finset (Fin d → Fin M)).filter StrictMono, (Matrix.of fun i j : Fin d => B i (s j)).det ^ 2 := by
 classical
 rw [Matrix.det_apply]
 have hexp : ∀ σ : Equiv.Perm (Fin d), (∏ i : Fin d, (B * B.transpose) (σ i) i) = ∑ f : Fin d → Fin M, ∏ i : Fin d, B (σ i) (f i) * B i (f i) := by
  intro σ
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact (Fintype.prod_sum (fun i k => B (σ i) k * B i k))
 simp_rw [hexp, Finset.smul_sum]
 rw [Finset.sum_comm]
 have hterm : ∀ f : Fin d → Fin M, (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, B (σ i) (f i) * B i (f i)) = (∏ i : Fin d, B i (f i)) * (Matrix.of fun i j : Fin d => B i (f j)).det := by
  intro f
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  simp only [Matrix.of_apply]; ring
 simp_rw [hterm]
 rw [← Finset.sum_filter_of_ne fun f _ hne => by
  by_contra hni
  apply hne
  obtain ⟨j₁, j₂, hfj, hjne⟩ := Function.not_injective_iff.1 hni
  have hdet0 : (Matrix.of fun i j : Fin d => B i (f j)).det = 0 := Matrix.det_zero_of_column_eq hjne (fun i => congrArg (B i) hfj)
  rw [hdet0, mul_zero]]
 let SM := (Finset.univ : Finset (Fin d → Fin M)).filter StrictMono
 have hdecomp : ∀ f : Fin d → Fin M, Function.Injective f → ∃! p : (Fin d → Fin M) × Equiv.Perm (Fin d), StrictMono p.1 ∧ f = p.1 ∘ p.2 := by
  intro f hf
  let img : Finset (Fin M) := Finset.univ.image f
  have hcard : img.card = d := by
   rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let iso : Fin d ≃o ↥img := img.orderIsoOfFin hcard
  let s : Fin d → Fin M := fun k => (iso k).1
  have hs : StrictMono s := fun a b hab => iso.strictMono hab
  have htau_fun : ∀ i : Fin d, ∃ k : Fin d, s k = f i := fun i => by
   let y : ↥img := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
   exact ⟨iso.symm y, congrArg Subtype.val (iso.apply_symm_apply y)⟩
  choose tf htf using htau_fun
  have htf_inj : Function.Injective tf := fun a b hab =>
   hf ((htf a).symm.trans ((congrArg s hab).trans (htf b)))
  let τ : Equiv.Perm (Fin d) := Equiv.ofBijective tf ((Fintype.bijective_iff_injective_and_card tf).2 ⟨htf_inj, rfl⟩)
  refine ⟨(s, τ), ⟨hs, funext fun i => (htf i).symm⟩, ?_⟩
  rintro ⟨s', τ'⟩ ⟨hs', hsf⟩
  have hst : ∀ i, s' (τ' i) = s (τ i) := fun i => (congrFun hsf i).symm.trans (htf i).symm
  have himg' : Finset.univ.image s' = Finset.univ.image s := by
   ext x
   simp only [Finset.mem_image, Finset.mem_univ, true_and]
   constructor
   ·rintro ⟨k, rfl⟩
    have := hst (τ'.symm k); rw [τ'.apply_symm_apply] at this
    exact ⟨τ (τ'.symm k), this.symm⟩
   ·rintro ⟨k, rfl⟩
    have := hst (τ.symm k); rw [τ.apply_symm_apply] at this
    exact ⟨τ' (τ.symm k), this⟩
  have hss' : s' = s := by
   have hrange : Set.range s' = Set.range s := by
    simpa [Finset.coe_image] using congrArg (fun t : Finset (Fin M) => (t : Set (Fin M))) himg'
   exact (StrictMono.range_inj hs' hs).1 hrange
  have hτeq : ∀ i, τ' i = τ i := fun i => hs.injective (by have h1 := hst i; rwa [hss'] at h1)
  exact Prod.ext hss' (Equiv.ext hτeq)
 have hgroup : ∑ s ∈ SM, (Matrix.of fun i j : Fin d => B i (s j)).det ^ 2 = ∑ p ∈ SM ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin d))), (∏ i : Fin d, B i (p.1 (p.2 i))) * (Matrix.of fun i j : Fin d => B i (p.1 (p.2 j))).det := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hperm_det : ∀ τ : Equiv.Perm (Fin d), (Matrix.of fun i j : Fin d => B i (s (τ j))).det = Equiv.Perm.sign τ • (Matrix.of fun i j : Fin d => B i (s j)).det := fun τ => by
   change ((Matrix.of fun i j : Fin d => B i (s j)).submatrix id τ).det = _
   rw [← Matrix.det_transpose, show ((Matrix.of fun i j : Fin d => B i (s j)).submatrix id τ).transpose = (Matrix.of fun i j : Fin d => B i (s j)).transpose.submatrix τ id from rfl, Matrix.det_permute, Matrix.det_transpose, Units.smul_def, zsmul_eq_mul]
  simp_rw [hperm_det]
  have hsum_tau : (∑ τ : Equiv.Perm (Fin d), (∏ i : Fin d, B i (s (τ i))) * (Equiv.Perm.sign τ • (Matrix.of fun i j : Fin d => B i (s j)).det)) = (∑ τ : Equiv.Perm (Fin d), Equiv.Perm.sign τ • ∏ i : Fin d, B i (s (τ i))) * (Matrix.of fun i j : Fin d => B i (s j)).det := by
   rw [Finset.sum_mul]
   refine Finset.sum_congr rfl fun τ _ => ?_
   simp only [Units.smul_def]; ring
  rw [hsum_tau, sq]
  congr 1
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin d => B i (s j)), Matrix.det_apply]; rfl
 rw [hgroup]
 symm
 refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
 ·rintro ⟨s, τ⟩ hp
  have hs : StrictMono s := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.injective.comp (Equiv.injective τ)⟩
 ·rintro ⟨s₁, τ₁⟩ hp₁ ⟨s₂, τ₂⟩ hp₂ heq
  have hs₁ : StrictMono s₁ := (Finset.mem_filter.1 (Finset.mem_product.1 hp₁).1).2
  have hs₂ : StrictMono s₂ := (Finset.mem_filter.1 (Finset.mem_product.1 hp₂).1).2
  exact (hdecomp (s₁ ∘ τ₁) (hs₁.injective.comp τ₁.injective)).unique ⟨hs₁, rfl⟩ ⟨hs₂, heq⟩
 ·intro f hf
  have hinj := (Finset.mem_filter.1 hf).2
  obtain ⟨⟨s, τ⟩, ⟨hs, rfl⟩, _⟩ := hdecomp f hinj
  exact ⟨(s, τ), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, Finset.mem_univ _⟩, rfl⟩
 ·rintro ⟨s, τ⟩ _; rfl
lemma pCa {d : ℕ} (v : Fin d → HB) {s : Fin d → ℕ} (hs : StrictMono s) : pluckerCoord v (∑ k : Fin d, 2 ^ (s k)) = (Matrix.of fun i j : Fin d => v i (s j)).det := by
 classical
 have hex : ∃ s' : Fin d → ℕ, StrictMono s' ∧ (∑ k : Fin d, 2 ^ (s' k)) = ∑ k, 2 ^ (s k) := ⟨s, hs, rfl⟩
 unfold pluckerCoord
 rw [dif_pos hex]
 obtain ⟨hs', heq⟩ := Classical.choose_spec hex
 rw [st hs' hs heq]
lemma pCs {d : ℕ} (v : Fin d → HB) (M : ℕ) : (∑ m ∈ Finset.range (2 ^ M), (pluckerCoord v m) ^ 2) = ((Matrix.of fun i (k : Fin M) => v i k.1) * (Matrix.of fun i (k : Fin M) => v i k.1).transpose).det := by
 classical
 rw [cb]
 let SM := (Finset.univ : Finset (Fin d → Fin M)).filter StrictMono
 let code : (Fin d → Fin M) → ℕ := fun s => ∑ k : Fin d, 2 ^ (s k).1
 have hzero : ∀ m ∈ Finset.range (2 ^ M), m ∉ SM.image code → (pluckerCoord v m) ^ 2 = 0 := by
  intro m hm hnot
  suffices pluckerCoord v m = 0 by rw [this, zero_pow (by norm_num)]
  unfold pluckerCoord
  split_ifs with hex
  ·exfalso
   obtain ⟨s, hs, rfl⟩ := hex
   have hltM : ∀ k : Fin d, s k < M := by
    intro k
    by_contra hge
    have hle : 2 ^ M ≤ 2 ^ (s k) := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hge)
    have hle2 : 2 ^ (s k) ≤ ∑ j : Fin d, 2 ^ (s j) := Finset.single_le_sum (f := fun j => 2 ^ (s j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have := Finset.mem_range.1 hm
    omega
   let sF : Fin d → Fin M := fun k => ⟨s k, hltM k⟩
   have hsF : StrictMono sF := fun a b hab => hs hab
   exact hnot (Finset.mem_image.2 ⟨sF, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsF⟩, rfl⟩)
  ·rfl
 have hsub : SM.image code ⊆ Finset.range (2 ^ M) := by
  intro m hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
  have hs' : StrictMono (fun k => (s k).1) := (Finset.mem_filter.1 hs).2
  exact Finset.mem_range.2 (stp _ hs' M fun k => (s k).2)
 rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
 ·refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : StrictMono (fun k => (s k).1) := (Finset.mem_filter.1 hs).2
  dsimp [code]
  rw [pCa v hs']
 ·intro s₁ hs₁ s₂ hs₂ heq
  have h1 : StrictMono (fun k => (s₁ k).1) := (Finset.mem_filter.1 hs₁).2
  have h2 : StrictMono (fun k => (s₂ k).1) := (Finset.mem_filter.1 hs₂).2
  have := st h1 h2 heq
  ext k; exact congrFun this k
lemma pCh {d : ℕ} (v : Stiefel d) :
  HasSum (fun m : ℕ => (pluckerCoord v.1 m) ^ 2) 1 := by
 have htend_gram : Tendsto (fun M : ℕ =>
   (Matrix.of fun i (k : Fin M) => v.1 i k.1) * (Matrix.of fun i (k : Fin M) => v.1 i k.1).transpose)
   atTop (nhds (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hinner : HasSum (fun k : ℕ => v.1 i k * v.1 j k) (if i = j then 1 else 0) := by
   have h := lp.hasSum_inner (𝕜 := ℝ) (v.1 i) (v.1 j)
   have hij : @inner ℝ HB _ (v.1 i) (v.1 j) = if i = j then 1 else 0 := by
    by_cases he : i = j
    ·subst he; rw [if_pos rfl, real_inner_self_eq_norm_sq, v.2.1 i, one_pow]
    ·rw [if_neg he, v.2.2 he]
   rw [hij] at h
   simpa [mul_comm] using h
  have hrange := hinner.tendsto_sum_nat
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, mul_comm] using hrange.congr (fun M => (Fin.sum_univ_eq_sum_range (fun k => v.1 i k * v.1 j k) M).symm)
 have htend_det : Tendsto (fun M : ℕ =>
   ∑ m ∈ Finset.range (2 ^ M), (pluckerCoord v.1 m) ^ 2) atTop (nhds 1) := by
  simp_rw [pCs]
  have htd := ((continuous_id : Continuous (id : Matrix (Fin d) (Fin d) ℝ → _)).matrix_det).continuousAt.tendsto.comp htend_gram
  simpa only [Function.comp_def, id_eq, Matrix.det_one] using htd
 refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => sq_nonneg _) 1).2 ?_
 have hle_one : ∀ M : ℕ, (∑ m ∈ Finset.range (2 ^ M), (pluckerCoord v.1 m) ^ 2) ≤ 1 := fun M =>
  ge_of_tendsto htend_det (eventually_atTop.2 ⟨M, fun M' hMM' => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) hMM')) fun _ _ _ => sq_nonneg _⟩)
 rw [Metric.tendsto_atTop] at htend_det ⊢
 intro ε hε
 obtain ⟨M₀, hM₀⟩ := htend_det ε hε
 refine ⟨2 ^ M₀, fun N hN => ?_⟩
 have hlow : ∑ m ∈ Finset.range (2 ^ M₀), (pluckerCoord v.1 m) ^ 2 ≤ ∑ m ∈ Finset.range N, (pluckerCoord v.1 m) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => sq_nonneg _
 have hup : ∑ m ∈ Finset.range N, (pluckerCoord v.1 m) ^ 2 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
   (Finset.range_mono (Nat.lt_two_pow_self (n := N)).le) fun _ _ _ => sq_nonneg _)
   (hle_one N)
 have hd0 := hM₀ M₀ le_rfl
 rw [Real.dist_eq, abs_lt] at hd0 ⊢
 constructor <;> linarith
def pL0 {d : ℕ} (v : Stiefel d) : HB := ⟨pluckerCoord v.1, by
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact (pCh v).summable⟩
lemma pLn {d : ℕ} (v : Stiefel d) : ‖pL0 v‖ = 1 := by
 have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (pL0 v)
 simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
 have h1 : ‖pL0 v‖ ^ 2 = 1 := h.trans (pCh v).tsum_eq
 nlinarith [norm_nonneg (pL0 v)]
lemma cp (d : ℕ) : Continuous (pL0 (d := d)) := by
 have hcoord : ∀ m : ℕ, Continuous fun v : Stiefel d => pL0 v m := by
  intro m; classical
  change Continuous fun v : Stiefel d => pluckerCoord v.1 m
  unfold pluckerCoord
  by_cases h : ∃ s : Fin d → ℕ, StrictMono s ∧ (∑ k : Fin d, 2 ^ (s k)) = m
  ·simp only [dif_pos h]
   refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
   exact (cl (Classical.choose h j)).comp ((continuous_apply i).comp csv)
  ·simp only [dif_neg h]; exact continuous_const
 rw [continuous_iff_continuousAt]
 intro v₀ S hS
 obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
 suffices hevS : ∀ᶠ v : Stiefel d in @nhds (Stiefel d) (instTopologicalSpaceStiefel d) v₀, dist (pL0 v) (pL0 v₀) < ε from hevS.mono fun v hv => hball hv
 let δ := ε ^ 2 / 8
 have hδ : 0 < δ := by positivity
 have htend := (pCh v₀).tendsto_sum_nat
 rw [Metric.tendsto_atTop] at htend
 obtain ⟨N, hN⟩ := htend δ hδ
 have hN0 : 1 - δ < ∑ m ∈ Finset.range N, (pL0 v₀ m) ^ 2 := by
  have hNN := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hNN; change -(δ : ℝ) < (∑ m ∈ Finset.range N, (pL0 v₀ m) ^ 2) - 1 ∧ _ at hNN; linarith
 have hcont_diff : Continuous fun v : Stiefel d =>
   ∑ m ∈ Finset.range N, (pL0 v m - pL0 v₀ m) ^ 2 :=
  continuous_finsetSum _ fun m _ => ((hcoord m).sub cCt).pow 2
 have hcont_sq : Continuous fun v : Stiefel d =>
   ∑ m ∈ Finset.range N, (pL0 v m) ^ 2 :=
  continuous_finsetSum _ fun m _ => (hcoord m).pow 2
 have hev1 : ∀ᶠ v : Stiefel d in @nhds (Stiefel d) (instTopologicalSpaceStiefel d) v₀, ∑ m ∈ Finset.range N, (pL0 v m - pL0 v₀ m) ^ 2 < δ := (isOpen_lt hcont_diff continuous_const).mem_nhds (by simp [hδ])
 have hev2 : ∀ᶠ v : Stiefel d in @nhds (Stiefel d) (instTopologicalSpaceStiefel d) v₀, 1 - 2 * δ < ∑ m ∈ Finset.range N, (pL0 v m) ^ 2 := (isOpen_lt cCt hcont_sq).mem_nhds (by show 1 - 2 * δ < ∑ m ∈ Finset.range N, (pL0 v₀ m) ^ 2; linarith)
 refine (hev1.and hev2).mono fun v ⟨hd1, hd2⟩ => ?_
 have hdiff_sum : HasSum (fun m : ℕ => (pL0 v m - pL0 v₀ m) ^ 2)
   (‖pL0 v - pL0 v₀‖ ^ 2) := by
  have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1
   (pL0 v - pL0 v₀).2
  have hnr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
   (pL0 v - pL0 v₀)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hmem hnr
  rw [hnr]; exact hmem.hasSum
 have hle_all : ∀ K : ℕ, N ≤ K → ∑ m ∈ Finset.range K, (pL0 v m - pL0 v₀ m) ^ 2 ≤ 7 * δ := by
  intro K hNK
  rw [← Finset.sum_sdiff (Finset.range_mono hNK)]
  have hpw : ∑ m ∈ Finset.range K \ Finset.range N, (pL0 v m - pL0 v₀ m) ^ 2 ≤ 2 * (∑ m ∈ Finset.range K \ Finset.range N, (pL0 v m) ^ 2 + ∑ m ∈ Finset.range K \ Finset.range N, (pL0 v₀ m) ^ 2) := by
   rw [← Finset.sum_add_distrib, Finset.mul_sum]
   exact Finset.sum_le_sum fun m _ => by nlinarith [sq_nonneg (pL0 v m + pL0 v₀ m)]
  have htv : ∑ m ∈ Finset.range K \ Finset.range N, (pL0 v m) ^ 2 ≤ 2 * δ := by
   have htot : ∑ m ∈ Finset.range K, (pL0 v m) ^ 2 ≤ 1 := (Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) (pCh v).summable).trans_eq (pCh v).tsum_eq
   rw [← Finset.sum_sdiff (Finset.range_mono hNK)] at htot
   linarith
  have htv0 : ∑ m ∈ Finset.range K \ Finset.range N, (pL0 v₀ m) ^ 2 ≤ δ := by
   have htot : ∑ m ∈ Finset.range K, (pL0 v₀ m) ^ 2 ≤ 1 := (Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) (pCh v₀).summable).trans_eq (pCh v₀).tsum_eq
   rw [← Finset.sum_sdiff (Finset.range_mono hNK)] at htot
   linarith
  linarith
 have hnsq : ‖pL0 v - pL0 v₀‖ ^ 2 ≤ 7 * δ := le_of_tendsto hdiff_sum.tendsto_sum_nat (eventually_atTop.2 ⟨N, hle_all⟩)
 have hlt : ‖pL0 v - pL0 v₀‖ ^ 2 < ε ^ 2 := by
  calc ‖pL0 v - pL0 v₀‖ ^ 2 ≤ 7 * (ε ^ 2 / 8) := hnsq
   _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
 rw [dist_eq_norm]
 nlinarith [norm_nonneg (pL0 v - pL0 v₀)]
lemma pCl {d : ℕ} (v w : Fin d → HB) (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, w i = ∑ k, A i k • v k) (m : ℕ) :
  pluckerCoord w m = A.det * pluckerCoord v m := by
 classical
 unfold pluckerCoord
 split_ifs with h
 ·rw [← Matrix.det_mul]
  congr 1; ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, hA i, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
 ·rw [mul_zero]
lemma eUb {d : ℕ} (hd : 1 ≤ d) :
  ∃! bdet : CM (bO hd) (bO (d := 1) le_rfl), ID hd bdet := by
 let pSt : C(Stiefel d, Stiefel 1) := ⟨fun v => uT (pL0 v) (pLn v), Continuous.subtype_mk (continuous_pi fun _ => cp d) _⟩
 have hbso : ∀ v w : Stiefel d, (sE d).r v w → pSt v = pSt w := by
  intro v w h
  obtain ⟨hspan, hpos⟩ := (bS v w).1 h
  obtain ⟨_, hexp⟩ := fI0 hspan
  have hdet1 : (fI v.1 w.1).transpose.det = 1 := by
   rw [Matrix.det_transpose]
   exact (fI1 hspan).resolve_right (by linarith)
  apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  change pluckerCoord v.1 m = pluckerCoord w.1 m
  rw [pCl v.1 w.1 (fI v.1 w.1).transpose hexp m, hdet1, one_mul]
 have hflip : ∀ v : Stiefel d, pSt (stiefelFlip hd v) = stiefelFlip le_rfl (pSt v) := by
  intro v
  let sgn : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then (-1 : ℝ) else 1
  have hA : ∀ i, (stiefelFlip hd v).1 i = ∑ k, Matrix.diagonal sgn i k • v.1 k := fun i => by
   rw [Finset.sum_eq_single i]
   ·simp only [Matrix.diagonal_apply_eq, stiefelFlip, sgn]; split_ifs <;> simp
   ·intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki.symm, zero_smul]
   ·intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdet : (Matrix.diagonal sgn).det = -1 := by
   rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
   ·simp [sgn]
   ·intro k _ hk; simp [sgn, hk]
   ·intro h; exact (h (Finset.mem_univ _)).elim
  apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
  change pluckerCoord (stiefelFlip hd v).1 m = -pluckerCoord v.1 m
  rw [pCl v.1 (stiefelFlip hd v).1 (Matrix.diagonal sgn) hA m, hdet, neg_one_mul]
 have hbo : ∀ v w : Stiefel d, (bE d).r v w → (bE 1).r (pSt v) (pSt w) := by
  intro v w hspan
  rcases fI1 hspan with h1 | hm1
  ·rw [hbso v w ((bS v w).2 ⟨hspan, by linarith⟩)]
  ·have hw : pSt w = stiefelFlip le_rfl (pSt v) := by
    apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i
    change pluckerCoord w.1 m = -pluckerCoord v.1 m
    rw [pCl v.1 w.1 (fI v.1 w.1).transpose (fI0 hspan).2 m, Matrix.det_transpose, hm1, neg_one_mul]
   rw [hw]
   exact (Quotient.exact ((bO (d := 1) le_rfl).proj_inv (Quotient.mk (sE 1) (pSt v)))).symm
 let tot : C((bO hd).Total, (bO (d := 1) le_rfl).Total) := ⟨Quotient.lift (fun v => Quotient.mk (sE 1) (pSt v)) fun v w h => congrArg (Quotient.mk (sE 1)) (hbso v w h), (continuous_coinduced_rng.comp pSt.continuous).quotient_lift _⟩
 let bas : C(BO d, BO 1) := ⟨Quotient.lift (fun v => Quotient.mk (bE 1) (pSt v)) fun v w h => Quotient.sound (hbo v w h), (continuous_coinduced_rng.comp pSt.continuous).quotient_lift _⟩
 let F : CM (bO hd) (bO (d := 1) le_rfl) :=
  {base := bas
   total := tot
   proj_comp := fun e => Quotient.inductionOn e fun _ => rfl
   inv_comp := fun e => Quotient.inductionOn e fun v =>
    congrArg (Quotient.mk (sE 1)) (hflip v) }
 refine ⟨F, fun v => ⟨pSt v, rfl, fun _ => rfl⟩, ?_⟩
 intro F' hF'
 have htot : F'.total = F.total := by
  ext e
  refine Quotient.inductionOn e fun v => ?_
  obtain ⟨u, hu, hcoord⟩ := hF' v
  have hup : u = pSt v := by apply Subtype.ext; funext i; apply lp.ext; funext m; fin_cases i; exact hcoord m
  rw [hu, hup]; rfl
 have hbas : F'.base = F.base := by
  ext W
  refine Quotient.inductionOn W fun v => ?_
  change F'.base ((bO hd).proj (Quotient.mk (sE d) v)) = F.base ((bO hd).proj (Quotient.mk (sE d) v))
  have h1 := F'.proj_comp (Quotient.mk (sE d) v)
  have h2 := F.proj_comp (Quotient.mk (sE d) v)
  have h3 := congrFun (congrArg DFunLike.coe htot) (Quotient.mk (sE d) v)
  exact h1.symm.trans ((congrArg (bO (d := 1) le_rfl).proj h3).trans h2)
 rcases F' with ⟨b1, t1, _, _⟩; rcases F with ⟨b2, t2, _, _⟩
 dsimp at hbas htot; subst hbas; subst htot; rfl
lemma eFd {d : ℕ} (hd : 1 ≤ d) :
  LinearMap.det (eF hd).toLinearMap = -1 := by
 let b := EuclideanSpace.basisFun (Fin d) ℝ
 rw [← LinearMap.det_toMatrix b.toBasis]
 let sgn : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then (-1 : ℝ) else 1
 have hmat : LinearMap.toMatrix b.toBasis b.toBasis (eF hd).toLinearMap = Matrix.diagonal sgn := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]; have hbj : b.toBasis j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin d) ℝ j; rw [hbj]; change (if i = ⟨0, hd⟩ then -(EuclideanSpace.single j (1 : ℝ)).ofLp i else (EuclideanSpace.single j (1 : ℝ)).ofLp i) = _
  simp only [PiLp.single_apply, sgn]
  by_cases hij : i = j
  ·subst hij; split_ifs <;> norm_num
  ·split_ifs <;> first | rfl | norm_num
 rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
 ·simp [sgn]
 ·intro i _ hi; simp [sgn, hi]
 ·intro h; exact (h (Finset.mem_univ _)).elim
lemma tOF {d : ℕ} (hd : 1 ≤ d) {M : Type} [TopologicalSpace M] [ChartedSpace (EucS d) M] (x : M) (o : TO d M x) :
  tF hd x o ≠ o := by
 refine Quotient.inductionOn o fun e h => ?_
 have hrel : (tS d M x).r e ((eF hd).trans e) := Quotient.exact h.symm
 change 0 < LinearMap.det (e.symm.trans ((eF hd).trans e)).toLinearMap at hrel
 have hdet_eq : LinearMap.det (e.symm.trans ((eF hd).trans e)).toLinearMap = -1 := by
  let cflip := e.toLinearMap.comp ((eF hd).toLinearMap.comp e.symm.toLinearMap)
  have hconj : LinearMap.det cflip = LinearMap.det (eF hd).toLinearMap := LinearMap.det_conj (eF hd).toLinearMap e
  have heq : (e.symm.trans ((eF hd).trans e)).toLinearMap = cflip := LinearMap.ext fun _ => rfl
  rw [heq, hconj, eFd hd]
 have hrel' : 0 < LinearMap.det (e.symm.trans ((eF hd).trans e)).toLinearMap := hrel
 linarith
lemma tOd {d : ℕ} (hd : 1 ≤ d) {M : Type} [TopologicalSpace M] [ChartedSpace (EucS d) M] (x : M) (o₁ o₂ : TO d M x) :
  o₂ = o₁ ∨ o₂ = tF hd x o₁ := by
 refine Quotient.inductionOn₂ o₁ o₂ fun e₁ e₂ => ?_
 have hne : LinearMap.det (e₁.symm.trans e₂).toLinearMap ≠ 0 := (e₁.symm.trans e₂).isUnit_det'.ne_zero
 rcases lt_or_gt_of_ne hne with hneg | hpos
 ·right; apply Quotient.sound
  symm; show 0 < LinearMap.det (((eF hd).trans e₁).symm.trans e₂).toLinearMap
  have hcomp : (((eF hd).trans e₁).symm.trans e₂).toLinearMap = (e₁.symm.trans e₂).toLinearMap.comp (e₁.toLinearMap.comp ((eF hd).toLinearMap.comp e₁.symm.toLinearMap)) := LinearMap.ext fun v => by
    change e₂ ((eF hd) (e₁.symm v)) = e₂ (e₁.symm (e₁ ((eF hd) (e₁.symm v))))
    rw [e₁.symm_apply_apply]
  have htot : LinearMap.det (((eF hd).trans e₁).symm.trans e₂).toLinearMap = LinearMap.det (e₁.symm.trans e₂).toLinearMap * (-1) := (congrArg LinearMap.det hcomp).trans ((LinearMap.det_comp _ _).trans (congrArg _ ((LinearMap.det_conj (eF hd).toLinearMap e₁).trans (eFd hd))))
  linarith
 ·left; exact (Quotient.sound hpos).symm
lemma tOc {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] (x₀ x₁ : M) :
  let bset (z : M) := (trivializationAt (EucS d) (TangentSpace (𝓡 d)) z).baseSet
  IsOpen { x : M | ∃ (h0 : x ∈ bset x₀) (h1 : x ∈ bset x₁), cO d M x₀ x h0 = cO d M x₁ x h1 } ∧
  IsOpen { x : M | ∃ (h0 : x ∈ bset x₀) (h1 : x ∈ bset x₁), cO d M x₀ x h0 = tF hd x (cO d M x₁ x h1) } := by
 let E := EucS d
 let tr (z : M) := trivializationAt E (TangentSpace (𝓡 d)) z
 let inter : Set M := (tr x₀).baseSet ∩ (tr x₁).baseSet
 have hinter_open : IsOpen inter := (tr x₀).open_baseSet.inter (tr x₁).open_baseSet
 let transL (x : M) : E →L[ℝ] E := ((tr x₀).continuousLinearMapAt ℝ x).comp ((tr x₁).symmL ℝ x)
 have hcont_col : ∀ j : Fin d, ContinuousOn (fun x => transL x (EuclideanSpace.single j 1)) inter := by
  intro j
  have h1 : ContinuousOn (fun x : M =>
    (⟨x, (tr x₁).symm x (EuclideanSpace.single j 1)⟩ : TangentBundle (𝓡 d) M)) inter := by
   have hprod : ContinuousOn (fun x : M => (x, EuclideanSpace.single j (1 : ℝ))) inter := continuousOn_id.prodMk continuousOn_const
   refine ContinuousOn.congr ((tr x₁).continuousOn_invFun.comp hprod fun x hx => by rw [(tr x₁).target_eq]; exact ⟨hx.2, trivial⟩)
    fun x hx => ?_
   have ht : (x, EuclideanSpace.single j 1) ∈ (tr x₁).target := by
    rw [(tr x₁).target_eq]; exact ⟨hx.2, trivial⟩
   have hs1 : (⟨x, (tr x₁).symm x (EuclideanSpace.single j 1)⟩ : TangentBundle (𝓡 d) M) ∈ (tr x₁).source := by rw [(tr x₁).mem_source]; exact hx.2
   have hs2 : (tr x₁).toPartialHomeomorph.symm (x, EuclideanSpace.single j 1) ∈ (tr x₁).source := (tr x₁).map_target ht
   exact ((tr x₁).injOn hs2 hs1 (((tr x₁).apply_symm_apply ht).trans ((tr x₁).apply_mk_symm hx.2 _).symm)).symm
  have h2 : ContinuousOn (fun x => ((tr x₀) ⟨x, (tr x₁).symm x (EuclideanSpace.single j 1)⟩).2)
    inter :=
   cS2.comp_continuousOn ((tr x₀).continuousOn_toFun.comp h1 fun x hx => by
    rw [(tr x₀).mem_source]; exact hx.1)
  refine h2.congr fun x hx => ?_
  dsimp only [transL, ContinuousLinearMap.comp_apply]
  rw [(tr x₀).continuousLinearMapAt_apply ℝ]; rw [(tr x₁).symmL_apply (R := ℝ) hx.2]
  symm; exact (congrFun ((tr x₀).coe_linearMapAt_of_mem (R := ℝ) hx.1) ((tr x₁).symm x (EuclideanSpace.single j 1))).symm
 let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
 have hcont_det : ContinuousOn (fun x => LinearMap.det (transL x).toLinearMap) inter := by
  have heq : (fun x => LinearMap.det (transL x).toLinearMap) = fun x => (LinearMap.toMatrix b b (transL x).toLinearMap).det := funext fun x => (LinearMap.det_toMatrix b _).symm
  rw [heq]
  refine (continuous_id : Continuous (id : Matrix (Fin d) (Fin d) ℝ → _)).matrix_det.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
  have : (fun x => LinearMap.toMatrix b b (transL x).toLinearMap i j) = fun x => (transL x (EuclideanSpace.single j 1)).ofLp i := by
   ext x; rw [LinearMap.toMatrix_apply, show b j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (Fin d) ℝ j]; rfl
  rw [this]
  exact ((EuclideanSpace.proj i).continuous).comp_continuousOn (hcont_col j)
 have htrans_det : ∀ (x : M) (h0 : x ∈ (tr x₀).baseSet) (h1 : x ∈ (tr x₁).baseSet), LinearMap.det (((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv.symm.trans ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv).toLinearMap = LinearMap.det (transL x).toLinearMap := fun x h0 h1 => by
  let c1 : E ≃ₗ[ℝ] TangentSpace (𝓡 d) x := ((tr x₁).linearEquivAt ℝ x h1).symm
  have heq : (((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv.symm.trans ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv).toLinearMap = c1.toLinearMap.comp ((transL x).toLinearMap.comp c1.symm.toLinearMap) := LinearMap.ext fun v => by
    have h1s : ((tr x₁).symmL ℝ x) (c1.symm v) = v := by
     rw [(tr x₁).symmL_apply (R := ℝ) h1]
     have hc : c1.symm v = ((tr x₁) ⟨x, v⟩).2 := rfl
     rw [hc]; exact (tr x₁).symm_apply_apply_mk h1 v
    show (tr x₁).symm x (((tr x₀) ⟨x, v⟩).2) = (tr x₁).symm x (((tr x₀).continuousLinearMapAt ℝ x) (((tr x₁).symmL ℝ x) (c1.symm v)))
    rw [h1s, (tr x₀).continuousLinearMapAt_apply ℝ]
    exact congrArg ((tr x₁).symm x) (congrFun ((tr x₀).coe_linearMapAt_of_mem (R := ℝ) h0) v).symm
  exact (congrArg LinearMap.det heq).trans (LinearMap.det_conj (transL x).toLinearMap c1)
 constructor
 ·have heq : { x : M | ∃ (h0 : x ∈ (tr x₀).baseSet) (h1 : x ∈ (tr x₁).baseSet), cO d M x₀ x h0 = cO d M x₁ x h1 } = inter ∩ { x : M | 0 < LinearMap.det (transL x).toLinearMap } := by
   ext x
   constructor
   ·rintro ⟨h0, h1, he⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hr : (tS d M x).r _ _ := Quotient.exact he
    change 0 < LinearMap.det _ at hr
    rwa [htrans_det x h0 h1] at hr
   ·rintro ⟨⟨h0, h1⟩, hpos⟩
    refine ⟨h0, h1, Quotient.sound ?_⟩
    change 0 < LinearMap.det _
    rwa [htrans_det x h0 h1]
  rw [heq]
  exact hcont_det.isOpen_inter_preimage hinter_open isOpen_Ioi
 ·have heq : { x : M | ∃ (h0 : x ∈ (tr x₀).baseSet) (h1 : x ∈ (tr x₁).baseSet), cO d M x₀ x h0 = tF hd x (cO d M x₁ x h1) } = inter ∩ { x : M | LinearMap.det (transL x).toLinearMap < 0 } := by
   ext x
   constructor
   ·rintro ⟨h0, h1, he⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hr : (tS d M x).r _ _ := Quotient.exact he
    change 0 < LinearMap.det _ at hr
    have hdet_fl : LinearMap.det (((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv.symm.trans ((eF hd).trans ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv)).toLinearMap = LinearMap.det (transL x).toLinearMap * (-1) := by
     let e0 := ((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv
     let e1 := ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv
     have hcomp : (e0.symm.trans ((eF hd).trans e1)).toLinearMap = (e1.toLinearMap.comp ((eF hd).toLinearMap.comp e1.symm.toLinearMap)).comp (e0.symm.trans e1).toLinearMap := LinearMap.ext fun v => by
       change e1 ((eF hd) (e0.symm v)) = e1 ((eF hd) (e1.symm (e1 (e0.symm v))))
       rw [e1.symm_apply_apply]
     exact (congrArg LinearMap.det hcomp).trans ((LinearMap.det_comp _ _).trans (by
       rw [LinearMap.det_conj (eF hd).toLinearMap e1, eFd hd, htrans_det x h0 h1, mul_comm]))
    rw [hdet_fl] at hr; show LinearMap.det (transL x).toLinearMap < 0; linarith
   ·rintro ⟨⟨h0, h1⟩, hneg⟩
    refine ⟨h0, h1, Quotient.sound ?_⟩
    change 0 < LinearMap.det _
    have hdet_fl : LinearMap.det (((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv.symm.trans ((eF hd).trans ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv)).toLinearMap = LinearMap.det (transL x).toLinearMap * (-1) := by
     let e0 := ((tr x₀).continuousLinearEquivAt ℝ x h0).symm.toLinearEquiv
     let e1 := ((tr x₁).continuousLinearEquivAt ℝ x h1).symm.toLinearEquiv
     have hcomp : (e0.symm.trans ((eF hd).trans e1)).toLinearMap = (e1.toLinearMap.comp ((eF hd).toLinearMap.comp e1.symm.toLinearMap)).comp (e0.symm.trans e1).toLinearMap := LinearMap.ext fun v => by
       change e1 ((eF hd) (e0.symm v)) = e1 ((eF hd) (e1.symm (e1 (e0.symm v))))
       rw [e1.symm_apply_apply]
     exact (congrArg LinearMap.det hcomp).trans ((LinearMap.det_comp _ _).trans (by
       rw [LinearMap.det_conj (eF hd).toLinearMap e1, eFd hd, htrans_det x h0 h1, mul_comm]))
    have hneg' : LinearMap.det (transL x).toLinearMap < 0 := hneg
    rw [hdet_fl]; linarith
  rw [heq]
  exact hcont_det.isOpen_inter_preimage hinter_open isOpen_Iio
lemma tO0 {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] (x₀ : M) (b : Bool) (V : Set M) (hV : IsOpen V) :
  let P := tO hd M
  let bset := (trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀).baseSet
  IsOpen { e : P.Total | ∃ hx : e.1 ∈ bset, e.1 ∈ V ∧ e.2 = (if b then tF hd e.1 (cO d M x₀ e.1 hx)
    else cO d M x₀ e.1 hx) } := by
 have hflip_inv : ∀ (x : M) (o : TO d M x), tF hd x (tF hd x o) = o := fun x o =>
  eq_of_heq (Sigma.mk.inj ((tO hd M).inv_inv ⟨x, o⟩)).2
 intro P bset b' x₁
 obtain ⟨hpos, hneg⟩ := tOc hd M x₁ x₀
 cases b <;> cases b'
 ·convert hpos.inter hV using 1
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h0, hxV, he⟩ => ⟨⟨h1, h0, he⟩, hxV⟩, fun ⟨⟨h1, h0, he⟩, hxV⟩ => ⟨h1, h0, hxV, he⟩⟩
 ·convert hneg.inter hV using 1
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  ·rintro ⟨h1, h0, hxV, he⟩
   refine ⟨⟨h1, h0, ?_⟩, hxV⟩
   have := congrArg (tF hd x) he
   rwa [hflip_inv] at this
  ·rintro ⟨⟨h1, h0, he⟩, hxV⟩
   refine ⟨h1, h0, hxV, ?_⟩
   exact (congrArg (tF hd x) he).trans (hflip_inv x _)
 ·convert hneg.inter hV using 1
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h0, hxV, he⟩ => ⟨⟨h1, h0, he⟩, hxV⟩, fun ⟨⟨h1, h0, he⟩, hxV⟩ => ⟨h1, h0, hxV, he⟩⟩
 ·convert hpos.inter hV using 1
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  ·rintro ⟨h1, h0, hxV, he⟩
   refine ⟨⟨h1, h0, ?_⟩, hxV⟩
   have h2 := congrArg (tF hd x) he
   dsimp only [ite_true] at h2; rwa [hflip_inv, hflip_inv] at h2
  ·rintro ⟨⟨h1, h0, he⟩, hxV⟩
   exact ⟨h1, h0, hxV, congrArg (tF hd x) he⟩
lemma tOC {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] (x₀ : M) :
  let bset := (trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀).baseSet
  @Continuous ↥bset (tO hd M).Total _ (tO hd M).topTotal
   (fun x : ↥bset => ⟨x.1, cO d M x₀ x.1 x.2⟩) := by
 intro bset
 refine (@continuous_def ↥bset (tO hd M).Total _ (tO hd M).topTotal _).2 fun U hU => ?_
 have h0 : IsOpen { x : M | ∃ hx : x ∈ bset, (⟨x, cO d M x₀ x hx⟩ : (tO hd M).Total) ∈ U } := hU false x₀
 rw [isOpen_induced_iff]
 refine ⟨_, h0, ?_⟩
 ext ⟨x, hx⟩
 exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
lemma tO1 {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] :
  I2 (tO hd M) := by
 let P := tO hd M
 let bset (z : M) := (trivializationAt (EucS d) (TangentSpace (𝓡 d)) z).baseSet
 have hmem_bset : ∀ z : M, z ∈ bset z := fun z => by
  change z ∈ (trivializationAt _ _ z).baseSet; rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source _ z
 have hsurj : Function.Surjective P.proj := fun x =>
  ⟨⟨x, cO d M x x (hmem_bset x)⟩, rfl⟩
 have hfree : ∀ e : P.Total, P.inv e ≠ e := fun ⟨x, o⟩ h =>
  tOF hd x o (eq_of_heq (Sigma.mk.inj h).2)
 have hfib : ∀ e₁ e₂ : P.Total, P.proj e₁ = P.proj e₂ → e₂ = e₁ ∨ e₂ = P.inv e₁ := by
  rintro ⟨x₁, o₁⟩ ⟨x₂, o₂⟩ (h : x₁ = x₂)
  subst h
  rcases tOd hd x₁ o₁ o₂ with rfl | rfl
  ·exact Or.inl rfl
  ·exact Or.inr rfl
 refine ⟨?_, hsurj, hfree, hfib⟩
 intro x₀
 classical
 let U := bset x₀
 have hUopen : IsOpen U := (trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀).open_baseSet
 let sec (b : Bool) (x : ↥U) : P.Total := if b then P.inv ⟨x.1, cO d M x₀ x.1 x.2⟩ else ⟨x.1, cO d M x₀ x.1 x.2⟩
 have hsec_cont : ∀ b, Continuous (sec b) := fun b => by
  cases b
  ·exact tOC hd M x₀
  ·exact P.inv.continuous.comp (tOC hd M x₀)
 let sgn (e : P.Total) : Bool := if hx : e.1 ∈ U then if e.2 = cO d M x₀ e.1 hx then false else true else false
 have hsgn_cont : ContinuousOn sgn (P.proj ⁻¹' U) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]
  intro B _
  rw [isOpen_induced_iff]
  have hF := tO0 hd M x₀ false Set.univ isOpen_univ
  have hT := tO0 hd M x₀ true Set.univ isOpen_univ
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
  ·exact ⟨Set.univ, isOpen_univ, by ext ⟨e, _⟩; cases hs : sgn e <;> simp [hs, hf, ht]⟩
  ·refine ⟨_, hF, ?_⟩
   ext ⟨e, he⟩
   change (∃ hx : e.1 ∈ U, True ∧ e.2 = cO d M x₀ e.1 hx) ↔ sgn e ∈ B
   have hs : sgn e = if e.2 = cO d M x₀ e.1 he then false else true := dif_pos he
   rw [hs]; by_cases heq : e.2 = cO d M x₀ e.1 he
   ·rw [if_pos heq]; exact ⟨fun _ => hf, fun _ => ⟨he, trivial, heq⟩⟩
   ·rw [if_neg heq]; constructor
    ·rintro ⟨_, _, h⟩; exact (heq h).elim
    ·intro h; exact (ht h).elim
  ·refine ⟨_, hT, ?_⟩
   ext ⟨e, he⟩
   change (∃ hx : e.1 ∈ U, True ∧ e.2 = tF hd e.1 (cO d M x₀ e.1 hx)) ↔ sgn e ∈ B
   have hs : sgn e = if e.2 = cO d M x₀ e.1 he then false else true := dif_pos he
   rw [hs]; rcases tOd hd e.1 (cO d M x₀ e.1 he) e.2 with h1 | h2
   ·rw [if_pos h1]
    have hne : e.2 ≠ tF hd e.1 (cO d M x₀ e.1 he) := by
     rw [h1]; exact (tOF hd e.1 _).symm
    exact ⟨fun ⟨_, _, h⟩ => (hne h).elim, fun h => (hf h).elim⟩
   ·have hne : e.2 ≠ cO d M x₀ e.1 he := by
     rw [h2]; exact tOF hd e.1 _
    rw [if_neg hne]; exact ⟨fun _ => ht, fun _ => ⟨he, trivial, h2⟩⟩
  ·exact ⟨∅, isOpen_empty, by ext ⟨e, _⟩; cases hs : sgn e <;> simp [hs, hf, ht]⟩
 let invF (q : M × Bool) : P.Total := if hx : q.1 ∈ U then sec q.2 ⟨q.1, hx⟩ else ⟨x₀, cO d M x₀ x₀ (hmem_bset x₀)⟩
 have hinvF_cont : ContinuousOn invF (U ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hu : Continuous fun z' : ↥(U ×ˢ (Set.univ : Set Bool)) => (⟨z'.1.1, z'.2.1⟩ : ↥U) := Continuous.subtype_mk (cF1.comp csv) _
  cases hb : z.1.2 with
  | false =>
   have ho : IsOpen { z' : ↥(U ×ˢ (Set.univ : Set Bool)) | z'.1.2 = false } := (isOpen_discrete {false}).preimage (cS2.comp csv)
   refine ((hsec_cont false).comp hu).continuousAt.congr ?_
   filter_upwards [ho.mem_nhds hb] with z' hz'
   change sec false ⟨z'.1.1, z'.2.1⟩ = invF z'.1
   have hi : invF z'.1 = sec z'.1.2 ⟨z'.1.1, z'.2.1⟩ := dif_pos z'.2.1
   rw [hi]; exact congrArg (fun b => sec b ⟨z'.1.1, z'.2.1⟩) hz'.symm
  | true =>
   have ho : IsOpen { z' : ↥(U ×ˢ (Set.univ : Set Bool)) | z'.1.2 = true } := (isOpen_discrete {true}).preimage (cS2.comp csv)
   refine ((hsec_cont true).comp hu).continuousAt.congr ?_
   filter_upwards [ho.mem_nhds hb] with z' hz'
   change sec true ⟨z'.1.1, z'.2.1⟩ = invF z'.1
   have hi : invF z'.1 = sec z'.1.2 ⟨z'.1.1, z'.2.1⟩ := dif_pos z'.2.1
   rw [hi]; exact congrArg (fun b => sec b ⟨z'.1.1, z'.2.1⟩) hz'.symm
 let triv : Trivialization Bool P.proj :=
  {toFun := fun e => (P.proj e, sgn e)
   invFun := invF
   source := P.proj ⁻¹' U
   target := U ×ˢ Set.univ
   map_source' := fun _ he => ⟨he, trivial⟩
   map_target' := fun q hq => by
    change P.proj (invF q) ∈ U
    have hi : invF q = sec q.2 ⟨q.1, hq.1⟩ := dif_pos hq.1
    rw [hi]; cases q.2 <;> exact hq.1
   left_inv' := fun p hp => by
    rcases p with ⟨x, o⟩
    have hx : x ∈ U := hp
    have hs : sgn ⟨x, o⟩ = if o = cO d M x₀ x hx then false else true := dif_pos hx
    have hi : invF (x, sgn ⟨x, o⟩) = sec (sgn ⟨x, o⟩) ⟨x, hx⟩ := dif_pos hx
    change invF (x, sgn ⟨x, o⟩) = ⟨x, o⟩
    rw [hi, hs]
    rcases tOd hd x (cO d M x₀ x hx) o with rfl | rfl
    ·rw [if_pos rfl]; rfl
    ·rw [if_neg (tOF hd x _)]; rfl
   right_inv' := fun ⟨x, b⟩ hq => by
    have hx : x ∈ U := hq.1
    have hi : invF (x, b) = sec b ⟨x, hx⟩ := dif_pos hx
    change (P.proj (invF (x, b)), sgn (invF (x, b))) = (x, b)
    rw [hi]
    cases b
    ·refine Prod.ext rfl ?_
     have hs : sgn (sec false ⟨x, hx⟩) = if cO d M x₀ x hx = cO d M x₀ x hx then false else true := dif_pos hx
     rw [hs, if_pos rfl]
    ·refine Prod.ext rfl ?_
     have hs : sgn (sec true ⟨x, hx⟩) = if tF hd x (cO d M x₀ x hx) = cO d M x₀ x hx then false else true := dif_pos hx
     rw [hs, if_neg (tOF hd x _)]
   open_source := hUopen.preimage P.proj.continuous
   open_target := hUopen.prod isOpen_univ
   continuousOn_toFun := P.proj.continuous.continuousOn.prodMk hsgn_cont
   continuousOn_invFun := hinvF_cont
   baseSet := U
   open_baseSet := hUopen
   source_eq := rfl
   target_eq := rfl
   proj_toFun := fun _ _ => rfl }
 have hmem0 : x₀ ∈ U := hmem_bset x₀
 let eFib : Bool ≃ (P.proj ⁻¹' {x₀}) :=
  {toFun := fun b => ⟨sec b ⟨x₀, hmem0⟩, by cases b <;> rfl⟩
   invFun := fun p => sgn p.1
   left_inv := fun b => by
    have h := triv.right_inv (x := (x₀, b)) ⟨hmem0, trivial⟩
    have h2 : sgn (invF (x₀, b)) = b := (Prod.mk.inj h).2
    have hi : invF (x₀, b) = sec b ⟨x₀, hmem0⟩ := dif_pos hmem0
    rwa [hi] at h2
   right_inv := fun p => Subtype.ext <| by
    have hp : p.1.1 = x₀ := p.2
    obtain ⟨⟨px, po⟩, hp⟩ := p
    change px = x₀ at hp; subst hp
    have h := triv.left_inv (x := ⟨px, po⟩) hmem0
    change invF (px, sgn ⟨px, po⟩) = ⟨px, po⟩ at h
    have h2 : invF (px, sgn ⟨px, po⟩) = sec (sgn ⟨px, po⟩) ⟨px, hmem0⟩ := dif_pos hmem0
    exact h2.symm.trans h }
 have : DiscreteTopology (P.proj ⁻¹' {x₀}) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun z => ?_
  let b := sgn z.1
  have hzb : z = eFib b := (eFib.right_inv z).symm
  rw [hzb]
  have hO : IsOpen ((P.proj ⁻¹' U) ∩ sgn ⁻¹' ({b} : Set Bool)) := hsgn_cont.isOpen_inter_preimage (hUopen.preimage P.proj.continuous) (isOpen_discrete {b})
  refine isOpen_induced_iff.2 ⟨_, hO, ?_⟩
  ext w; simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hwb⟩ => ?_, fun h => ?_⟩
  ·rw [← hwb]; exact (eFib.right_inv w).symm
  ·subst h; have hpw : P.proj (eFib b).1 = x₀ := (eFib b).2
   exact ⟨by change P.proj (eFib b).1 ∈ U; rw [hpw]; exact hmem0, eFib.left_inv b⟩
 let eFibH : Bool ≃ₜ (P.proj ⁻¹' {x₀}) :=
  {toEquiv := eFib
   continuous_toFun := continuous_of_discreteTopology
   continuous_invFun := continuous_of_discreteTopology }
 exact IsEvenlyCovered.of_trivialization (t := triv.transFiberHomeomorph eFibH) hmem0
def eTH (N : ℕ) : EucS N →ₗᵢ[ℝ] HB where
 toFun u := ⟨fun k => if hk : k < N then u.ofLp ⟨k, hk⟩ else 0, by
   refine memℓp_gen ?_
   refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
   have hge : ¬ k < N := fun h => hk (Finset.mem_range.2 h)
   simp [hge]⟩
 map_add' u v := lp.ext (funext fun k => by
  change (if hk : k < N then (u + v).ofLp ⟨k, hk⟩ else 0) = (if hk : k < N then u.ofLp ⟨k, hk⟩ else 0) + (if hk : k < N then v.ofLp ⟨k, hk⟩ else 0)
  split_ifs with hk <;> simp)
 map_smul' r u := lp.ext (funext fun k => by dsimp; split_ifs <;> simp)
 norm_map' u := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
   (⟨fun k => if hk : k < N then u.ofLp ⟨k, hk⟩ else 0, by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_)
    have : ¬ k < N := fun h => hk (Finset.mem_range.2 h); simp [this]⟩ : RealHilbert)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
   have : ¬ k < N := fun h => hk (Finset.mem_range.2 h); simp [this]] at h1
  have hsum : (∑ k ∈ Finset.range N, ‖(if hk : k < N then u.ofLp ⟨k, hk⟩ else 0)‖ ^ (2 : ℝ)) = ‖u‖ ^ 2 := by
   rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Fin.sum_univ_eq_sum_range]
   refine Finset.sum_congr rfl fun i _ => ?_
   simp [i.2]
  simp only [Real.rpow_two] at hsum h1
  rw [hsum] at h1
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  change ‖(⟨fun k => if hk : k < N then u.ofLp ⟨k, hk⟩ else 0, _⟩ : HB)‖ ^ 2 = ‖u‖ ^ 2
  rw [h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
lemma nt {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] :
  Nonempty (TC hd M) := by
 classical
 obtain ⟨N, emb, hsmooth, _, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 d) (M := M)
 let ι := (eTH N).toContinuousLinearMap
 let L (x : M) : TangentSpace (𝓡 d) x →L[ℝ] HB := ι.comp (mfderiv (𝓡 d) 𝓘(ℝ, EucS N) emb x)
 have hsmooth' : ContMDiff (𝓡 d) 𝓘(ℝ, EucS N) ∞ emb := by
  have : modelWithCornersSelf ℝ (EucS N) = 𝓡 N := rfl
  exact hsmooth
 have hLinj : ∀ x : M, Function.Injective (L x) := fun x =>
  (eTH N).injective.comp (hinj x)
 have hbundle_cont : Continuous fun p : TangentBundle (𝓡 d) M => L p.1 p.2 := by
  have htm : Continuous (tangentMap (𝓡 d) 𝓘(ℝ, EucS N) emb) := (hsmooth'.contMDiff_tangentMap (m := 0) (by simp)).continuous
  have hsnd : Continuous fun q : TangentBundle 𝓘(ℝ, EucS N) (EucS N) => (q.2 : EucS N) :=
   by
   let trN := trivializationAt (EucS N) (TangentSpace 𝓘(ℝ, EucS N)) (0 : EucS N)
   have hsrc : ∀ q : TangentBundle 𝓘(ℝ, EucS N) (EucS N), q ∈ trN.source := fun q => by
    rw [trN.mem_source]; exact Set.mem_univ q.1
   refine (cS2.comp (trN.continuousOn_toFun.comp_continuous continuous_id hsrc)).congr fun q => ?_
   simp [trN]; rfl
  exact ι.continuous.comp (hsnd.comp htm)
 let stdB (j : Fin d) : EucS d := EuclideanSpace.single j 1
 have hli_frame : ∀ (x : M) (e : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x), LinearIndependent ℝ (fun j => L x (e (stdB j))) := by
  intro x e
  have hb : LinearIndependent ℝ stdB := by
   have heq : stdB = ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis := funext fun j => (EuclideanSpace.basisFun_apply (Fin d) ℝ j).symm
   rw [heq]; exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent
  exact hb.map' ((L x).toLinearMap.comp e.toLinearMap) (LinearMap.ker_eq_bot.2 ((hLinj x).comp e.injective))
 let gsOf (x : M) (e : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x) : Stiefel d := ⟨gramSchmidtNormed ℝ (fun j => L x (e (stdB j))), gramSchmidtNormed_orthonormal (hli_frame x e)⟩
 have hgs_span : ∀ (x : M) (e : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x), frameSpan (gsOf x e) = LinearMap.range (L x).toLinearMap := by
  intro x e
  change Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ _)) = _
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hrange_b : Submodule.span ℝ (Set.range stdB) = ⊤ := by
   have heq : stdB = ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis := funext fun j => (EuclideanSpace.basisFun_apply (Fin d) ℝ j).symm
   rw [heq]; exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq
  have heq : Set.range (fun j => L x (e (stdB j))) = ((L x).toLinearMap.comp e.toLinearMap) '' Set.range stdB := by
   ext u; simp
  rw [heq, ← Submodule.map_span, hrange_b, Submodule.map_top, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
 have hgs_pos : ∀ (x : M) (e : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x), 0 < (fI (gsOf x e).1 (fun j => L x (e (stdB j)))).det := fun x e => gS (hli_frame x e)
 have hgs_orient : ∀ (x : M) (e₁ e₂ : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x), (tS d M x).r e₁ e₂ → (sE d).r (gsOf x e₁) (gsOf x e₂) := by
  intro x e₁ e₂ h12
  have hspan : frameSpan (gsOf x e₁) = frameSpan (gsOf x e₂) := (hgs_span x e₁).trans (hgs_span x e₂).symm
  refine (bS _ _).2 ⟨hspan, ?_⟩
  let w₁ (j : Fin d) := L x (e₁ (stdB j))
  let w₂ (j : Fin d) := L x (e₂ (stdB j))
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let T : EucS d →ₗ[ℝ] EucS d := (e₂.trans e₁.symm).toLinearMap
  have hTpos : 0 < (LinearMap.toMatrix b b T).det := by
   rw [LinearMap.det_toMatrix b T]
   have hconj : LinearMap.det (e₁.conj T) = LinearMap.det T := LinearMap.det_conj T e₁
   have heqT : e₁.conj T = (e₁.symm.trans e₂).toLinearMap := LinearMap.ext fun v => e₁.apply_symm_apply (e₂ (e₁.symm v))
   rw [← hconj, heqT]; exact h12
  have hw21 : fI (gsOf x e₁).1 w₂ = fI (gsOf x e₁).1 w₁ * LinearMap.toMatrix b b T := by
   ext i j
   simp only [fI, Matrix.of_apply, Matrix.mul_apply]
   have hexp : e₂ (stdB j) = ∑ k, LinearMap.toMatrix b b T k j • e₁ (stdB k) := by
    have hTb : T (b j) = ∑ k, LinearMap.toMatrix b b T k j • b k :=
     by simpa only [LinearMap.toMatrix_apply] using (b.sum_repr (T (b j))).symm
    have h1 := congrArg e₁ hTb
    have hlhs : e₁ (T (b j)) = e₂ (b j) := e₁.apply_symm_apply (e₂ (b j))
    rw [hlhs, map_sum] at h1
    have hbeq : ∀ k, b k = stdB k := fun k => EuclideanSpace.basisFun_apply (Fin d) ℝ k
    rw [hbeq j] at h1
    exact h1.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul, hbeq k])
   change @inner ℝ HB _ _ (L x (e₂ (stdB j))) = _
   rw [hexp, map_sum, inner_sum]
   exact Finset.sum_congr rfl fun k _ => by rw [map_smul, real_inner_smul_right, mul_comm]
  have hw22 := fIM (gsOf x e₁).1 (gsOf x e₂) w₂ fun j => by
   rw [hgs_span]; exact ⟨e₂ (stdB j), rfl⟩
  have hpos1 : 0 < (fI (gsOf x e₁).1 w₂).det := by
   rw [hw21, Matrix.det_mul]; exact mul_pos (hgs_pos x e₁) hTpos
  rw [hw22, Matrix.det_mul] at hpos1
  exact pos_of_mul_pos_left hpos1 (le_of_lt (hgs_pos x e₂))
 have hgs_flip : ∀ (x : M) (e : EucS d ≃ₗ[ℝ] TangentSpace (𝓡 d) x), (sE d).r (gsOf x ((eF hd).trans e)) (stiefelFlip hd (gsOf x e)) := by
  intro x e
  let e' := (eF hd).trans e
  have hspan : frameSpan (gsOf x e') = frameSpan (stiefelFlip hd (gsOf x e)) := by
   have hfl : frameSpan (stiefelFlip hd (gsOf x e)) = frameSpan (gsOf x e) := Quotient.exact ((bO hd).proj_inv (Quotient.mk (sE d) (gsOf x e)))
   rw [hfl, hgs_span, hgs_span]
  refine (bS _ _).2 ⟨hspan, ?_⟩
  let w (j : Fin d) := L x (e (stdB j))
  let w' (j : Fin d) := L x (e' (stdB j))
  let sgn : Fin d → ℝ := fun j => if j = ⟨0, hd⟩ then (-1 : ℝ) else 1
  have hw' : fI (stiefelFlip hd (gsOf x e)).1 w' = fI (stiefelFlip hd (gsOf x e)).1 w * Matrix.diagonal sgn := by
   ext i j
   simp only [fI, Matrix.of_apply, Matrix.mul_diagonal, w', w, e', sgn, LinearEquiv.trans_apply]
   have hfl : eF hd (stdB j) = (if j = ⟨0, hd⟩ then (-1 : ℝ) else 1) • stdB j := by
    apply WithLp.ofLp_injective 2; ext k
    change (if k = ⟨0, hd⟩ then -(stdB j).ofLp k else (stdB j).ofLp k) = _
    simp only [stdB, PiLp.single_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hkj : k = j
    ·subst hkj; split_ifs <;> norm_num
    ·split_ifs <;> norm_num [Ne.symm hkj]
   rw [hfl, map_smul, map_smul, real_inner_smul_right, mul_comm]
  have hdsgn : (Matrix.diagonal sgn).det = -1 := by
   rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
   ·simp [sgn]
   ·intro k _ hk; simp [sgn, hk]
   ·intro h; exact (h (Finset.mem_univ _)).elim
  have hflip_left : (fI (stiefelFlip hd (gsOf x e)).1 w).det = -(fI (gsOf x e).1 w).det := by
   let S := Matrix.diagonal sgn
   have : fI (stiefelFlip hd (gsOf x e)).1 w = S * fI (gsOf x e).1 w := by
    ext i j
    simp only [fI, Matrix.of_apply, S, Matrix.diagonal_mul, stiefelFlip, sgn]
    split_ifs <;> simp [inner_neg_left]
   rw [this, Matrix.det_mul, hdsgn, neg_one_mul]
  have hpos_fl : 0 < (fI (stiefelFlip hd (gsOf x e)).1 w').det := by
   rw [hw', Matrix.det_mul, hflip_left, hdsgn]
   have := hgs_pos x e; linarith
  have hm := fIM (gsOf x e').1 (stiefelFlip hd (gsOf x e)) w' fun j => by rw [← hspan, hgs_span]; exact ⟨e' (stdB j), rfl⟩
  have hpos' := hgs_pos x e'
  rw [hm, Matrix.det_mul] at hpos'
  exact pos_of_mul_pos_left hpos' (le_of_lt hpos_fl)
 have hchart_cont : ∀ x₀ : M, let tr := trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀; ContinuousOn (fun x : M =>
    Quotient.mk (sE d) (if hx : x ∈ tr.baseSet then gsOf x (tr.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
    else gsOf x (LinearEquiv.refl ℝ _))) tr.baseSet := by
  intro x₀ tr
  rw [continuousOn_iff_continuous_domRestrict]
  let f : ↥tr.baseSet → Fin d → HB := fun x j =>
   L x.1 ((tr.continuousLinearEquivAt ℝ x.1 x.2).symm (stdB j))
  have hf : ∀ j, Continuous (fun x : ↥tr.baseSet => f x j) := fun j => by
   let secj : ↥tr.baseSet → TangentBundle (𝓡 d) M := fun x =>
    tr.toPartialHomeomorph.symm (x.1, stdB j)
   have hsecj : Continuous secj := tr.continuousOn_invFun.comp_continuous (csv.prodMk cCt) fun x => by rw [tr.target_eq]; exact ⟨x.2, trivial⟩
   refine (hbundle_cont.comp hsecj).congr fun x => ?_
   change L (secj x).1 (secj x).2 = L x.1 (tr.symm x.1 (stdB j))
   have : secj x = ⟨x.1, tr.symm x.1 (stdB j)⟩ := by
    have ht : (x.1, stdB j) ∈ tr.target := by rw [tr.target_eq]; exact ⟨x.2, trivial⟩
    have hs1 : secj x ∈ tr.source := tr.map_target ht
    have hs2 : (⟨x.1, tr.symm x.1 (stdB j)⟩ : TangentBundle (𝓡 d) M) ∈ tr.source := by
     rw [tr.mem_source]; exact x.2
    exact tr.injOn hs1 hs2 ((tr.apply_symm_apply ht).trans (tr.apply_mk_symm x.2 (stdB j)).symm)
   rw [this]
  have hli : ∀ x : ↥tr.baseSet, LinearIndependent ℝ (f x) := fun x => hli_frame x.1 (tr.continuousLinearEquivAt ℝ x.1 x.2).symm.toLinearEquiv
  have hgs : Continuous fun x : ↥tr.baseSet =>
    (⟨gramSchmidtNormed ℝ (f x), gramSchmidtNormed_orthonormal (hli x)⟩ : Stiefel d) :=
   Continuous.subtype_mk (continuous_pi (cg f hf hli)) _
  exact (continuous_coinduced_rng.comp hgs).congr fun x => by
   dsimp; rw [dif_pos x.2]; rfl
 let totFun : (tO hd M).Total → BSO d := fun p =>
  Quotient.liftOn p.2 (fun e => Quotient.mk (sE d) (gsOf p.1 e)) fun e₁ e₂ h => Quotient.sound (hgs_orient p.1 e₁ e₂ h)
 have htot_inv : ∀ p, totFun ((tO hd M).inv p) = (bO hd).inv (totFun p) := by
  rintro ⟨x, o⟩
  exact Quotient.inductionOn o fun e => Quotient.sound (hgs_flip x e)
 have htot_cont : Continuous totFun := by
  rw [continuous_def]
  intro U hU b x₀
  let tr := trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀
  cases b
  ·have hc := (hchart_cont x₀).isOpen_inter_preimage tr.open_baseSet hU
   convert hc using 1
   ext x
   constructor
   ·rintro ⟨hx, hmem⟩
    refine ⟨hx, ?_⟩
    change Quotient.mk (sE d) (if h : x ∈ tr.baseSet then _ else _) ∈ U
    rw [dif_pos hx]; exact hmem
   ·rintro ⟨hx, hmem⟩
    change Quotient.mk (sE d) (if h : x ∈ tr.baseSet then _ else _) ∈ U at hmem
    rw [dif_pos hx] at hmem; exact ⟨hx, hmem⟩
  ·have hU' : IsOpen ((bO hd).inv ⁻¹' U) := hU.preimage (bO hd).inv.continuous
   have hc := (hchart_cont x₀).isOpen_inter_preimage tr.open_baseSet hU'
   convert hc using 1
   ext x
   constructor
   ·rintro ⟨hx, hmem⟩
    refine ⟨hx, ?_⟩
    change (bO hd).inv (Quotient.mk (sE d) (if h : x ∈ tr.baseSet then _ else _)) ∈ U
    rw [dif_pos hx]
    have := htot_inv ⟨x, cO d M x₀ x hx⟩
    exact this ▸ hmem
   ·rintro ⟨hx, hmem⟩
    change (bO hd).inv (Quotient.mk (sE d) (if h : x ∈ tr.baseSet then _ else _)) ∈ U at hmem
    rw [dif_pos hx] at hmem
    refine ⟨hx, ?_⟩
    have := htot_inv ⟨x, cO d M x₀ x hx⟩
    change totFun ((tO hd M).inv ⟨x, cO d M x₀ x hx⟩) ∈ U
    rw [this]; exact hmem
 let mapFun : M → BO d := fun x =>
  Quotient.mk (bE d) (gsOf x (LinearEquiv.refl ℝ (EucS d)))
 have hmap_cont : Continuous mapFun := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let tr := trivializationAt (EucS d) (TangentSpace (𝓡 d)) x₀
  have hmem : x₀ ∈ tr.baseSet := by
   rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source _ x₀
  have hc : ContinuousOn (fun x => (bO hd).proj (Quotient.mk (sE d) (if hx : x ∈ tr.baseSet then gsOf x (tr.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv else gsOf x (LinearEquiv.refl ℝ _)))) tr.baseSet := (bO hd).proj.continuous.comp_continuousOn (hchart_cont x₀)
  refine (hc.continuousAt (tr.open_baseSet.mem_nhds hmem)).congr ?_
  filter_upwards [tr.open_baseSet.mem_nhds hmem] with x hx
  dsimp [mapFun]; rw [dif_pos hx]
  exact Quotient.sound ((hgs_span x _).trans (hgs_span x _).symm)
 let mapC : C(M, BO d) := ⟨mapFun, hmap_cont⟩
 have htaut : ∀ x : M, bT (mapC x) = LinearMap.range (L x).toLinearMap := fun x => hgs_span x _
 let fibIso (x : M) : TangentSpace (𝓡 d) x ≃ₗ[ℝ] ↥(bT (mapC x)) := (LinearEquiv.ofInjective (L x).toLinearMap (hLinj x)).trans (LinearEquiv.ofEq _ _ (htaut x).symm)
 refine ⟨{
  map := mapC
  fiberIso := fibIso
  continuous_bundleMap := hbundle_cont
  orientMap :=
   {base := mapC
    total := ⟨totFun, htot_cont⟩
    proj_comp := fun ⟨x, o⟩ => Quotient.inductionOn o fun e =>
     Quotient.sound ((hgs_span x e).trans (hgs_span x _).symm)
    inv_comp := htot_inv }
  orientMap_base := rfl
  orientMap_pos := fun x e v hv => by
   have hrel : (sE d).r (gsOf x e) v := Quotient.exact hv
   obtain ⟨hspan, hpos⟩ := (bS _ _).1 hrel
   let w (j : Fin d) := L x (e (stdB j))
   have hm := fIM (gsOf x e).1 v w fun j => by rw [← hspan, hgs_span]; exact ⟨e (stdB j), rfl⟩
   have hgw := hgs_pos x e
   rw [hm, Matrix.det_mul] at hgw
   exact pos_of_mul_pos_right hgw (le_of_lt hpos) }⟩
abbrev SC (E : Type*) [TopologicalSpace E] (k : ℕ) : Type _ := C(SD k, E) →₀ ℤ
def sB {E : Type*} [TopologicalSpace E] : (k : ℕ) → SC E (k + 1) →+ SC E k
 | k => Finsupp.liftAddHom fun σ =>
   {toFun := fun m =>
     m • ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (xF i)) (1 : ℤ)
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b _ }
lemma sBs {E : Type*} [TopologicalSpace E] (k : ℕ) (σ : C(SD (k + 1), E)) : sB k (Finsupp.single σ 1) = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (xF i)) 1 := by
 simp [sB]
def sC0 {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k : ℕ) : SC E₁ k →+ SC E₂ k := Finsupp.liftAddHom fun σ =>
  {toFun := fun m => Finsupp.single (f.comp σ) m
   map_zero' := Finsupp.single_zero _
   map_add' := fun a b => Finsupp.single_add _ a b }
lemma sCM {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k : ℕ) (σ : C(SD k, E₁)) (m : ℤ) :
  sC0 f k (Finsupp.single σ m) = Finsupp.single (f.comp σ) m := by
 simp [sC0]
lemma sC2 {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k : ℕ) (z : SC E₁ (k + 1)) :
  sC0 f k (sB k z) = sB k (sC0 f (k + 1) z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => ?_
 have h1 : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
 rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, sCM, sBs, sBs, map_sum]
 congr 1; refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_zsmul, sCM]; rfl
def eS {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] {k : ℕ} (c : C(SD k, E) → A) : SC E k →+ A := Finsupp.liftAddHom fun σ =>
  {toFun := fun m => m • c σ
   map_zero' := zero_smul _ _
   map_add' := fun a b => add_smul a b _ }
lemma eSC {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] {k : ℕ} (c : C(SD k, E) → A) (σ : C(SD k, E)) (m : ℤ) :
  eS c (Finsupp.single σ m) = m • c σ := by
 simp [eS]
lemma eS2 {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] {k : ℕ} (c₁ c₂ : C(SD k, E) → A) (z : SC E k) :
  eS (c₁ + c₂) z = eS c₁ z + eS c₂ z := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]; abel) fun σ m => ?_
 simp [eSC, smul_add]
lemma eS4 {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] {k : ℕ} (z : SC E k) :
  eS (0 : C(SD k, E) → A) z = 0 := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by simp [eSC]
lemma eS9 {E : Type*} [TopologicalSpace E] {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) {k : ℕ} (c : C(SD k, E) → A) (z : SC E k) :
  eS (fun σ => φ (c σ)) z = φ (eS c z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by simp [eSC]
lemma eS6 {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] {A : Type*} [AddCommGroup A] (f : C(E₁, E₂)) {k : ℕ} (c : C(SD k, E₂) → A) (z : SC E₁ k) :
  eS c (sC0 f k z) = eS (fun σ => c (f.comp σ)) z := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by simp [sCM, eSC]
lemma eS5 {X : Type} [TopologicalSpace X] (P : DC X) {A : Type*} [AddCommGroup A] {k : ℕ} (c : ↥(TK P k A)) (z : SC P.Total k) :
  eS c.1 (sC0 P.inv k z) = -eS c.1 z := by
 rw [eS6]
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by rw [map_add, map_add, ha, hb, neg_add]) fun σ m => by
   simp [eSC, c.2 σ]
lemma eS3 {X : Type} [TopologicalSpace X] (P : DC X) {A : Type*} [AddCommGroup A] (k : ℕ) (c : ↥(TK P k A)) (z : SC P.Total (k + 1)) :
  eS c.1 (sB k z) = eS (tD P k A c).1 z := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => ?_
 have h1 : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
 rw [h1, map_zsmul, map_zsmul, map_zsmul, sBs, eSC, one_smul, map_sum]
 congr 1
 refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, eSC, one_smul]
lemma eS0 {E : Type*} [TopologicalSpace E] {A : Type*} [AddCommGroup A] {k : ℕ} (c : C(SD k, E) → A) (z : SC E k) (h : ∀ σ ∈ z.support, c σ = 0) :
  eS c z = 0 := by
 classical
 conv_lhs => rw [← Finsupp.sum_single z]
 rw [map_finsuppSum]
 exact Finset.sum_eq_zero fun σ hσ => by dsimp; rw [eSC, h σ hσ, smul_zero]
def sI {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {k : ℕ} (σ : C(SD k, P.Total)) : Prop := ∀ t : SD k, P.proj (σ t) ∈ W
lemma sIS {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {k : ℕ} (σ : C(SD k, P.Total)) :
  sI P W (P.inv.comp σ) ↔ sI P W σ := by
 simp [sI, P.proj_inv]
lemma sI0 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {k l : ℕ} {σ : C(SD k, P.Total)} (h : sI P W σ) (g : C(SD l, SD k)) :
  sI P W (σ.comp g) := fun t => h (g t)
def RC {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup ↥(TK P k A) where
 carrier := { c | ∀ σ, sI P W σ → c.1 σ = 0 }
 zero_mem' _ _ := rfl
 add_mem' {c₁ c₂} h₁ h₂ σ hσ := by change c₁.1 σ + c₂.1 σ = 0; rw [h₁ σ hσ, h₂ σ hσ, add_zero]
 neg_mem' {c} h σ hσ := by change -c.1 σ = 0; rw [h σ hσ, neg_zero]
def rC {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(RC P W k A) →+ ↥(RC P W (k + 1) A) where
 toFun c := ⟨tD P k A c.1, fun σ hσ => by
   change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c.1.1 (σ.comp (xF i))) = 0
   exact Finset.sum_eq_zero fun i _ => by
    have h0 : c.1.1 (σ.comp (xF i)) = 0 := c.2 _ (sI0 P W hσ (xF i))
    rw [h0, smul_zero]⟩
 map_zero' := Subtype.ext (map_zero _)
 map_add' c₁ c₂ := Subtype.ext (map_add (tD P k A) c₁.1 c₂.1)
lemma rCc {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(RC P W k A)) : rC P W (k + 1) A (rC P W k A c) = 0 := Subtype.ext (tCc P k A c.1)
def RC1 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup ↥(RC P W k A) := (rC P W k A).ker
def RC2 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) : (k : ℕ) → (A : Type*) → [AddCommGroup A] → AddSubgroup ↥(RC P W k A)
 | 0, _, _ => ⊥
 | m + 1, A, _ => (rC P W m A).range
def RC0 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : Type _ := ↥(RC1 P W k A) ⧸ (RC2 P W k A).comap (RC1 P W k A).subtype
local instance iAC {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : AddCommGroup (RC0 P W k A) := QuotientAddGroup.Quotient.addCommGroup _
def rC0 {X : Type} [TopologicalSpace X] {P : DC X} {W : Set X} {k : ℕ} {A : Type*} [AddCommGroup A] : ↥(RC1 P W k A) →+ RC0 P W k A := QuotientAddGroup.mk' _
lemma rCs {X : Type} [TopologicalSpace X] {P : DC X} {W : Set X} {k : ℕ} {A : Type*} [AddCommGroup A] :
  Function.Surjective (rC0 (P := P) (W := W) (k := k) (A := A)) :=
 QuotientAddGroup.mk'_surjective _
lemma rCe {X : Type} [TopologicalSpace X] {P : DC X} {W : Set X} {k : ℕ} {A : Type*} [AddCommGroup A] (u : ↥(RC1 P W k A)) : rC0 u = 0 ↔ u.1 ∈ RC2 P W k A := QuotientAddGroup.eq_zero_iff u
def lRC {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] {P₁ : DC X₁} {P₂ : DC X₂} {W₁ : Set X₁} {W₂ : Set X₂} {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] (Φ : ∀ r, ↥(RC P₁ W₁ r A₁) →+ ↥(RC P₂ W₂ r A₂)) (hcomm : ∀ r c, rC P₂ W₂ r A₂ (Φ r c) = Φ (r + 1) (rC P₁ W₁ r A₁ c)) (k : ℕ) : RC0 P₁ W₁ k A₁ →+ RC0 P₂ W₂ k A₂ := let cm (r : ℕ) : ↥(RC1 P₁ W₁ r A₁) →+ ↥(RC1 P₂ W₂ r A₂) :=
  {toFun := fun u => ⟨Φ r u.1, by
    change rC P₂ W₂ r A₂ (Φ r u.1) = 0
    rw [hcomm, u.2, map_zero]⟩
   map_zero' := Subtype.ext (map_zero _)
   map_add' := fun u v => Subtype.ext (map_add (Φ r) u.1 v.1) }
 match k with
 | 0 =>
  QuotientAddGroup.map _ _ (cm 0) fun u hu => by
   have hu0 : u = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hu)
   show cm 0 u ∈ (RC2 P₂ W₂ 0 A₂).comap (RC1 P₂ W₂ 0 A₂).subtype
   rw [hu0, map_zero]; exact AddSubgroup.zero_mem _
 | m + 1 =>
  QuotientAddGroup.map _ _ (cm (m + 1)) fun _ ⟨b, hb⟩ =>
   ⟨Φ m b, (hcomm m b).trans (congrArg _ hb)⟩
lemma lR {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] {P₁ : DC X₁} {P₂ : DC X₂} {W₁ : Set X₁} {W₂ : Set X₂} {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] (Φ : ∀ r, ↥(RC P₁ W₁ r A₁) →+ ↥(RC P₂ W₂ r A₂)) (hcomm : ∀ r c, rC P₂ W₂ r A₂ (Φ r c) = Φ (r + 1) (rC P₁ W₁ r A₁ c)) (k : ℕ) (u : ↥(RC1 P₁ W₁ k A₁)) : lRC Φ hcomm k (rC0 u) = rC0 ⟨Φ k u.1, (hcomm k u.1).trans ((congrArg (Φ (k + 1)) u.2).trans (map_zero _))⟩ := by
 cases k <;> rfl
lemma lR0 {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] {P₁ : DC X₁} {P₂ : DC X₂} {W₁ : Set X₁} {W₂ : Set X₂} {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] (Φ Ψ : ∀ r, ↥(RC P₁ W₁ r A₁) →+ ↥(RC P₂ W₂ r A₂)) (hΦ : ∀ r c, rC P₂ W₂ r A₂ (Φ r c) = Φ (r + 1) (rC P₁ W₁ r A₁ c)) (hΨ : ∀ r c, rC P₂ W₂ r A₂ (Ψ r c) = Ψ (r + 1) (rC P₁ W₁ r A₁ c)) (K : ∀ r, ↥(RC P₁ W₁ (r + 1) A₁) →+ ↥(RC P₂ W₂ r A₂)) (hK0 : ∀ c, Φ 0 c - Ψ 0 c = K 0 (rC P₁ W₁ 0 A₁ c)) (hKs : ∀ r c, Φ (r + 1) c - Ψ (r + 1) c = rC P₂ W₂ r A₂ (K r c) + K (r + 1) (rC P₁ W₁ (r + 1) A₁ c)) (k : ℕ) :
  lRC Φ hΦ k = lRC Ψ hΨ k := by
 ext x
 obtain ⟨u, rfl⟩ := rCs x
 rw [lR, lR]
 refine sub_eq_zero.1 ?_
 rw [← map_sub, rCe]
 cases k with
 | zero =>
  change Φ 0 u.1 - Ψ 0 u.1 = 0
  rw [hK0 u.1, u.2, map_zero]
 | succ r =>
  refine ⟨K r u.1, ?_⟩
  have hdu : rC P₁ W₁ (r + 1) A₁ u.1 = 0 := u.2
  have hzero : K (r + 1) (rC P₁ W₁ (r + 1) A₁ u.1) = 0 := (congrArg (K (r + 1)) hdu).trans (K (r + 1)).map_zero
  exact ((add_zero _).symm.trans (congrArg (_ + ·) hzero.symm)).trans (hKs r u.1).symm
def rPC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, F.base x ∈ W₂) (A : Type*) [AddCommGroup A] (r : ℕ) : ↥(RC Q W₂ r A) →+ ↥(RC P W₁ r A) where
 toFun c := ⟨F.pullbackCochain r A c.1, fun σ hσ =>
  c.2 (F.total.comp σ) fun t => by
   change Q.proj (F.total (σ t)) ∈ W₂
   rw [F.proj_comp]; exact hW _ (hσ t)⟩
 map_zero' := rfl
 map_add' _ _ := rfl
def rP {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, F.base x ∈ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 Q W₂ k A →+ RC0 P W₁ k A := lRC (rPC F hW A) (fun _ _ => rfl) k
def cmI (X : Type) [TopologicalSpace X] (P : DC X) : CM P P := ⟨ContinuousMap.id X, ContinuousMap.id P.Total, fun _ => rfl, fun _ => rfl⟩
def cmC {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {P : DC X} {Q : DC Y} {R : DC Z} (G : CM Q R) (F : CM P Q) : CM P R where
 base := G.base.comp F.base
 total := G.total.comp F.total
 proj_comp e := (G.proj_comp (F.total e)).trans (congrArg G.base (F.proj_comp e))
 inv_comp e := (congrArg G.total (F.inv_comp e)).trans (G.inv_comp (F.total e))
def rM {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₂ ⊆ W₁) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 P W₁ k A →+ RC0 P W₂ k A := rP (cmI X P) (fun _ hx => h hx) k A
lemma rPi {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 P W k A) :
  rP (cmI X P) (fun _ h => h) k A α = α := by
 obtain ⟨u, rfl⟩ := rCs α
 exact lR _ _ k u
lemma rPc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {P : DC X} {Q : DC Y} {R : DC Z} (G : CM Q R) (F : CM P Q) {W₁ : Set X} {W₂ : Set Y} {W₃ : Set Z} (hF : ∀ x ∈ W₁, F.base x ∈ W₂) (hG : ∀ y ∈ W₂, G.base y ∈ W₃) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 R W₃ k A) : rP F hF k A (rP G hG k A α) = rP (cmC G F) (fun x hx => hG _ (hF x hx)) k A α := by
 obtain ⟨u, rfl⟩ := rCs α
 cases k <;> rfl
def rCC {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (r : ℕ) : ↥(RC P W r A) →+ ↥(RC P W r B) where
 toFun c := ⟨tCC P φ r c.1, fun σ hσ => by
  change φ (c.1.1 σ) = 0; rw [c.2 σ hσ, map_zero]⟩
 map_zero' := Subtype.ext (map_zero _)
 map_add' c₁ c₂ := Subtype.ext (map_add (tCC P φ r) c₁.1 c₂.1)
def rCM {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) : RC0 P W k A →+ RC0 P W k B := lRC (rCC P W φ) (fun r c => Subtype.ext (tC1 P φ r c.1)) k
lemma rP1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, F.base x ∈ W₂) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (α : RC0 Q W₂ k A) :
  rCM P W₁ φ k (rP F hW k A α) = rP F hW k B (rCM Q W₂ φ k α) := by
 obtain ⟨u, rfl⟩ := rCs α
 cases k <;> rfl
def rEE {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ) (A : Type*) [AddCommGroup A] :
  RC0 P ∅ k A ≃+ TH P k A := by
 let toCoc : ↥(RC1 P ∅ k A) →+ ↥(TwistedCocycle P k A) :=
  {toFun := fun u => ⟨u.1.1, congrArg Subtype.val u.2⟩
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
 let ofCoc : ↥(TwistedCocycle P k A) →+ ↥(RC1 P ∅ k A) :=
  {toFun := fun u =>
    ⟨⟨u.1, fun _ hσ => False.elim (hσ (sV 0))⟩, Subtype.ext u.2⟩
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
 let toH : RC0 P ∅ k A →+ TH P k A := QuotientAddGroup.map _ _ toCoc fun u hu => by
   cases k with
   | zero =>
    have : u = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hu)
    show toCoc u ∈ (TwistedCoboundary P 0 A).comap (TwistedCocycle P 0 A).subtype
    rw [this, map_zero]; exact AddSubgroup.zero_mem _
   | succ m =>
    obtain ⟨b, hb⟩ := hu
    exact ⟨b.1, congrArg Subtype.val hb⟩
 let ofH : TH P k A →+ RC0 P ∅ k A := QuotientAddGroup.map _ _ ofCoc fun u hu => by
   cases k with
   | zero =>
    have : u = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hu)
    show ofCoc u ∈ (RC2 P ∅ 0 A).comap (RC1 P ∅ 0 A).subtype
    rw [this, map_zero]; exact AddSubgroup.zero_mem _
   | succ m =>
    obtain ⟨b, hb⟩ := hu
    exact ⟨⟨b, fun _ hσ => False.elim (hσ (sV 0))⟩, Subtype.ext hb⟩
 exact
  {toFun := toH
   invFun := ofH
   left_inv := fun x => by obtain ⟨u, rfl⟩ := rCs x; rfl
   right_inv := fun x => by obtain ⟨u, rfl⟩ := tCs x; rfl
   map_add' := toH.map_add }
lemma rE0 {X : Type} [TopologicalSpace X] (P : DC X) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (α : RC0 P ∅ k A) : tCM P φ k (rEE P k A α) = rEE P k B (rCM P ∅ φ k α) := by
 obtain ⟨u, rfl⟩ := rCs α
 cases k <;> exact rfl
lemma rCu {X : Type} [TopologicalSpace X] (P : DC X) (k : ℕ)
  {A : Type*} [AddCommGroup A] (α : RC0 P Set.univ k A) : α = 0 := by
 obtain ⟨u, rfl⟩ := rCs α
 have hu0 : u = 0 := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ =>
  u.1.2 σ fun _ => trivial)))
 rw [hu0, map_zero]
structure RCH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F₀ F₁ : CM P Q) (W₁ : Set X) (W₂ : Set Y) where
 baseH : C(X × Set.Icc (0 : ℝ) 1, Y)
 totalH : C(P.Total × Set.Icc (0 : ℝ) 1, Q.Total)
 proj_comp : ∀ e s, Q.proj (totalH (e, s)) = baseH (P.proj e, s)
 inv_comp : ∀ e s, totalH (P.inv e, s) = Q.inv (totalH (e, s))
 at_zero : ∀ e, totalH (e, ⟨0, by norm_num⟩) = F₀.total e
 at_one : ∀ e, totalH (e, ⟨1, by norm_num⟩) = F₁.total e
 map_rel : ∀ x ∈ W₁, ∀ s, baseH (x, s) ∈ W₂
def pS (k : ℕ) (j : Fin (k + 1)) : C(SD (k + 1), SD k × Set.Icc (0 : ℝ) 1) where
 toFun t :=
  let u : Fin (k + 1) → ℝ := fun r =>
   if hr1 : r.1 < j.1 then t ⟨r.1, by omega⟩
   else if r.1 = j.1 then t ⟨j.1, by omega⟩ + t ⟨j.1 + 1, by omega⟩
   else t ⟨r.1 + 1, by omega⟩
  let s : ℝ := ∑ l : Fin (k + 2), if j.1 < l.1 then t l else 0
  (⟨u, ⟨fun r => by
    dsimp [u]; split_ifs
    ·exact t.2.1 _
    ·exact add_nonneg (t.2.1 _) (t.2.1 _)
    ·exact t.2.1 _,
   by
    have hsum : (∑ r : Fin (k + 1), u r) = ∑ l : Fin (k + 2), t l := by
     let j0 : Fin (k + 2) := ⟨j.1, by omega⟩
     let j1 : Fin (k + 2) := ⟨j.1 + 1, by omega⟩
     rw [← Finset.add_sum_erase _ u (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun l => t l) (Finset.mem_univ j1)]
     have huj : u j = t j0 + t j1 := by simp [u, j0, j1]
     rw [huj, add_comm (t j0) (t j1), add_assoc]
     refine congrArg (t j1 + ·) ?_
     have hj0_mem : j0 ∈ (Finset.univ : Finset (Fin (k + 2))).erase j1 := Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega,
       Finset.mem_univ _⟩
     rw [← Finset.add_sum_erase _ (fun l => t l) hj0_mem]
     refine congrArg (t j0 + ·) ?_
     have hjlt := j.2
     let fwd : Fin (k + 1) → Fin (k + 2) := fun r =>
      if hr : r.1 < j.1 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by have := r.2; omega⟩
     let bwd : Fin (k + 2) → Fin (k + 1) := fun l =>
      if hl : l.1 < j.1 then ⟨l.1, by omega⟩ else ⟨l.1 - 1, by have := l.2; omega⟩
     refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
     ·intro r hr
      have hrne : r.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩⟩
      ·have hv := congrArg Fin.val h; dsimp only [fwd, j0] at hv; by_cases h' : r.1 < j.1 <;> simp [h'] at hv <;> omega
      ·have hv := congrArg Fin.val h; dsimp only [fwd, j1] at hv; by_cases h' : r.1 < j.1 <;> simp [h'] at hv <;> omega
     ·intro l hl
      have hl0 : l.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
      have hl1 : l.1 ≠ j.1 + 1 := fun h =>
       (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1 (Fin.ext h)
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
      have hv := congrArg Fin.val h; dsimp only [bwd] at hv; by_cases h' : l.1 < j.1 <;> simp [h'] at hv <;> omega
     ·intro r hr
      have hrne : r.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
      apply Fin.ext; dsimp only [fwd, bwd]
      by_cases h : r.1 < j.1
      ·simp only [dif_pos h]
      ·simp only [dif_neg h]; have h2 : ¬ r.1 + 1 < j.1 := by omega
       simp only [dif_neg h2, Nat.add_sub_cancel]
     ·intro l hl
      have hl0 : l.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
      have hl1 : l.1 ≠ j.1 + 1 := fun h =>
       (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1 (Fin.ext h)
      apply Fin.ext; dsimp only [fwd, bwd]
      by_cases h : l.1 < j.1
      ·simp only [dif_pos h]
      ·simp only [dif_neg h]; have h2 : ¬ l.1 - 1 < j.1 := by omega
       simp only [dif_neg h2]; omega
     ·intro r hr
      have hrne : r.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
      dsimp [u, fwd]; split_ifs <;> rfl
    exact hsum.trans t.2.2⟩⟩,
  ⟨s, Finset.sum_nonneg fun l _ => by split_ifs <;> [exact t.2.1 l; exact le_rfl],
   (Finset.sum_le_sum fun l _ => by split_ifs <;> [exact le_rfl; exact t.2.1 l]).trans
    (le_of_eq t.2.2)⟩)
 continuous_toFun := by
  refine (Continuous.subtype_mk (continuous_pi fun r => ?_) _).prodMk (Continuous.subtype_mk (continuous_finsetSum _ fun l _ => ?_) _)
  ·split_ifs
   ·exact (continuous_apply _).comp csv
   ·exact ((continuous_apply _).comp csv).add ((continuous_apply _).comp csv)
   ·exact (continuous_apply _).comp csv
  ·split_ifs
   ·exact (continuous_apply l).comp csv
   ·exact cCt
lemma pfd {k : ℕ} (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1) : (pS k j).comp (xF ⟨j.1 + 1, by omega⟩) =
   (pS k ⟨j.1 + 1, hj⟩).comp (xF ⟨j.1 + 1, by omega⟩) := by
 ext t : 1
 refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Subtype.ext ?_)
 ·simp only [ContinuousMap.comp_apply, pS, ContinuousMap.coe_mk, sFv]
  by_cases h1 : r.1 < j.1
  ·have h1' : r.1 < j.1 + 1 := by omega
   simp [h1, h1']
  ·by_cases h2 : r.1 = j.1
   ·have h2' : r.1 < j.1 + 1 := by omega
    have hn : ¬ r.1 + 1 < j.1 + 1 := by omega
    have he : r.1 + 1 = j.1 + 1 := by omega
    simp [h2]
   ·by_cases h3 : r.1 = j.1 + 1
    ·have hn1 : ¬ r.1 < j.1 + 1 := by omega
     have hn2 : ¬ r.1 + 1 < j.1 + 1 := by omega
     have hn3 : r.1 + 1 ≠ j.1 + 1 := by omega
     have hn4 : ¬ r.1 + 2 < j.1 + 1 := by omega
     have hn5 : r.1 + 2 ≠ j.1 + 1 := by omega
     simp [h3]
    ·have hn1 : ¬ r.1 < j.1 + 1 := by omega
     have hn2 : ¬ r.1 + 1 < j.1 + 1 := by omega
     have hn3 : r.1 + 1 ≠ j.1 + 1 := by omega
     simp [h1, h2, h3, hn1, hn2]
 ·simp only [ContinuousMap.comp_apply, pS, ContinuousMap.coe_mk, sFv]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> first | rfl | (exfalso; omega)
lemma pf (k : ℕ) (t : SD k) :
  pS k 0 (xF 0 t) = (t, ⟨1, by norm_num⟩) := by
 refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Subtype.ext ?_)
 ·simp only [pS, ContinuousMap.coe_mk, sFv, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  by_cases hr0 : r.1 = 0
  ·rw [if_pos hr0]; exact (zero_add _).trans (congrArg t.1 (Fin.ext hr0.symm))
  ·rw [if_neg hr0]; rfl
 ·change (∑ l : Fin (k + 2), if 0 < l.1 then xF 0 t l else 0) = 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_succ, Nat.succ_pos', zero_add]
  have : (∑ x : Fin (k + 1), simplexFace 0 t x.succ) = ∑ x : Fin (k + 1), t.1 x := Finset.sum_congr rfl fun x _ => by rw [sFv]; simp only [Fin.val_succ]; rfl
  exact this.trans t.2.2
lemma pfb (k : ℕ) (t : SD k) :
  pS k (Fin.last k) (xF (Fin.last (k + 1)) t) = (t, ⟨0, by norm_num⟩) := by
 refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Subtype.ext ?_)
 ·simp only [pS, ContinuousMap.coe_mk, sFv, Fin.val_last]
  have hrlt := r.2
  by_cases hr : r.1 < k
  ·have hr1 : r.1 < k + 1 := by omega
   rw [dif_pos hr, dif_pos hr1]; rfl
  ·have hreq : r.1 = k := by omega
   have hk1 : k < k + 1 := by omega
   simp only [dif_neg hr, if_pos hreq, dif_pos hk1, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, add_zero]
   exact congrArg t.1 (Fin.ext hreq.symm)
 ·change (∑ l : Fin (k + 2), if k < l.1 then xF (Fin.last (k + 1)) t l else 0) = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  ·have hle : l.1 = k + 1 := by omega
   simp [sFv, Fin.val_last, hle]
  ·rfl
lemma pf0 {k : ℕ} (j : Fin (k + 2)) (i : Fin (k + 3)) (hij : i.1 < j.1) (t : SD (k + 1)) : pS (k + 1) j (xF i t) = (xF ⟨i.1, by omega⟩ (pS k ⟨j.1 - 1, by omega⟩ t).1,
    (pS k ⟨j.1 - 1, by omega⟩ t).2) := by
 refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Subtype.ext ?_)
 ·let pj := pS k ⟨j.1 - 1, by omega⟩ t
  have hlhs : ((pS (k + 1) j (xF i t)).1 : SD (k + 1)) r = (if hr1 : r.1 < j.1 then xF i t ⟨r.1, by omega⟩
     else if r.1 = j.1 then xF i t ⟨j.1, by omega⟩ + xF i t ⟨j.1 + 1, by omega⟩
     else xF i t ⟨r.1 + 1, by omega⟩) := rfl
  have hrhs : (xF ⟨i.1, by omega⟩ pj.1) r =
    (if hr1 : r.1 < i.1 then pj.1 ⟨r.1, by omega⟩
     else if r.1 = i.1 then 0 else pj.1 ⟨r.1 - 1, by omega⟩) := sFv _ _ r
  have hpj : ∀ q : Fin (k + 1), pj.1 q = (if hr1 : q.1 < j.1 - 1 then t ⟨q.1, by omega⟩
     else if q.1 = j.1 - 1 then t ⟨j.1 - 1, by omega⟩ + t ⟨j.1 - 1 + 1, by omega⟩
     else t ⟨q.1 + 1, by omega⟩) := fun _ => rfl
  change (pS (k + 1) j (xF i t)).1 r = (xF ⟨i.1, by omega⟩ pj.1) r
  rw [hlhs, hrhs]; simp only [sFv, hpj]
  by_cases h1 : r.1 < i.1
  ·rw [dif_pos (by omega : r.1 < j.1), dif_pos h1, dif_pos h1, dif_pos (by omega : r.1 < j.1 - 1)]
  ·by_cases h2 : r.1 = i.1
   ·rw [dif_pos (by omega : r.1 < j.1), dif_neg h1, if_pos h2, dif_neg h1, if_pos h2]
   ·have higt : i.1 < r.1 := by omega
    rw [dif_neg h1, if_neg h2]
    by_cases h3 : r.1 < j.1
    ·rw [dif_pos h3, dif_neg h1, if_neg h2, dif_pos (by omega : r.1 - 1 < j.1 - 1)]
    ·by_cases h4 : r.1 = j.1
     ·rw [dif_neg h3, if_pos h4, dif_neg (by omega : ¬ j.1 < i.1),
       if_neg (by omega : j.1 ≠ i.1), dif_neg (by omega : ¬ j.1 + 1 < i.1),
       if_neg (by omega : j.1 + 1 ≠ i.1), dif_neg (by omega : ¬ r.1 - 1 < j.1 - 1),
       if_pos (by omega : r.1 - 1 = j.1 - 1)]
      rw [dif_neg h1, if_neg h2]
      exact congrArg₂ (· + ·) rfl (congrArg t.1 (Fin.ext (by dsimp; omega)))
     ·rw [dif_neg h3, if_neg h4, dif_neg (by omega : ¬ r.1 + 1 < i.1),
       if_neg (by omega : r.1 + 1 ≠ i.1), dif_neg (by omega : ¬ r.1 - 1 < j.1 - 1),
       dif_neg h1, if_neg h2, if_neg (by omega : r.1 - 1 ≠ j.1 - 1)]
      exact congrArg t.1 (Fin.ext (by dsimp; omega))
 ·simp only [pS, ContinuousMap.coe_mk, sFv]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi0 : (if j.1 < i.1 then (if hr1 : i.1 < i.1 then t ⟨i.1, by omega⟩
     else if i.1 = i.1 then 0 else t ⟨i.1 - 1, by omega⟩) else 0) = 0 :=
   if_neg (by have := hij; omega)
  rw [hi0, zero_add]
  have hilt := i.2
  have hilt := i.2
  let fwd : Fin (k + 3) → Fin (k + 2) := fun l =>
   if hl : l.1 < i.1 then ⟨l.1, by omega⟩ else ⟨l.1 - 1, by have := l.2; omega⟩
  let bwd : Fin (k + 2) → Fin (k + 3) := fun m =>
   if hm : m.1 < i.1 then ⟨m.1, by omega⟩ else ⟨m.1 + 1, by have := m.2; omega⟩
  refine Finset.sum_nbij' fwd bwd (fun _ _ => Finset.mem_univ _) (fun m _ => Finset.mem_erase.2 ⟨fun h => by
    have hv := congrArg Fin.val h; dsimp only [bwd] at hv; by_cases h' : m.1 < i.1 <;> simp [h'] at hv <;> omega,
    Finset.mem_univ _⟩)
   (fun l hl => by
    have hne : l.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    apply Fin.ext; dsimp only [fwd, bwd]
    by_cases h : l.1 < i.1
    ·simp only [dif_pos h]
    ·have h2 : ¬ l.1 - 1 < i.1 := by omega
     simp only [dif_neg h, dif_neg h2]; omega)
   (fun m _ => by
    apply Fin.ext; dsimp only [fwd, bwd]
    by_cases h : m.1 < i.1
    ·simp only [dif_pos h]
    ·have h2 : ¬ m.1 + 1 < i.1 := by omega
     simp only [dif_neg h, dif_neg h2]; omega)
   (fun l hl => by
    have hne : l.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    dsimp [fwd]
    by_cases h : l.1 < i.1
    ·rw [dif_pos h]; split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
    ·rw [dif_neg h]; split_ifs <;> first | rfl | (exfalso; (try dsimp at *); omega))
lemma pfa {k : ℕ} (j : Fin (k + 2)) (i : Fin (k + 3)) (hij : j.1 + 1 < i.1) (t : SD (k + 1)) : pS (k + 1) j (xF i t) = (xF ⟨i.1 - 1, by omega⟩ (pS k ⟨j.1, by omega⟩ t).1,
    (pS k ⟨j.1, by omega⟩ t).2) := by
 refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Subtype.ext ?_)
 ·let pj := pS k ⟨j.1, by omega⟩ t
  have hlhs : ((pS (k + 1) j (xF i t)).1 : SD (k + 1)) r = (if hr1 : r.1 < j.1 then xF i t ⟨r.1, by omega⟩
     else if r.1 = j.1 then xF i t ⟨j.1, by omega⟩ + xF i t ⟨j.1 + 1, by omega⟩
     else xF i t ⟨r.1 + 1, by omega⟩) := rfl
  have hrhs : (xF ⟨i.1 - 1, by omega⟩ pj.1) r =
    (if hr1 : r.1 < i.1 - 1 then pj.1 ⟨r.1, by omega⟩
     else if r.1 = i.1 - 1 then 0 else pj.1 ⟨r.1 - 1, by omega⟩) := sFv _ _ r
  have hpj : ∀ q : Fin (k + 1), pj.1 q = (if hr1 : q.1 < j.1 then t ⟨q.1, by omega⟩
     else if q.1 = j.1 then t ⟨j.1, by omega⟩ + t ⟨j.1 + 1, by omega⟩
     else t ⟨q.1 + 1, by omega⟩) := fun _ => rfl
  change (pS (k + 1) j (xF i t)).1 r = (xF ⟨i.1 - 1, by omega⟩ pj.1) r
  rw [hlhs, hrhs]; simp only [sFv, hpj]
  by_cases h1 : r.1 < j.1
  ·rw [dif_pos h1, dif_pos (by omega : r.1 < i.1), dif_pos (by omega : r.1 < i.1 - 1), dif_pos h1]
  ·by_cases h2 : r.1 = j.1
   ·rw [dif_neg h1, if_pos h2, dif_pos (by omega : j.1 < i.1),
     dif_pos (by omega : j.1 + 1 < i.1), dif_pos (by omega : r.1 < i.1 - 1),
     dif_neg h1, if_pos h2]
   ·rw [dif_neg h1, if_neg h2]
    by_cases h3 : r.1 < i.1 - 1
    ·rw [dif_pos (by omega : r.1 + 1 < i.1), dif_pos h3, dif_neg h1, if_neg h2]
    ·by_cases h4 : r.1 = i.1 - 1
     ·rw [dif_neg (by omega : ¬ r.1 + 1 < i.1), if_pos (by omega : r.1 + 1 = i.1),
       dif_neg h3, if_pos h4]
     ·rw [dif_neg (by omega : ¬ r.1 + 1 < i.1), if_neg (by omega : r.1 + 1 ≠ i.1),
       dif_neg h3, if_neg h4, dif_neg (by omega : ¬ r.1 - 1 < j.1),
       if_neg (by omega : r.1 - 1 ≠ j.1)]
      exact congrArg t.1 (Fin.ext (by dsimp; omega))
 ·simp only [pS, ContinuousMap.coe_mk, sFv]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi0 : (if j.1 < i.1 then (if hr1 : i.1 < i.1 then t ⟨i.1, by omega⟩
     else if i.1 = i.1 then 0 else t ⟨i.1 - 1, by omega⟩) else 0) = 0 := by simp
  rw [hi0, zero_add]
  have hilt := i.2
  have hilt := i.2
  let fwd : Fin (k + 3) → Fin (k + 2) := fun l =>
   if hl : l.1 < i.1 then ⟨l.1, by omega⟩ else ⟨l.1 - 1, by have := l.2; omega⟩
  let bwd : Fin (k + 2) → Fin (k + 3) := fun m =>
   if hm : m.1 < i.1 then ⟨m.1, by omega⟩ else ⟨m.1 + 1, by have := m.2; omega⟩
  refine Finset.sum_nbij' fwd bwd (fun _ _ => Finset.mem_univ _) (fun m _ => Finset.mem_erase.2 ⟨fun h => by
    have hv := congrArg Fin.val h; dsimp only [bwd] at hv; by_cases h' : m.1 < i.1 <;> simp [h'] at hv <;> omega,
    Finset.mem_univ _⟩)
   (fun l hl => by
    have hne : l.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    apply Fin.ext; dsimp only [fwd, bwd]
    by_cases h : l.1 < i.1
    ·simp only [dif_pos h]
    ·have h2 : ¬ l.1 - 1 < i.1 := by omega
     simp only [dif_neg h, dif_neg h2]; omega)
   (fun m _ => by
    apply Fin.ext; dsimp only [fwd, bwd]
    by_cases h : m.1 < i.1
    ·simp only [dif_pos h]
    ·have h2 : ¬ m.1 + 1 < i.1 := by omega
     simp only [dif_neg h, dif_neg h2]; omega)
   (fun l hl => by
    have hne : l.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    dsimp [fwd]
    by_cases h : l.1 < i.1
    ·rw [dif_pos h]; split_ifs <;> rfl
    ·rw [dif_neg h]; split_ifs <;> first | rfl | (exfalso; (try dsimp at *); omega))
lemma rPe {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {F₀ F₁ : CM P Q} {W₁ : Set X} {W₂ : Set Y} (hW₀ : ∀ x ∈ W₁, F₀.base x ∈ W₂) (hW₁ : ∀ x ∈ W₁, F₁.base x ∈ W₂) (H : RCH F₀ F₁ W₁ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] :
  rP F₁ hW₁ k A = rP F₀ hW₀ k A := by
 let pMap (r : ℕ) (j : Fin (r + 1)) (σ : C(SD r, P.Total)) : C(SD (r + 1), Q.Total) := H.totalH.comp ((σ.prodMap (ContinuousMap.id _)).comp (pS r j))
 let K (r : ℕ) : ↥(RC Q W₂ (r + 1) A) →+ ↥(RC P W₁ r A) :=
  {toFun := fun c =>
    ⟨⟨fun σ => ∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • c.1.1 (pMap r j σ), fun σ => by
      have hinv : ∀ j, pMap r j (P.inv.comp σ) = Q.inv.comp (pMap r j σ) := fun j =>
       ContinuousMap.ext fun t => H.inv_comp _ _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hinv j, c.1.2, smul_neg]⟩,
     fun σ hσ => by
      change (∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • c.1.1 (pMap r j σ)) = 0
      exact Finset.sum_eq_zero fun j _ => by
       have h0 : c.1.1 (pMap r j σ) = 0 := c.2 (pMap r j σ) fun t => by
        change Q.proj (H.totalH (σ _, _)) ∈ W₂
        rw [H.proj_comp]; exact H.map_rel _ (hσ _) _
       rw [h0, smul_zero]⟩
   map_zero' := Subtype.ext (Subtype.ext (funext fun _ => by simp))
   map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (funext fun σ => by
    change (∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • (c₁.1.1 (pMap r j σ) + c₂.1.1 (pMap r j σ))) = (∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • c₁.1.1 (pMap r j σ)) + (∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • c₂.1.1 (pMap r j σ))
    simp_rw [smul_add, Finset.sum_add_distrib])) }
 have hK0 : ∀ c : ↥(RC Q W₂ 0 A), rPC F₁ hW₁ A 0 c - rPC F₀ hW₀ A 0 c = K 0 (rC Q W₂ 0 A c) := by
  intro c; ext σ
  change c.1.1 (F₁.total.comp σ) - c.1.1 (F₀.total.comp σ) = ∑ j : Fin 1, (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • c.1.1 ((pMap 0 j σ).comp (xF i))
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have h0 : (pMap 0 0 σ).comp (xF 0) = F₁.total.comp σ := by
   ext t
   change H.totalH (σ (pS 0 0 (xF 0 t)).1, (pS 0 0 (xF 0 t)).2) = F₁.total (σ t)
   rw [pf 0 t]; exact H.at_one (σ t)
  have h1 : (pMap 0 0 σ).comp (xF 1) = F₀.total.comp σ := by
   ext t
   change H.totalH (σ (pS 0 0 (xF 1 t)).1, (pS 0 0 (xF 1 t)).2) = F₀.total (σ t)
   have hb : pS 0 0 (xF 1 t) = (t, ⟨0, by norm_num⟩) := pfb 0 t
   rw [hb]; exact H.at_zero (σ t)
  rw [h0, h1]; simp [sub_eq_add_neg]
 have hKs : ∀ (r : ℕ) (c : ↥(RC Q W₂ (r + 1) A)), rPC F₁ hW₁ A (r + 1) c - rPC F₀ hW₀ A (r + 1) c = rC P W₁ r A (K r c) + K (r + 1) (rC Q W₂ (r + 1) A c) := by
  intro r c; ext σ
  change c.1.1 (F₁.total.comp σ) - c.1.1 (F₀.total.comp σ) = (∑ a : Fin (r + 2), (-1 : ℤ) ^ (a : ℕ) • ∑ b : Fin (r + 1), (-1 : ℤ) ^ (b : ℕ) • c.1.1 (pMap r b (σ.comp (xF a)))) + (∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (r + 3), (-1 : ℤ) ^ (i : ℕ) • c.1.1 ((pMap (r + 1) j σ).comp (xF i)))
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
  let G : Fin (r + 2) × Fin (r + 3) → A := fun q =>
   (-1 : ℤ) ^ (q.1.1 + q.2.1) • c.1.1 ((pMap (r + 1) q.1 σ).comp (xF q.2))
  have hGprod : (∑ j : Fin (r + 2), ∑ i : Fin (r + 3), (-1 : ℤ) ^ (j.1 + i.1) • c.1.1 ((pMap (r + 1) j σ).comp (xF i))) = ∑ q : Fin (r + 2) × Fin (r + 3), G q := (Fintype.sum_prod_type' (fun j i => G (j, i))).symm
  rw [hGprod]
  let isDiag (q : Fin (r + 2) × Fin (r + 3)) : Prop := q.2.1 = q.1.1 ∨ q.2.1 = q.1.1 + 1
  classical
  rw [show (∑ q : Fin (r + 2) × Fin (r + 3), G q) = (∑ q ∈ Finset.univ.filter isDiag, G q) + (∑ q ∈ Finset.univ.filter (fun q => ¬ isDiag q), G q) from (Finset.sum_filter_add_sum_filter_not Finset.univ isDiag G).symm, add_comm (∑ q ∈ Finset.univ.filter isDiag, G q)]
  have hoff : (∑ q ∈ Finset.univ.filter (fun q => ¬ isDiag q), G q) = -(∑ a : Fin (r + 2), ∑ b : Fin (r + 1), (-1 : ℤ) ^ (a.1 + b.1) • c.1.1 (pMap r b (σ.comp (xF a)))) := by
   rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
   refine Finset.sum_nbij'
    (fun q => if h : q.2.1 < q.1.1 then (⟨q.2.1, by have := q.1.2; omega⟩, ⟨q.1.1 - 1, by have := q.1.2; omega⟩)
     else if h2 : q.1.1 < r + 1 then (⟨q.2.1 - 1, by have := q.2.2; omega⟩, ⟨q.1.1, h2⟩)
     else (0, 0))
    (fun p => if h : p.1.1 ≤ p.2.1 then (⟨p.2.1 + 1, by have := p.2.2; omega⟩, ⟨p.1.1, by have := p.1.2; omega⟩)
     else (⟨p.2.1, by have := p.2.2; omega⟩, ⟨p.1.1 + 1, by have := p.1.2; omega⟩))
    (fun _ _ => Finset.mem_univ _)
    (fun p _ => by
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDiag]
     split_ifs <;> dsimp <;> omega)
    (fun q hq => by
     have hn : q.2.1 ≠ q.1.1 ∧ q.2.1 ≠ q.1.1 + 1 := by
      simpa [isDiag, not_or] using (Finset.mem_filter.1 hq).2
     by_cases hlt : q.2.1 < q.1.1
     ·have hle : q.2.1 ≤ q.1.1 - 1 := by omega
      simp only [dif_pos hlt, dif_pos hle]; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
     ·have hgt : q.1.1 + 1 < q.2.1 := by omega
      have hnle : ¬ q.2.1 - 1 ≤ q.1.1 := by omega
      have hq1 : q.1.1 < r + 1 := by have := q.2.2; omega
      simp only [dif_neg hlt, dif_pos hq1, dif_neg hnle]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
    (fun p _ => by
     by_cases hle : p.1.1 ≤ p.2.1
     ·have hlt : p.1.1 < p.2.1 + 1 := by omega
      simp only [dif_pos hle, dif_pos hlt]; exact Prod.ext rfl (Fin.ext (by dsimp))
     ·have hnlt : ¬ p.1.1 + 1 < p.2.1 := by omega
      have hp2 : p.2.1 < r + 1 := p.2.2
      simp only [dif_neg hle, dif_neg hnlt, dif_pos hp2]; exact Prod.ext (Fin.ext (by dsimp)) rfl)
    (fun q hq => by
     have hn : q.2.1 ≠ q.1.1 ∧ q.2.1 ≠ q.1.1 + 1 := by
      simpa [isDiag, not_or] using (Finset.mem_filter.1 hq).2
     by_cases hlt : q.2.1 < q.1.1
     ·simp only [dif_pos hlt, G]
      have hpm : (pMap (r + 1) q.1 σ).comp (xF q.2) = pMap r ⟨q.1.1 - 1, by omega⟩ (σ.comp (xF ⟨q.2.1, by omega⟩)) := by
       ext t
       let ps1 := pS (r + 1) q.1 (xF q.2 t)
       let ps2 := pS r ⟨q.1.1 - 1, by omega⟩ t
       have hpb : ps1 = (xF ⟨q.2.1, by omega⟩ ps2.1, ps2.2) :=
        pf0 q.1 q.2 hlt t
       change H.totalH (σ ps1.1, ps1.2) = H.totalH (σ (xF ⟨q.2.1, by omega⟩ ps2.1), ps2.2)
       rw [hpb]
      have hexp : q.1.1 + q.2.1 = (q.2.1 + (q.1.1 - 1)) + 1 := by omega
      rw [hpm, hexp, pow_succ, ← neg_smul]; congr 1; ring
     ·have hgt : q.1.1 + 1 < q.2.1 := by omega
      have hq1 : q.1.1 < r + 1 := by have := q.2.2; omega
      simp only [dif_neg hlt, dif_pos hq1, G]
      have hpm : (pMap (r + 1) q.1 σ).comp (xF q.2) = pMap r ⟨q.1.1, by omega⟩ (σ.comp (xF ⟨q.2.1 - 1, by omega⟩)) := by
       ext t
       let ps1 := pS (r + 1) q.1 (xF q.2 t)
       let ps2 := pS r ⟨q.1.1, by omega⟩ t
       have hpa : ps1 = (xF ⟨q.2.1 - 1, by omega⟩ ps2.1, ps2.2) :=
        pfa q.1 q.2 hgt t
       change H.totalH (σ ps1.1, ps1.2) = H.totalH (σ (xF ⟨q.2.1 - 1, by omega⟩ ps2.1), ps2.2)
       rw [hpa]
      have hexp : q.1.1 + q.2.1 = ((q.2.1 - 1) + q.1.1) + 1 := by omega
      rw [hpm, hexp, pow_succ, ← neg_smul]; congr 1; ring)
  have hdiag : (∑ q ∈ Finset.univ.filter isDiag, G q) = c.1.1 (F₁.total.comp σ) - c.1.1 (F₀.total.comp σ) := by
   have hsplit : Finset.univ.filter isDiag = (Finset.univ.image fun j : Fin (r + 2) => (j, j.castSucc)) ∪
     (Finset.univ.image fun j : Fin (r + 2) => (j, j.succ)) := by
    ext ⟨j, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDiag, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    ·rintro (h | h)
     ·exact Or.inl ⟨j, rfl, Fin.ext h.symm⟩
     ·exact Or.inr ⟨j, rfl, Fin.ext h.symm⟩
    ·rintro (⟨j', rfl, rfl⟩ | ⟨j', rfl, rfl⟩)
     ·exact Or.inl rfl
     ·exact Or.inr rfl
   have hdisj : Disjoint (Finset.univ.image fun j : Fin (r + 2) => (j, j.castSucc))
     (Finset.univ.image fun j : Fin (r + 2) => (j, j.succ)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.1 hq1
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.1 hq2
    have hp := hj₁.trans hj₂.symm
    have h12 : j₁ = j₂ := (Prod.mk.inj hp).1
    subst h12
    have hv := congrArg Fin.val (Prod.mk.inj hp).2
    simp at hv
   rw [hsplit, Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1, Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1, Fin.sum_univ_succ (f := fun j : Fin (r + 2) => G (j, j.castSucc)), Fin.sum_univ_castSucc (f := fun j : Fin (r + 2) => G (j, j.succ))]
   have hcancel : ∀ m : Fin (r + 1), G (m.succ, m.succ.castSucc) + G (m.castSucc, m.castSucc.succ) = 0 := fun m => by
    dsimp only [G]
    have hpm : (pMap (r + 1) m.castSucc σ).comp (xF m.castSucc.succ) = (pMap (r + 1) m.succ σ).comp (xF m.succ.castSucc) := by
     have := pfd m.castSucc (by simp; omega)
     ext t
     exact congrArg (fun z => H.totalH (σ z.1, z.2)) (congrFun (congrArg DFunLike.coe this) t)
    rw [hpm]
    have h1 : (-1 : ℤ) ^ (m.succ.1 + m.succ.castSucc.1) = 1 := Even.neg_one_pow ⟨m.1 + 1, by rw [Fin.val_castSucc, Fin.val_succ]⟩
    have h2 : (-1 : ℤ) ^ (m.castSucc.1 + m.castSucc.succ.1) = -1 := Odd.neg_one_pow ⟨m.1, by rw [Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]; omega⟩
    rw [h1, h2, one_smul, neg_one_smul, add_neg_cancel]
   have hmid : (∑ m : Fin (r + 1), G (m.succ, m.succ.castSucc)) + (∑ m : Fin (r + 1), G (m.castSucc, m.castSucc.succ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => hcancel m
   have htop : G (0, (0 : Fin (r + 2)).castSucc) = c.1.1 (F₁.total.comp σ) := by
    dsimp only [G]
    have h0c : (0 : Fin (r + 2)).castSucc = 0 := rfl
    rw [h0c]; simp only [Fin.val_zero, add_zero, pow_zero, one_smul]
    refine congrArg c.1.1 (ContinuousMap.ext fun t => ?_)
    change H.totalH (σ (pS (r + 1) 0 (xF 0 t)).1, (pS (r + 1) 0 (xF 0 t)).2) = F₁.total (σ t)
    rw [pf (r + 1) t]; exact H.at_one (σ t)
   have hbot : G (Fin.last (r + 1), (Fin.last (r + 1)).succ) = -c.1.1 (F₀.total.comp σ) := by
    dsimp only [G]
    have hodd : (-1 : ℤ) ^ ((Fin.last (r + 1)).1 + (Fin.last (r + 1)).succ.1) = -1 := Odd.neg_one_pow ⟨r + 1, by rw [Fin.val_succ, Fin.val_last]; omega⟩
    rw [hodd, neg_one_smul]
    refine congrArg Neg.neg (congrArg c.1.1 (ContinuousMap.ext fun t => ?_))
    have hls : (Fin.last (r + 1)).succ = Fin.last (r + 2) := rfl
    rw [hls]
    change H.totalH (σ (pS (r + 1) (Fin.last (r + 1)) (xF (Fin.last (r + 2)) t)).1, (pS (r + 1) (Fin.last (r + 1)) (xF (Fin.last (r + 2)) t)).2) = F₀.total (σ t)
    rw [pfb (r + 1) t]; exact H.at_zero (σ t)
   have halg : ∀ (a b u v : A), u + v = 0 → (a + u) + (v + -b) = a - b := fun a b u v huv => by
    have : (a + u) + (v + -b) = a - b + (u + v) := by abel
    rw [this, huv, add_zero]
   rw [htop, hbot]; exact halg _ _ _ _ hmid
  rw [hdiag, hoff]
  exact (add_neg_cancel_left _ _).symm
 exact lR0 _ _ _ _ K hK0 hKs k
abbrev AS (n k : ℕ) : Type := Fin (k + 1) → SD n
abbrev AC (n k : ℕ) : Type := AS n k →₀ ℤ
def aR {n k : ℕ} (v : AS n k) : C(SD k, SD n) where
 toFun t := ⟨∑ i : Fin (k + 1), t i • (v i).1, (convex_stdSimplex ℝ (Fin (n + 1))).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => (v i).2⟩
 continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
   ((continuous_apply i).comp csv).smul cCt) _
lemma aRc {n k : ℕ} (v : AS n (k + 1)) (i : Fin (k + 2)) :
  (aR v).comp (xF i) = aR (fun j => v (i.succAbove j)) := by
 ext t r
 change (∑ a : Fin (k + 2), (xF i t).1 a • (v a).1) r = (∑ j : Fin (k + 1), t.1 j • (v (i.succAbove j)).1) r
 simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
 rw [Fin.sum_univ_succAbove _ i]
 have hsame : (xF i t).1 i = 0 := i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) t.1
 rw [hsame, zero_mul, zero_add]
 exact Finset.sum_congr rfl fun j _ => by
  have hs : (xF i t).1 (i.succAbove j) = t.1 j := i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) t.1 j
  rw [hs]
def aP {m n k : ℕ} (g : Fin (m + 1) → SD n) : AC m k →+ AC n k := Finsupp.liftAddHom fun v =>
  {toFun := fun c => Finsupp.single (fun i => aR g (v i)) c
   map_zero' := Finsupp.single_zero _
   map_add' := fun a b => Finsupp.single_add _ a b }
lemma aRp {m n k : ℕ} (g : Fin (m + 1) → SD n) (v : AS m k) :
  aR (fun i => aR g (v i)) = (aR g).comp (aR v) := by
 ext t r
 change (∑ i : Fin (k + 1), t.1 i • (∑ a : Fin (m + 1), (v i).1 a • (g a).1)) r = (∑ a : Fin (m + 1), (∑ i : Fin (k + 1), t.1 i • (v i).1) a • (g a).1) r
 simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
 simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
 exact Finset.sum_comm
def aB {n : ℕ} (k : ℕ) : AC n (k + 1) →+ AC n k := Finsupp.liftAddHom fun v =>
  {toFun := fun c =>
    c • ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (fun j => v (i.succAbove j)) (1 : ℤ)
   map_zero' := zero_smul _ _
   map_add' := fun a b => add_smul a b _ }
lemma aB1 {n : ℕ} (k : ℕ) (z : AC n (k + 2)) :
  aB k (aB (k + 1) z) = 0 := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun v m => ?_
 have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
 rw [hm, map_zsmul, map_zsmul, smul_eq_zero]; right
 ext w
 simp only [aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
 simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
 rw [← Finset.sum_product']
 let F : Fin (k + 3) × Fin (k + 2) → ℤ := fun p =>
  (-1 : ℤ) ^ (p.1.1 + p.2.1) • (Finsupp.single (fun r => v (p.1.succAbove (p.2.succAbove r))) (1 : ℤ) : AC n k) w
 change ∑ p : Fin (k + 3) × Fin (k + 2), F p = 0
 rw [← Finset.filter_union_filter_not_eq (fun p : Fin (k + 3) × Fin (k + 2) => p.1.1 ≤ p.2.1) Finset.univ, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
 have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.1 ≤ p.2.1), F p) = ∑ q ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.1 ≤ p.2.1), -F q := by
  refine Finset.sum_nbij' (fun p => if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, lt_of_le_of_lt h p.2.2⟩) else (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩))
   (fun p => if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, lt_of_le_of_lt h p.2.2⟩) else (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩))
   (fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos h, Fin.val_succ]; omega)
   (fun q hq => by
    have h := (Finset.mem_filter.1 hq).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_neg h, Fin.val_castSucc]
    omega)
   (fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    have h2 : ¬ p.2.1 + 1 ≤ p.1.1 := by omega
    simp only [dif_pos h, Fin.val_succ, dif_neg h2]; ext <;> simp)
   (fun q hq => by
    have h := (Finset.mem_filter.1 hq).2
    have h2 : q.2.1 ≤ q.1.1 - 1 := by omega
    simp only [dif_neg h, Fin.val_castSucc, dif_pos h2]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp)))
   (fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    simp only [dif_pos h, F]
    let i : Fin (k + 2) := ⟨p.1.1, lt_of_le_of_lt h p.2.2⟩
    have hsucc : ∀ r : Fin (k + 1), p.2.succ.succAbove (i.succAbove r) = p.1.succAbove (p.2.succAbove r) := fun r => by
     ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i]
     split_ifs <;> dsimp at * <;> omega
    have hfn : (fun r => v (p.2.succ.succAbove (i.succAbove r))) = (fun r => v (p.1.succAbove (p.2.succAbove r))) := funext fun r => congrArg v (hsucc r)
    rw [hfn]
    have hexp : p.2.succ.1 + i.1 = (p.1.1 + p.2.1) + 1 := by have hs : p.2.succ.1 = p.2.1 + 1 := Fin.val_succ p.2; have hi_v : i.1 = p.1.1 := rfl; omega
    rw [hexp, pow_succ, ← neg_smul]; congr 1; ring)
 rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
def aC {n : ℕ} (b : SD n) (k : ℕ) : AC n k →+ AC n (k + 1) := Finsupp.liftAddHom fun v =>
  {toFun := fun c => Finsupp.single (Fin.cases b v) c
   map_zero' := Finsupp.single_zero _
   map_add' := fun a d => Finsupp.single_add _ a d }
lemma aB2 {n : ℕ} (b : SD n) (z : AC n 0) : aB 0 (aC b 0 z) = z - (z.sum fun _ m => m) • Finsupp.single (fun _ => b) 1 := by
 refine Finsupp.induction_linear z (by simp)
  (fun z₁ z₂ h₁ h₂ => by
   rw [map_add, map_add, h₁, h₂, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]; abel)
  fun v m => by
   rw [Finsupp.sum_single_index rfl]
   have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
   conv_lhs => rw [hm, map_zsmul, map_zsmul]
   rw [hm, sub_eq_add_neg, ← smul_neg, ← smul_add]
   refine congrArg (m • ·) ?_
   change aB 0 (aC b 0 (Finsupp.single v 1)) = Finsupp.single v 1 + -Finsupp.single (fun _ => b) 1
   have hc1 : aC b 0 (Finsupp.single v 1) = Finsupp.single (Fin.cases b v) 1 := by
    simp [aC]
   rw [hc1]
   have hb1 : aB 0 (Finsupp.single (Fin.cases b v) 1) = Finsupp.single (fun j : Fin 1 => (Fin.cases b v : Fin 2 → SD n) ((0 : Fin 2).succAbove j)) 1 + -Finsupp.single (fun j : Fin 1 => (Fin.cases b v : Fin 2 → SD n) ((1 : Fin 2).succAbove j)) 1 := by
    simp [aB, Fin.sum_univ_two]
   rw [hb1]
   have hf0 : (fun j : Fin 1 => (Fin.cases b v : Fin 2 → SD n) ((0 : Fin 2).succAbove j)) = v := funext fun j => by fin_cases j; rfl
   have hf1 : (fun j : Fin 1 => (Fin.cases b v : Fin 2 → SD n) ((1 : Fin 2).succAbove j)) = fun _ => b := funext fun j => by fin_cases j; rfl
   rw [hf0, hf1]
lemma aBc {n : ℕ} (b : SD n) (k : ℕ) (z : AC n (k + 1)) :
  aB (k + 1) (aC b (k + 1) z) = z - aC b k (aB k z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun z₁ z₂ h₁ h₂ => by rw [map_add, map_add, map_add, map_add, h₁, h₂]; abel)
  fun v m => by
   have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
   rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
   congr 1
   simp only [aC, aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul]
   rw [Fin.sum_univ_succ]
   have h0 : (fun j : Fin (k + 2) =>
     (Fin.cases b v : Fin (k + 3) → SD n) ((0 : Fin (k + 3)).succAbove j)) = v := by
    ext j r; rfl
   have hs : ∀ i : Fin (k + 2), (fun j : Fin (k + 2) =>
      (Fin.cases b v : Fin (k + 3) → SD n) (i.succ.succAbove j)) =
     Fin.cases b (fun j : Fin (k + 1) => v (i.succAbove j)) := fun i => by
    ext j r; cases j using Fin.cases with
    | zero => rfl
    | succ j => simp [Fin.succ_succAbove_succ]
   simp_rw [h0, hs, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
   congr 1; refine Finset.sum_congr rfl fun i _ => ?_
   rw [Fin.val_succ, pow_succ, ← neg_smul]; congr 1; ring
def aB0 {n k : ℕ} (v : AS n k) : SD n := ⟨∑ i : Fin (k + 1), ((k + 1 : ℝ)⁻¹) • (v i).1, (convex_stdSimplex ℝ (Fin (n + 1))).sum_mem (fun _ _ => by positivity)
   (by simp [mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]) fun i _ => (v i).2⟩
def aS0 (n : ℕ) : (k : ℕ) → AC n k →+ AC n k
 | 0 => AddMonoidHom.id _
 | k + 1 => Finsupp.liftAddHom fun v =>
   {toFun := fun m =>
     m • aC (aB0 v) k (aS0 n k (aB k (Finsupp.single v 1)))
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b _ }
lemma aS (n k : ℕ) (v : AS n (k + 1)) : aS0 n (k + 1) (Finsupp.single v 1) = aC (aB0 v) k (aS0 n k (aB k (Finsupp.single v 1))) := by
 simp [aS0]
lemma aBa (n : ℕ) : ∀ (k : ℕ) (z : AC n (k + 1)), aB k (aS0 n (k + 1) z) = aS0 n k (aB k z)
 | 0, z => by
  refine Finsupp.induction_linear z (by simp)
   (fun a b ha hb => by simp [map_add, ha, hb]) fun v m => ?_
  have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
  rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
  rw [aS]; dsimp [aS0]
  rw [aB2]
  have haug : (aB 0 (Finsupp.single v 1)).sum (fun _ c => c) = 0 := by
   have : aB 0 (Finsupp.single v 1) = Finsupp.single (fun j => v ((0 : Fin 2).succAbove j)) 1 + Finsupp.single (fun j => v ((1 : Fin 2).succAbove j)) (-1) := by
    simp [aB, Fin.sum_univ_two]
   rw [this, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; ring
  rw [haug, zero_smul, sub_zero]
 | k + 1, z => by
  refine Finsupp.induction_linear z (by simp)
   (fun a b ha hb => by simp [map_add, ha, hb]) fun v m => ?_
  have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
  rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
  rw [aS]
  rw [aBc, aBa n k, aB1, map_zero, map_zero, sub_zero]
lemma aPb {m n k : ℕ} (g : Fin (m + 1) → SD n) (z : AC m (k + 1)) :
  aP g (aB k z) = aB k (aP g z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun v c => ?_
 have hc : Finsupp.single v c = c • Finsupp.single v (1 : ℤ) := by simp
 rw [hc, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
 simp [aP, aB]
lemma aPs {m n : ℕ} (g : Fin (m + 1) → SD n) : ∀ (k : ℕ) (z : AC m k), aP g (aS0 m k z) = aS0 n k (aP g z)
 | 0, _ => rfl
 | k + 1, z => by
  refine Finsupp.induction_linear z (by simp)
   (fun a b ha hb => by simp [map_add, ha, hb]) fun v c => ?_
  have hc : Finsupp.single v c = c • Finsupp.single v (1 : ℤ) := by simp
  rw [hc, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
  have hbary : aR g (aB0 v) = aB0 (fun i => aR g (v i)) := by
   ext r
   change (∑ a : Fin (m + 1), (∑ i : Fin (k + 2), (((k + 1 : ℕ) : ℝ) + 1)⁻¹ • (v i).1) a • (g a).1) r = (∑ i : Fin (k + 2), (((k + 1 : ℕ) : ℝ) + 1)⁻¹ • (∑ a : Fin (m + 1), (v i).1 a • (g a).1)) r
   simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
   push_cast
   simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
   exact Finset.sum_comm
  have hcone : ∀ (b : SD m) (u : AC m k), aP g (aC b k u) = aC (aR g b) k (aP g u) := fun b u => by
   refine Finsupp.induction_linear u (by simp)
    (fun a d ha hd => by simp [map_add, ha, hd]) fun w d => ?_
   simp only [aC, aP, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
   exact congrArg (fun f : AS n (k + 1) => Finsupp.single f _) (funext fun j => by refine Fin.cases ?_ (fun _ => ?_) j <;> rfl)
  have hps : aP g (Finsupp.single v 1) = Finsupp.single (fun i => aR g (v i)) 1 := by simp [aP]
  rw [aS, hps, aS, ← hps]
  rw [hcone, hbary, aPs g k, aPb]
def affT (n : ℕ) : (k : ℕ) → AC n k →+ AC n (k + 1)
 | 0 => 0
 | k + 1 => Finsupp.liftAddHom fun v =>
   {toFun := fun m =>
     m • aC (aB0 v) (k + 1) (Finsupp.single v 1 - aS0 n (k + 1) (Finsupp.single v 1) - affT n k (aB k (Finsupp.single v 1)))
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b _ }
lemma ass (n k : ℕ) (v : AS n (k + 1)) : affT n (k + 1) (Finsupp.single v 1) = aC (aB0 v) (k + 1) (Finsupp.single v 1 - aS0 n (k + 1) (Finsupp.single v 1) - affT n k (aB k (Finsupp.single v 1))) := by
 simp [affT]
lemma ah (n : ℕ) : ∀ (k : ℕ) (z : AC n (k + 1)), aB (k + 1) (affT n (k + 1) z) + affT n k (aB k z) = z - aS0 n (k + 1) z
 | 0, z => by
  refine Finsupp.induction_linear z (by simp)
   (fun a b ha hb => by
    simp only [map_add] at ha hb ⊢
    calc aB 1 (affT n 1 a) + aB 1 (affT n 1 b) +
       (affT n 0 (aB 0 a) + affT n 0 (aB 0 b))
      = (aB 1 (affT n 1 a) + affT n 0 (aB 0 a)) + (aB 1 (affT n 1 b) + affT n 0 (aB 0 b)) := by abel
     _ = (a - aS0 n 1 a) + (b - aS0 n 1 b) := by rw [ha, hb]
     _ = a + b - (aS0 n 1 a + aS0 n 1 b) := by abel)
   fun v m => ?_
  have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
  simp only [hm, map_zsmul, ← smul_add, ← smul_sub]
  refine congrArg (m • ·) ?_
  rw [ass]
  have h0a : affT n 0 (aB 0 (Finsupp.single v 1)) = 0 := rfl
  rw [h0a, sub_zero, add_zero, aBc, map_sub, aBa n 0]
  change _ - aC (aB0 v) 0 (aB 0 (Finsupp.single v 1) - aB 0 (Finsupp.single v 1)) = _
  rw [sub_self, map_zero, sub_zero]
 | k + 1, z => by
  refine Finsupp.induction_linear z (by simp)
   (fun a b ha hb => by
    simp only [map_add] at ha hb ⊢
    calc aB (k + 2) (affT n (k + 2) a) + aB (k + 2) (affT n (k + 2) b) +
       (affT n (k + 1) (aB (k + 1) a) + affT n (k + 1) (aB (k + 1) b))
      = (aB (k + 2) (affT n (k + 2) a) + affT n (k + 1) (aB (k + 1) a)) + (aB (k + 2) (affT n (k + 2) b) + affT n (k + 1) (aB (k + 1) b)) := by abel
     _ = (a - aS0 n (k + 2) a) + (b - aS0 n (k + 2) b) := by rw [ha, hb]
     _ = a + b - (aS0 n (k + 2) a + aS0 n (k + 2) b) := by abel)
   fun v m => ?_
  have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
  simp only [hm, map_zsmul, ← smul_add, ← smul_sub]
  refine congrArg (m • ·) ?_
  rw [ass]
  let w := Finsupp.single v 1 - aS0 n (k + 2) (Finsupp.single v 1) - affT n (k + 1) (aB (k + 1) (Finsupp.single v 1))
  show aB (k + 2) (aC (aB0 v) (k + 2) w) + affT n (k + 1) (aB (k + 1) (Finsupp.single v 1)) = _
  have hbw : aB (k + 1) w = 0 := by
   dsimp [w]; rw [map_sub, map_sub, aBa n (k + 1)]
   have hih := ah n k (aB (k + 1) (Finsupp.single v 1))
   rw [aB1, map_zero, add_zero] at hih
   rw [hih, sub_self]
  rw [aBc, hbw, map_zero, sub_zero]; dsimp [w]; abel
def aD {n k : ℕ} (v : AS n k) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2)
lemma dl {n k : ℕ} (v : AS n k) (i j : Fin (k + 1)) : dist (v i) (v j) ≤ aD v := Finset.le_sup' (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2)) (Finset.mem_univ (i, j))
lemma aDn {n k : ℕ} (v : AS n k) : 0 ≤ aD v := le_trans dist_nonneg (dl v 0 0)
lemma aSi {n : ℕ} : ∀ {k : ℕ} (v : AS n k) (w : AS n k), w ∈ (aS0 n k (Finsupp.single v 1)).support → ∀ j : Fin (k + 1), (w j).1 ∈ convexHull ℝ (Set.range fun i => (v i).1)
 | 0, v, w, hw, j => by
  have : w = v := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
  subst this; exact subset_convexHull ℝ _ (Set.mem_range.2 ⟨j, rfl⟩)
 | k + 1, v, w, hw, j => by
  classical
  rw [aS] at hw
  obtain ⟨u, hu, hwu⟩ : ∃ u ∈ (aS0 n k (aB k (Finsupp.single v 1))).support, w = Fin.cases (aB0 v) u := by
   by_contra hall
   push Not at hall
   have h0 : aC (aB0 v) k (aS0 n k (aB k (Finsupp.single v 1))) w = 0 := by
    let z0 := aS0 n k (aB k (Finsupp.single v 1))
    have hze : z0 = z0.sum Finsupp.single := (Finsupp.sum_single z0).symm
    change aC (aB0 v) k z0 w = 0
    rw [hze, map_finsuppSum]; dsimp [Finsupp.sum]; rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun u hu => by
     simp only [aC, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
     exact Finsupp.single_eq_of_ne' fun h => hall u hu h.symm
   exact Finsupp.mem_support_iff.1 hw h0
  subst hwu
  refine Fin.cases ?_ (fun j => ?_) j
  ·show (aB0 v).1 ∈ _
   have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
   show (∑ i : Fin (k + 2), (((k + 1 : ℕ) : ℝ) + 1)⁻¹ • (v i).1) ∈ _
   refine (convex_convexHull ℝ (Set.range fun i => (v i).1)).sum_mem (fun _ _ => inv_nonneg.2 hpos.le) ?_
    fun i _ => subset_convexHull ℝ _ (Set.mem_range.2 ⟨i, rfl⟩)
   rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
   have hcard : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
   rw [hcard, mul_inv_cancel₀ hpos.ne']
  ·
   have hex : ∃ i : Fin (k + 2), u ∈ (aS0 n k (Finsupp.single (fun r => v (i.succAbove r)) 1)).support := by
    by_contra hno; push Not at hno
    have h0 : aS0 n k (aB k (Finsupp.single v 1)) u = 0 := by
     simp only [aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply]
     exact Finset.sum_eq_zero fun i _ => by
      rw [Finsupp.notMem_support_iff.1 (hno i), smul_zero]
    exact Finsupp.mem_support_iff.1 hu h0
   obtain ⟨i, hi⟩ := hex
   refine convexHull_mono (Set.range_subset_iff.2 fun r => Set.mem_range.2 ⟨i.succAbove r, rfl⟩) (aSi _ u hi j)
lemma aSd {n : ℕ} : ∀ {k : ℕ} (v : AS n k) (w : AS n k), w ∈ (aS0 n k (Finsupp.single v 1)).support → aD w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * aD v
 | 0, v, w, hw => by
  have : w = v := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
  subst this
  have h0 : aD w ≤ 0 := Finset.sup'_le _ _ fun p _ => by
   have hp : p.1 = p.2 := Fin.ext (by omega); rw [hp, dist_self]
  exact h0.trans (by simp)
 | k + 1, v, w, hw => by
  classical
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ (aS0 n k (aB k (Finsupp.single v 1))).support, w = Fin.cases (aB0 v) u := by
   by_contra hall; push Not at hall
   have h0 : aS0 n (k + 1) (Finsupp.single v 1) w = 0 := by
    rw [aS]
    let z0 := aS0 n k (aB k (Finsupp.single v 1))
    have hze : z0 = z0.sum Finsupp.single := (Finsupp.sum_single z0).symm
    change aC (aB0 v) k z0 w = 0
    rw [hze, map_finsuppSum]; dsimp [Finsupp.sum]; rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun u hu => by
     simp only [aC, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
     exact Finsupp.single_eq_of_ne' fun h => hall u hu h.symm
   exact Finsupp.mem_support_iff.1 hw h0
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 2), u ∈ (aS0 n k (Finsupp.single (fun r => v (i.succAbove r)) 1)).support := by
   by_contra hno; push Not at hno
   have h0 : aS0 n k (aB k (Finsupp.single v 1)) u = 0 := by
    simp only [aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun i _ => by
     rw [Finsupp.notMem_support_iff.1 (hno i), smul_zero]
   exact Finsupp.mem_support_iff.1 hu h0
  let R := (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * aD v
  have hbary_vert : ∀ a : Fin (k + 2), ‖(v a).1 - (aB0 v).1‖ ≤ R := by
   intro a
   have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
   have hdiff : (v a).1 - (aB0 v).1 = ((k : ℝ) + 2)⁻¹ • ∑ b ∈ Finset.univ.erase a, ((v a).1 - (v b).1) := by
    ext r
    simp only [aB0, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hpush : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    simp_rw [hpush]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun b : Fin (k + 2) => (v b).1 r) (Finset.mem_univ a), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    have hcard : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [nsmul_eq_mul, hcard]
    field_simp [ne_of_gt hpos]; ring
   rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
   refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hpos.le)) ?_
   have hbound : ∑ b ∈ Finset.univ.erase a, ‖(v a).1 - (v b).1‖ ≤ ((k : ℝ) + 1) * aD v := by
    have hle1 : ∑ b ∈ Finset.univ.erase a, ‖(v a).1 - (v b).1‖ ≤ ∑ _b ∈ Finset.univ.erase a, aD v := Finset.sum_le_sum fun b _ => by rw [← dist_eq_norm]; exact dl v a b
    refine hle1.trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin, nsmul_eq_mul]
    have hc : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hc]
   refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hpos.le)).trans (le_of_eq ?_)
   dsimp [R]; push_cast; ring
  have hbary_conv : ∀ x ∈ convexHull ℝ (Set.range fun a => (v a).1), ‖x - (aB0 v).1‖ ≤ R := by
   have hball : Convex ℝ (Metric.closedBall (aB0 v).1 R) := convex_closedBall (aB0 v).1 R
   have hsub : convexHull ℝ (Set.range fun a => (v a).1) ⊆ Metric.closedBall (aB0 v).1 R := convexHull_min (Set.range_subset_iff.2 fun a => by
     rw [Metric.mem_closedBall, dist_eq_norm]; exact hbary_vert a) hball
   intro x hx; have := hsub hx; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hu_diam : aD u ≤ R := by
   have h1 := aSd (fun r => v (i.succAbove r)) u hi
   have hface : aD (fun r => v (i.succAbove r)) ≤ aD v := Finset.sup'_le _ _ fun p _ => dl v _ _
   have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
   exact h1.trans (mul_le_mul hfrac hface (aDn _) (by positivity))
  refine Finset.sup'_le _ _ fun ⟨p₁, p₂⟩ _ => ?_
  cases p₁ using Fin.cases <;> cases p₂ using Fin.cases
  ·simp only [Fin.cases_zero, dist_self]
   exact mul_nonneg (by positivity) (aDn v)
  ·change dist (aB0 v).1 (u _).1 ≤ R
   rw [dist_comm, dist_eq_norm]
   exact hbary_conv _ (convexHull_mono (Set.range_subset_iff.2 fun r => Set.mem_range.2 ⟨i.succAbove r, rfl⟩) (aSi _ u hi _))
  ·change dist (u _).1 (aB0 v).1 ≤ R
   rw [dist_eq_norm]
   exact hbary_conv _ (convexHull_mono (Set.range_subset_iff.2 fun r => Set.mem_range.2 ⟨i.succAbove r, rfl⟩) (aSi _ u hi _))
  ·exact (dl u _ _).trans hu_diam
lemma aS1 {n k : ℕ} (r : ℕ) (v w : AS n k) (hw : w ∈ ((aS0 n k)^[r] (Finsupp.single v 1)).support) :
  aD w ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r * aD v := by
 induction r generalizing w with
 | zero =>
  have : w = v := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
  subst this; simp [pow_zero]
 | succ r ih =>
  rw [Function.iterate_succ_apply'] at hw
  let z := (aS0 n k)^[r] (Finsupp.single v 1)
  obtain ⟨u, hu, hwu⟩ : ∃ u ∈ z.support, w ∈ (aS0 n k (Finsupp.single u 1)).support := by
   by_contra hno; push Not at hno
   have h0 : aS0 n k z w = 0 := by
    have hz : z = ∑ u ∈ z.support, z u • Finsupp.single u 1 := by
     ext τ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hz, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun u hu => by
     rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.notMem_support_iff.1 (hno u hu), smul_zero]
   exact Finsupp.mem_support_iff.1 hw h0
  calc aD w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * aD u := aSd u w hwu
   _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) / ((k : ℝ) + 1)) ^ r * aD v) := mul_le_mul_of_nonneg_left (ih u hu) (by positivity)
   _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (r + 1) * aD v := by rw [pow_succ']; ring
lemma da {n k : ℕ} (w : AS n k) (t₁ t₂ : SD k) :
  dist (aR w t₁) (aR w t₂) ≤ aD w := by
 change ‖(∑ i, t₁.1 i • (w i).1) - (∑ j, t₂.1 j • (w j).1)‖ ≤ aD w
 have h1 : (∑ i, t₁.1 i • (w i).1) - (∑ j, t₂.1 j • (w j).1) = ∑ i : Fin (k + 1), t₁.1 i • ∑ j : Fin (k + 1), t₂.1 j • ((w i).1 - (w j).1) := by
  have hsum1 : ∑ i : Fin (k + 1), t₁.1 i = 1 := t₁.2.2
  have hsum2 : ∑ j : Fin (k + 1), t₂.1 j = 1 := t₂.2.2
  have hinner : ∀ i : Fin (k + 1), (∑ j : Fin (k + 1), t₂.1 j • ((w i).1 - (w j).1)) = (w i).1 - ∑ j : Fin (k + 1), t₂.1 j • (w j).1 := fun i => by
   simp_rw [smul_sub]
   rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum2, one_smul]
  simp_rw [hinner, smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
 rw [h1]
 refine (norm_sum_le _ _).trans ?_
 have hrow : ∀ i, ‖t₁.1 i • ∑ j, t₂.1 j • ((w i).1 - (w j).1)‖ ≤ t₁.1 i * aD w := fun i => by
  rw [norm_smul, Real.norm_of_nonneg (t₁.2.1 i)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (t₁.2.1 i)
  refine (Finset.sum_le_sum fun j _ => ?_).trans (by rw [← Finset.sum_mul, t₂.2.2, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (t₂.2.1 j), ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dl w i j) (t₂.2.1 j)
 exact (Finset.sum_le_sum fun i _ => hrow i).trans (by rw [← Finset.sum_mul, t₁.2.2, one_mul])
def pA0 {E : Type*} [TopologicalSpace E] {n k : ℕ} (σ : C(SD n, E)) : AC n k →+ SC E k := Finsupp.liftAddHom fun w =>
  {toFun := fun m => Finsupp.single (σ.comp (aR w)) m
   map_zero' := Finsupp.single_zero _
   map_add' := fun a b => Finsupp.single_add _ a b }
lemma pAb {E : Type*} [TopologicalSpace E] {n k : ℕ} (σ : C(SD n, E)) (z : AC n (k + 1)) :
  pA0 σ (aB k z) = sB k (pA0 σ z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun w m => ?_
 have hm : Finsupp.single w m = m • Finsupp.single w (1 : ℤ) := by simp
 rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
 simp only [aB, pA0, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, sBs]
 exact Finset.sum_congr rfl fun i _ => by rw [← aRc, ContinuousMap.comp_assoc]
lemma pAa {E : Type*} [TopologicalSpace E] {m n k : ℕ} (σ : C(SD n, E)) (g : Fin (m + 1) → SD n) (z : AC m k) :
  pA0 σ (aP g z) = pA0 (σ.comp (aR g)) z := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun w c => by
   simp [aP, pA0, aRp, ContinuousMap.comp_assoc]
def iA (k : ℕ) : AS k k := fun i => sV i
lemma aRi (k : ℕ) : aR (iA k) = ContinuousMap.id (SD k) := by
 ext t r
 change (∑ i : Fin (k + 1), t.1 i • (sV i).1) r = t.1 r
 simp [sV]
def sC {E : Type*} [TopologicalSpace E] (k : ℕ) : SC E k →+ SC E k := Finsupp.liftAddHom fun σ =>
  {toFun := fun m => m • pA0 σ (aS0 k k (Finsupp.single (iA k) 1))
   map_zero' := zero_smul _ _
   map_add' := fun a b => add_smul a b _ }
def tC2 {E : Type*} [TopologicalSpace E] (k : ℕ) : SC E k →+ SC E (k + 1) := Finsupp.liftAddHom fun σ =>
  {toFun := fun m => m • pA0 σ (affT k k (Finsupp.single (iA k) 1))
   map_zero' := zero_smul _ _
   map_add' := fun a b => add_smul a b _ }
lemma sCn {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k : ℕ) (z : SC E₁ k) :
  sC0 f k (sC k z) = sC k (sC0 f k z) := by
 have hpush : ∀ (σ : C(SD k, E₁)) (u : AC k k), sC0 f k (pA0 σ u) = pA0 (f.comp σ) u := fun σ u =>
  Finsupp.induction_linear u (by simp) (fun a b ha hb => by simp [map_add, ha, hb])
   fun w c => by simp [pA0, sCM]
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by
   simp [sC, sCM, hpush]
lemma tCn {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k : ℕ) (z : SC E₁ k) :
  sC0 f (k + 1) (tC2 k z) = tC2 k (sC0 f k z) := by
 have hpush : ∀ (σ : C(SD k, E₁)) (u : AC k (k + 1)), sC0 f (k + 1) (pA0 σ u) = pA0 (f.comp σ) u := fun σ u =>
  Finsupp.induction_linear u (by simp) (fun a b ha hb => by simp [map_add, ha, hb])
   fun w c => by simp [pA0, sCM]
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by
   simp [tC2, sCM, hpush]
lemma sCi {E : Type*} [TopologicalSpace E] (k r : ℕ) (σ : C(SD k, E)) : (sC k)^[r] (Finsupp.single σ 1) = pA0 σ ((aS0 k k)^[r] (Finsupp.single (iA k) 1)) := by
 induction r with
 | zero => simp [pA0, aRi]
 | succ r ih =>
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  generalize (aS0 k k)^[r] (Finsupp.single (iA k) 1) = u
  refine Finsupp.induction_linear u (by simp)
   (fun a b ha hb => by simp [map_add, ha, hb]) fun w c => ?_
  have hc : Finsupp.single w c = c • Finsupp.single w (1 : ℤ) := by simp
  rw [hc, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
  have hw : Finsupp.single w (1 : ℤ) = aP w (Finsupp.single (iA k) 1) := by
   simp only [aP, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
   congr 1; ext j s
   symm; change (∑ a : Fin (k + 1), (sV j).1 a • (w a).1) s = (w j).1 s
   simp only [Finset.sum_apply, Pi.smul_apply, sV, smul_eq_mul]; simp
  conv_rhs => rw [hw, ← aPs w k, pAa]
  simp [pA0, sC]
lemma sB0 {E : Type*} [TopologicalSpace E] (k : ℕ) (z : SC E (k + 1)) :
  sB k (sC (k + 1) z) = sC k (sB k z) := by
 have hface_push : ∀ (σ : C(SD (k + 1), E)), pA0 σ (aS0 (k + 1) k (aB k (Finsupp.single (iA (k + 1)) 1))) = sC k (sB k (Finsupp.single σ 1)) := fun σ => by
  simp only [aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, sBs, sC]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
  let fi : Fin (k + 1) → SD (k + 1) := fun j => sV (i.succAbove j)
  have hfi : aR fi = xF i := by
   have := aRc (iA (k + 1)) i
   rw [aRi, ContinuousMap.id_comp] at this
   exact this.symm
  have hs : Finsupp.single (fun j => iA (k + 1) (i.succAbove j)) (1 : ℤ) = aP fi (Finsupp.single (iA k) 1) := by
   simp only [aP, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
   congr 1; ext j r
   exact congrArg (fun x : SD (k + 1) => x.1 r) ((congrFun (congrArg DFunLike.coe hfi) (sV j)).trans (sF0 i j)).symm
  rw [hs, ← aPs fi k, pAa, hfi]
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => ?_
 have hm : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
 rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
 simp only [sC, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, ← pAb, aBa, hface_push]
lemma tCz {E : Type*} [TopologicalSpace E] (z : SC E 0) : tC2 0 z = 0 := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by simp [tC2, affT]
lemma tCh {E : Type*} [TopologicalSpace E] (k : ℕ) (z : SC E (k + 1)) : sB (k + 1) (tC2 (k + 1) z) + tC2 k (sB k z) = z - sC (k + 1) z := by
 have hpush_T : ∀ {r : ℕ} (σ : C(SD (r + 1), E)), pA0 σ (affT (r + 1) r (aB r (Finsupp.single (iA (r + 1)) 1))) = tC2 r (sB r (Finsupp.single σ 1)) := by
  intro r
  induction r with
  | zero => intro σ; simp [affT, tCz]
  | succ r _ =>
   have haffT_push : ∀ {a b : ℕ} (g : Fin (a + 1) → SD b) (c : ℕ) (u : AC a c), aP g (affT a c u) = affT b c (aP g u) := by
    intro a b g c
    induction c with
    | zero => intro _; simp [affT]
    | succ c ihc =>
     intro u
     refine Finsupp.induction_linear u (by simp)
      (fun x y hx hy => by simp [map_add, hx, hy]) fun v m => ?_
     have hm : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by simp
     rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
     have hbary : aR g (aB0 v) = aB0 (fun i => aR g (v i)) := by
      ext s
      change (∑ l : Fin (a + 1), (∑ i : Fin (c + 2), (((c + 1 : ℕ) : ℝ) + 1)⁻¹ • (v i).1) l • (g l).1) s = (∑ i : Fin (c + 2), (((c + 1 : ℕ) : ℝ) + 1)⁻¹ • (∑ l : Fin (a + 1), (v i).1 l • (g l).1)) s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
     have hcone : ∀ (p : StdSimplex a) (q : AC a (c + 1)), aP g (aC p (c + 1) q) = aC (aR g p) (c + 1) (aP g q) := fun p q => Finsupp.induction_linear q (by simp)
       (fun x y hx hy => by simp [map_add, hx, hy]) fun w d => by
        simp only [aC, aP, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        exact congrArg (fun f : AS b (c + 2) => Finsupp.single f d) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
     have hps : aP g (Finsupp.single v 1) = Finsupp.single (fun i => aR g (v i)) 1 := by simp [aP]
     rw [ass, hps, ass, ← hps]
     show aP g (aC (aB0 v) (c + 1) _) = aC (aB0 _) (c + 1) _
     rw [hcone, hbary]; simp only [map_sub, aPs, ihc, aPb, hps]
   intro σ
   simp only [aB, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, map_sum, map_zsmul, sBs, tC2]
   refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
   let fi : Fin (r + 2) → SD (r + 2) := fun j => sV (i.succAbove j)
   have hfi : aR fi = xF i := by
    have := aRc (iA (r + 2)) i
    rw [aRi, ContinuousMap.id_comp] at this; exact this.symm
   have hs : Finsupp.single (fun j => iA (r + 2) (i.succAbove j)) (1 : ℤ) = aP fi (Finsupp.single (iA (r + 1)) 1) := by
    simp only [aP, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1; ext j s; exact congrArg (fun x : SD (r + 2) => x.1 s) ((congrFun (congrArg DFunLike.coe hfi) (sV j)).trans (sF0 i j)).symm
   rw [hs, ← haffT_push fi (r + 1), pAa, hfi]
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by
   simp only [map_add] at ha hb ⊢
   calc _ = (sB (k + 1) (tC2 (k + 1) a) + tC2 k (sB k a)) +
        (sB (k + 1) (tC2 (k + 1) b) + tC2 k (sB k b)) := by abel
    _ = (a - sC (k + 1) a) + (b - sC (k + 1) b) := by rw [ha, hb]
    _ = _ := by abel)
  fun σ m => ?_
 have hm : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
 rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, ← smul_sub]; congr 1
 have ht1 : tC2 (k + 1) (Finsupp.single σ 1) = pA0 σ (affT (k + 1) (k + 1) (Finsupp.single (iA (k + 1)) 1)) := by
  simp [tC2]
 rw [ht1, ← pAb, ← hpush_T σ, ← map_add, ah, map_sub]
 have hid : pA0 σ (Finsupp.single (iA (k + 1)) 1) = Finsupp.single σ 1 := by
  simp [pA0, aRi]
 have hsd : pA0 σ (aS0 (k + 1) (k + 1) (Finsupp.single (iA (k + 1)) 1)) = sC (k + 1) (Finsupp.single σ 1) := by
  simp [sC]
 rw [hid, hsd]
lemma pAs {E : Type*} [TopologicalSpace E] {n k : ℕ} (σ : C(SD n, E)) (u : AC n k) {τ : C(SD k, E)} (hτ : τ ∈ (pA0 σ u).support) :
  ∃ w ∈ u.support, τ = σ.comp (aR w) := by
 classical
 by_contra hno; push Not at hno
 have h0 : pA0 σ u τ = 0 := by
  have hue : u = u.sum Finsupp.single := (Finsupp.sum_single u).symm
  rw [hue, map_finsuppSum]; dsimp [Finsupp.sum]; rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun w hw => by
   simp only [pA0, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
   exact Finsupp.single_eq_of_ne' fun h => hno w hw h.symm
 exact Finsupp.mem_support_iff.1 hτ h0
lemma sC1 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {k : ℕ} {z : SC P.Total k} (hz : ∀ σ ∈ z.support, sI P W σ) :
  ∀ τ ∈ (sC k z).support, sI P W τ := by
 classical
 intro τ hτ
 have hex : ∃ σ ∈ z.support, τ ∈ (sC k (Finsupp.single σ 1)).support := by
  by_contra hno; push Not at hno
  have h0 : sC k z τ = 0 := by
   have hze : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
    ext ρ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
   rw [hze, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
   exact Finset.sum_eq_zero fun σ hσ => by
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.notMem_support_iff.1 (hno σ hσ), smul_zero]
  exact Finsupp.mem_support_iff.1 hτ h0
 obtain ⟨σ, hσ, hτσ⟩ := hex
 have h1 : sC k (Finsupp.single σ 1) = pA0 σ (aS0 k k (Finsupp.single (iA k) 1)) := by simp [sC]
 rw [h1] at hτσ
 obtain ⟨w, _, rfl⟩ := pAs σ _ hτσ
 exact sI0 P W (hz σ hσ) (aR w)
lemma tC7 {X : Type} [TopologicalSpace X] (P : DC X) (W : Set X) {k : ℕ} {z : SC P.Total k} (hz : ∀ σ ∈ z.support, sI P W σ) :
  ∀ τ ∈ (tC2 k z).support, sI P W τ := by
 classical
 intro τ hτ
 have hex : ∃ σ ∈ z.support, τ ∈ (tC2 k (Finsupp.single σ 1)).support := by
  by_contra hno; push Not at hno
  have h0 : tC2 k z τ = 0 := by
   have hze : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
    ext ρ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
   rw [hze, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
   exact Finset.sum_eq_zero fun σ hσ => by
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.notMem_support_iff.1 (hno σ hσ), smul_zero]
  exact Finsupp.mem_support_iff.1 hτ h0
 obtain ⟨σ, hσ, hτσ⟩ := hex
 have h1 : tC2 k (Finsupp.single σ 1) = pA0 σ (affT k k (Finsupp.single (iA k) 1)) := by simp [tC2]
 rw [h1] at hτσ
 obtain ⟨w, _, rfl⟩ := pAs σ _ hτσ
 exact sI0 P W (hz σ hσ) (aR w)
def dC {E : Type*} [TopologicalSpace E] (k : ℕ) : (m : ℕ) → SC E k →+ SC E (k + 1)
 | 0 => 0
 | m + 1 => dC k m + (tC2 k).comp
   {toFun := (sC k)^[m]
    map_zero' := by induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]
    map_add' := fun a b => by
     induction m with
     | zero => rfl
     | succ m ih => simp [Function.iterate_succ_apply', ih, map_add] }
lemma dCz {E : Type*} [TopologicalSpace E] (m : ℕ) (z : SC E 0) :
  dC 0 m z = 0 := by
 induction m with
 | zero => rfl
 | succ m ih => simp [dC, ih, tCz]
lemma dCh {E : Type*} [TopologicalSpace E] (k m : ℕ) (z : SC E (k + 1)) : sB (k + 1) (dC (k + 1) m z) + dC k m (sB k z) = z - (sC (k + 1))^[m] z := by
 have hsd_bd : ∀ r, sB k ((sC (k + 1))^[r] z) = (sC k)^[r] (sB k z) := by
  intro r; induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sB0, ih]
 induction m with
 | zero => simp [dC]
 | succ m ih =>
  simp only [dC, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add]
  have ht := tCh k ((sC (k + 1))^[m] z)
  rw [hsd_bd m] at ht
  rw [Function.iterate_succ_apply']
  calc (sB (k + 1) (dC (k + 1) m z) +
      sB (k + 1) (tC2 (k + 1) ((sC (k + 1))^[m] z))) +
     (dC k m (sB k z) + tC2 k ((sC k)^[m] (sB k z)))
    = (sB (k + 1) (dC (k + 1) m z) + dC k m (sB k z)) + (sB (k + 1) (tC2 (k + 1) ((sC (k + 1))^[m] z)) + tC2 k ((sC k)^[m] (sB k z))) := by abel
   _ = (z - (sC (k + 1))^[m] z) + ((sC (k + 1))^[m] z - sC (k + 1) ((sC (k + 1))^[m] z)) := by rw [ih, ht]
   _ = z - sC (k + 1) ((sC (k + 1))^[m] z) := by abel
lemma dCn {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] (f : C(E₁, E₂)) (k m : ℕ) (z : SC E₁ k) :
  sC0 f (k + 1) (dC k m z) = dC k m (sC0 f k z) := by
 have hsd : ∀ r, sC0 f k ((sC k)^[r] z) = (sC k)^[r] (sC0 f k z) := fun r =>
  by induction r with
   | zero => rfl
   | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sCn, ih]
 induction m with
 | zero => simp [dC]
 | succ m ih =>
  simp only [dC, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, ih, tCn, hsd m]
def iS {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k : ℕ} (z : SC P.Total k) : Prop := ∀ τ ∈ z.support, sI P W₁ τ ∨ sI P W₂ τ
lemma iSC {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k : ℕ} {z : SC P.Total k} (hz : iS P W₁ W₂ z) :
  iS P W₁ W₂ (sC k z) := by
 classical
 intro τ hτ
 have hex : ∃ σ ∈ z.support, τ ∈ (sC k (Finsupp.single σ 1)).support := by
  by_contra hno; push Not at hno
  have h0 : sC k z τ = 0 := by
   have hze : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
    ext ρ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
   rw [hze, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
   exact Finset.sum_eq_zero fun σ hσ => by
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.notMem_support_iff.1 (hno σ hσ), smul_zero]
  exact Finsupp.mem_support_iff.1 hτ h0
 obtain ⟨σ, hσ, hτσ⟩ := hex
 rcases hz σ hσ with h1 | h2
 ·exact Or.inl (sC1 P W₁ (by simp [h1]) τ hτσ)
 ·exact Or.inr (sC1 P W₂ (by simp [h2]) τ hτσ)
lemma iS3 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k : ℕ} {z : SC P.Total k} (hz : iS P W₁ W₂ z) :
  iS P W₁ W₂ (tC2 k z) := by
 classical
 intro τ hτ
 have hex : ∃ σ ∈ z.support, τ ∈ (tC2 k (Finsupp.single σ 1)).support := by
  by_contra hno; push Not at hno
  have h0 : tC2 k z τ = 0 := by
   have hze : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
    ext ρ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
   rw [hze, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
   exact Finset.sum_eq_zero fun σ hσ => by
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.notMem_support_iff.1 (hno σ hσ), smul_zero]
  exact Finsupp.mem_support_iff.1 hτ h0
 obtain ⟨σ, hσ, hτσ⟩ := hex
 rcases hz σ hσ with h1 | h2
 ·exact Or.inl (tC7 P W₁ (by simp [h1]) τ hτσ)
 ·exact Or.inr (tC7 P W₂ (by simp [h2]) τ hτσ)
lemma es {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} (σ : C(SD k, P.Total)) (hσ : sI P (W₁ ∪ W₂) σ) :
  ∃ r : ℕ, iS P W₁ W₂ ((sC k)^[r] (Finsupp.single σ 1)) := by
 let U : Bool → Set (SD k) := fun b =>
  if b then (P.proj.comp σ) ⁻¹' W₁ else (P.proj.comp σ) ⁻¹' W₂
 have hUopen : ∀ b, IsOpen (U b) := fun b => by
  cases b <;> [exact hW₂.preimage (P.proj.comp σ).continuous;
   exact hW₁.preimage (P.proj.comp σ).continuous]
 have hcov : ∀ t ∈ (Set.univ : Set (SD k)), ∃ b ∈ (Set.univ : Set Bool), t ∈ U b := by
  intro t _
  rcases hσ t with h1 | h2
  ·exact ⟨true, trivial, h1⟩
  ·exact ⟨false, trivial, h2⟩
 obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun b => hUopen b) (fun t _ => by
  obtain ⟨b, _, hb⟩ := hcov t trivial; exact Set.mem_iUnion.2 ⟨b, hb⟩)
 have hratio : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
 have htend : Tendsto (fun r : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ r * aD (iA k))
   atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).mul_const
   (aD (iA k))
 obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
 refine ⟨r, fun τ hτ => ?_⟩
 rw [sCi] at hτ
 obtain ⟨w, hw, rfl⟩ := pAs σ _ hτ
 have hdiam : aD w < δ := lt_of_le_of_lt (aS1 r (iA k) w hw) hr
 obtain ⟨b, hb⟩ := hleb (aR w (sV 0)) trivial
 have hball : ∀ t : SD k, aR w t ∈ U b := fun t =>
  hb (Metric.mem_ball.2 (lt_of_le_of_lt (da w t (sV 0)) hdiam))
 cases b
 ·exact Or.inr hball
 ·exact Or.inl hball
def iG {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) : {k : ℕ} → ℕ → C(SD k, P.Total) → Prop
 | 0, r, σ => iS P W₁ W₂ ((sC 0)^[r] (Finsupp.single σ 1))
 | _ + 1, r, σ =>
   iS P W₁ W₂ ((sC _)^[r] (Finsupp.single σ 1)) ∧ ∀ i, iG P W₁ W₂ r (σ.comp (xF i))
lemma iG0 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) : ∀ {k : ℕ} {r : ℕ} {σ : C(SD k, P.Total)}, iG P W₁ W₂ r σ → iG P W₁ W₂ (r + 1) σ
 | 0, r, σ, h => by dsimp only [iG] at h ⊢; rw [Function.iterate_succ_apply']; exact iSC P W₁ W₂ h
 | _ + 1, r, σ, ⟨h1, h2⟩ =>
   ⟨by rw [Function.iterate_succ_apply']; exact iSC P W₁ W₂ h1,
    fun i => iG0 P W₁ W₂ (h2 i)⟩
lemma iG2 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {σ : C(SD k, P.Total)}
  (h : iG P W₁ W₂ r₁ σ) : iG P W₁ W₂ r₂ σ := by
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
 induction d with
 | zero => exact h
 | succ d ih => exact iG0 P W₁ W₂ ih
lemma iGS {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) : ∀ {k : ℕ} {σ : C(SD k, P.Total)}, (sI P W₁ σ ∨ sI P W₂ σ) → iG P W₁ W₂ 0 σ
 | 0, σ, h => fun τ hτ => by
   have : τ = σ := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ); rwa [this]
 | _ + 1, σ, h =>
   ⟨fun τ hτ => by have : τ = σ := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ); rwa [this],
    fun i => iGS P W₁ W₂ (h.imp (fun h1 => sI0 P W₁ h1 _) (fun h2 => sI0 P W₂ h2 _))⟩
lemma iG1 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) : ∀ {k : ℕ} (r : ℕ) (σ : C(SD k, P.Total)), iG P W₁ W₂ r (P.inv.comp σ) ↔ iG P W₁ W₂ r σ := by
 have hsd_inv : ∀ (k r : ℕ) (σ : C(SD k, P.Total)), iS P W₁ W₂ ((sC k)^[r] (Finsupp.single (P.inv.comp σ) 1)) ↔ iS P W₁ W₂ ((sC k)^[r] (Finsupp.single σ 1)) := by
  intro k r σ
  have hnat : ∀ (f : C(P.Total, P.Total)) (u : SC P.Total k), sC0 f k ((sC k)^[r] u) = (sC k)^[r] (sC0 f k u) := fun f u => by
   induction r with
   | zero => rfl
   | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sCn, ih]
  have h1 : (sC k)^[r] (Finsupp.single (P.inv.comp σ) 1) = sC0 P.inv k ((sC k)^[r] (Finsupp.single σ 1)) := by
   rw [hnat, sCM]
  have hinv_supp : ∀ (z : SC P.Total k) (τ : C(SD k, P.Total)), τ ∈ (sC0 P.inv k z).support → P.inv.comp τ ∈ z.support := by
   classical
   intro z τ hτ; by_contra hnot
   have h0 : sC0 P.inv k z τ = 0 := by
    have hze : z = z.sum Finsupp.single := (Finsupp.sum_single z).symm
    rw [hze, map_finsuppSum]; dsimp [Finsupp.sum]; rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    rw [sCM]
    refine Finsupp.single_eq_of_ne' fun heq => hnot ?_
    have : P.inv.comp τ = ρ := by
     rw [← heq]; ext t; exact P.inv_inv (ρ t)
    rwa [this]
   exact Finsupp.mem_support_iff.1 hτ h0
  have h2 : (sC k)^[r] (Finsupp.single σ 1) = sC0 P.inv k ((sC k)^[r] (Finsupp.single (P.inv.comp σ) 1)) := by
   rw [hnat, sCM]
   have : P.inv.comp (P.inv.comp σ) = σ := ContinuousMap.ext fun t => P.inv_inv (σ t)
   rw [this]
  constructor
  ·intro h τ hτ
   rw [h2] at hτ
   have := h _ (hinv_supp _ τ hτ)
   rwa [sIS, sIS] at this
  ·intro h τ hτ
   rw [h1] at hτ
   have := h _ (hinv_supp _ τ hτ)
   rwa [sIS, sIS] at this
 intro k
 induction k with
 | zero => intro r σ; exact hsd_inv 0 r σ
 | succ k ih =>
  intro r σ
  exact and_congr (hsd_inv (k + 1) r σ) (forall_congr' fun i => ih r (σ.comp (xF i)))
lemma ei {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) : ∀ {k : ℕ} (σ : C(SD k, P.Total)), sI P (W₁ ∪ W₂) σ → ∃ r, iG P W₁ W₂ r σ
 | 0, σ, hσ => es P hW₁ hW₂ σ hσ
 | k + 1, σ, hσ => by
  obtain ⟨r₀, hr₀⟩ := es P hW₁ hW₂ σ hσ
  have hfaces : ∀ i : Fin (k + 2), ∃ ri, iG P W₁ W₂ ri (σ.comp (xF i)) := fun i => ei P hW₁ hW₂ _ (sI0 P (W₁ ∪ W₂) hσ _)
  choose ri hri using hfaces
  let R := max r₀ (Finset.univ.sup ri)
  refine ⟨R, ?_, fun i => iG2 P W₁ W₂ (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) (hri i)⟩
  have hmono : ∀ d u, iS P W₁ W₂ u → iS P W₁ W₂ ((sC (k + 1))^[d] u) := fun d => by
    induction d with
    | zero => intro _ h; exact h
    | succ d ih => intro u h; rw [Function.iterate_succ_apply']; exact iSC P W₁ W₂ (ih u h)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left r₀ (Finset.univ.sup ri))
  rw [show R = d + r₀ by omega, Function.iterate_add_apply]
  exact hmono d _ hr₀
def sS {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} (σ : C(SD k, P.Total)) : ℕ := open scoped Classical in if h : sI P (W₁ ∪ W₂) σ then Nat.find (ei P hW₁ hW₂ σ h) else 0
lemma sSi {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} (σ : C(SD k, P.Total)) :
  sS P hW₁ hW₂ (P.inv.comp σ) = sS P hW₁ hW₂ σ := by
 classical
 unfold sS
 by_cases h : sI P (W₁ ∪ W₂) σ
 ·have h' : sI P (W₁ ∪ W₂) (P.inv.comp σ) := (sIS P _ σ).2 h
  rw [dif_pos h', dif_pos h]
  refine le_antisymm (Nat.find_min' _ ((iG1 P W₁ W₂ _ σ).2 (Nat.find_spec (ei P hW₁ hW₂ σ h)))) (Nat.find_min' _ ((iG1 P W₁ W₂ _ σ).1 (Nat.find_spec (ei P hW₁ hW₂ _ h'))))
 ·have h' : ¬ sI P (W₁ ∪ W₂) (P.inv.comp σ) := fun hc => h ((sIS P _ σ).1 hc)
  rw [dif_neg h', dif_neg h]
lemma sSe {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD k, P.Total)} (h : sI P W₁ σ ∨ sI P W₂ σ) :
  sS P hW₁ hW₂ σ = 0 := by
 classical
 have hu : sI P (W₁ ∪ W₂) σ := h.elim (fun h1 t => Or.inl (h1 t)) (fun h2 t => Or.inr (h2 t))
 unfold sS; rw [dif_pos hu]
 exact Nat.le_zero.1 (Nat.find_min' _ (iGS P W₁ W₂ h))
lemma sSs {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD k, P.Total)} (h : sI P (W₁ ∪ W₂) σ) :
  iG P W₁ W₂ (sS P hW₁ hW₂ σ) σ := by
 classical
 unfold sS; rw [dif_pos h]
 exact Nat.find_spec (ei P hW₁ hW₂ σ h)
lemma sSf {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD (k + 1), P.Total)} (h : sI P (W₁ ∪ W₂) σ) (i : Fin (k + 2)) :
  sS P hW₁ hW₂ (σ.comp (xF i)) ≤ sS P hW₁ hW₂ σ := by
 classical
 have hfi : sI P (W₁ ∪ W₂) (σ.comp (xF i)) := sI0 P _ h _
 have hsp := (sSs P hW₁ hW₂ h).2 i
 conv_lhs => unfold sS; rw [dif_pos hfi]
 exact Nat.find_min' _ hsp
def hS1 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) : SC P.Total k →+ SC P.Total (k + 1) := Finsupp.liftAddHom fun σ =>
  {toFun := fun m => m • dC k (sS P hW₁ hW₂ σ) (Finsupp.single σ 1)
   map_zero' := zero_smul _ _
   map_add' := fun a b => add_smul a b _ }
def rS1 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) : (k : ℕ) → SC P.Total k →+ SC P.Total k
 | 0 => AddMonoidHom.id _
 | k + 1 => AddMonoidHom.id _ - (sB (k + 1)).comp (hS1 P hW₁ hW₂ (k + 1)) - (hS1 P hW₁ hW₂ k).comp (sB k)
lemma hSz {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (z : SC P.Total 0) :
  hS1 P hW₁ hW₂ 0 z = 0 := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by
   simp [hS1, dCz]
lemma sBc {E : Type*} [TopologicalSpace E] (k : ℕ) (z : SC E (k + 2)) :
  sB k (sB (k + 1) z) = 0 := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by
   classical
   ext τ
   let c : C(SD k, E) → ℤ := fun ρ => if ρ = τ then 1 else 0
   have hev : ∀ u : SC E k, u τ = eS c u := fun u =>
    Finsupp.induction_linear u (by simp) (fun a b ha hb => by simp [map_add, ha, hb])
     fun ρ n => by simp [c, eSC, Finsupp.single_apply]
   rw [hev]
   have hm : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
   rw [hm, map_zsmul, map_zsmul, map_zsmul, sBs, map_sum, map_sum]
   simp_rw [map_zsmul, sBs, map_sum, map_zsmul, eSC, one_smul]
   rw [rc k c σ, smul_zero, Finsupp.coe_zero, Pi.zero_apply]
lemma sBr {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (z : SC P.Total (k + 1)) :
  sB k (rS1 P hW₁ hW₂ (k + 1) z) = rS1 P hW₁ hW₂ k (sB k z) := by
 cases k with
 | zero =>
  simp [rS1, map_sub, sBc, hSz]
 | succ m =>
  simp [rS1, map_sub, sBc]
lemma hSi {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (z : SC P.Total k) : sC0 P.inv (k + 1) (hS1 P hW₁ hW₂ k z) = hS1 P hW₁ hW₂ k (sC0 P.inv k z) := by
 refine Finsupp.induction_linear z (by simp)
  (fun a b ha hb => by simp [map_add, ha, hb]) fun σ m => by
   have hm : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
   rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
   simp only [hS1, sCM, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, dCn, sSi]
lemma rS7 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (z : SC P.Total k) :
  sC0 P.inv k (rS1 P hW₁ hW₂ k z) = rS1 P hW₁ hW₂ k (sC0 P.inv k z) := by
 cases k with
 | zero => rfl
 | succ m =>
  simp only [rS1, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply, map_sub, sC2, hSi]
lemma hSs {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD k, P.Total)} (h : sI P W₁ σ ∨ sI P W₂ σ) :
  hS1 P hW₁ hW₂ k (Finsupp.single σ 1) = 0 := by
 simp [hS1, sSe P hW₁ hW₂ h, dC]
lemma rSs {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD k, P.Total)} (h : sI P W₁ σ ∨ sI P W₂ σ) :
  rS1 P hW₁ hW₂ k (Finsupp.single σ 1) = Finsupp.single σ 1 := by
 cases k with
 | zero => rfl
 | succ m =>
  simp only [rS1, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply, hSs P hW₁ hW₂ h, map_zero, sub_zero, sBs, map_sum, map_zsmul]
  have hz : ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • hS1 P hW₁ hW₂ m (Finsupp.single (σ.comp (xF i)) 1) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [hSs P hW₁ hW₂ (h.imp (fun h1 => sI0 P W₁ h1 _) (fun h2 => sI0 P W₂ h2 _)), smul_zero]
  rw [hz, sub_zero]
lemma iS1 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k : ℕ} {z₁ z₂ : SC P.Total k} (h₁ : iS P W₁ W₂ z₁)
  (h₂ : iS P W₁ W₂ z₂) : iS P W₁ W₂ (z₁ + z₂) := by
 classical
 intro τ hτ
 rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
 ·exact h₁ τ h
 ·exact h₂ τ h
lemma iS2 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k : ℕ} (m : ℤ) {z : SC P.Total k} (hz : iS P W₁ W₂ z) :
  iS P W₁ W₂ (m • z) := fun τ hτ =>
 hz τ (Finsupp.support_smul hτ)
lemma iS0 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) {k m M : ℕ} (h : m ≤ M) {z : SC P.Total k} (hz : iS P W₁ W₂ ((sC k)^[m] z)) :
  iS P W₁ W₂ (dC k M z - dC k m z) := by
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
 induction d with
 | zero => simp [iS]
 | succ d ih =>
  have heq : dC k (m + d + 1) z - dC k m z = (dC k (m + d) z - dC k m z) + tC2 k ((sC k)^[m + d] z) := by
   change (dC k (m + d) z + tC2 k ((sC k)^[m + d] z)) - dC k m z = _; abel
  rw [← Nat.add_assoc, heq]
  refine iS1 P W₁ W₂ ih (iS3 P W₁ W₂ ?_)
  have hiter : (sC k)^[m + d] z = (sC k)^[d] ((sC k)^[m] z) := by
   rw [Nat.add_comm m d]; exact Function.iterate_add_apply (sC k) d m z
  rw [hiter]
  clear ih heq hiter
  induction d with
  | zero => exact hz
  | succ d ihd => rw [Function.iterate_succ_apply']; exact iSC P W₁ W₂ ihd
lemma rSi {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {k : ℕ} {σ : C(SD k, P.Total)} (hσ : sI P (W₁ ∪ W₂) σ) :
  iS P W₁ W₂ (rS1 P hW₁ hW₂ k (Finsupp.single σ 1)) := by
 cases k with
 | zero =>
  intro τ hτ
  have : τ = σ := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
  subst this
  have hall : ∀ t : SD 0, t = sV 0 := fun t => by
   ext j; fin_cases j; have h := t.2.2; rw [Fin.sum_univ_one] at h; dsimp [sV]; exact h
  rcases hσ (sV 0) with h1 | h2
  ·exact Or.inl fun t => by rw [hall t]; exact h1
  ·exact Or.inr fun t => by rw [hall t]; exact h2
 | succ m =>
  let M := sS P hW₁ hW₂ σ
  have hid : rS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1) = (sC (m + 1))^[M] (Finsupp.single σ 1) + ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (dC m M (Finsupp.single (σ.comp (xF i)) 1) - dC m (sS P hW₁ hW₂ (σ.comp (xF i)))
        (Finsupp.single (σ.comp (xF i)) 1)) := by
   have hd := dCh m M (Finsupp.single σ 1)
   have h1 : sB (m + 1) (hS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1)) = Finsupp.single σ 1 - (sC (m + 1))^[M] (Finsupp.single σ 1) - dC m M (sB m (Finsupp.single σ 1)) := by
    have h1 : hS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1) = dC (m + 1) M (Finsupp.single σ 1) := by simp [hS1, M]
    rw [h1]; exact eq_sub_of_add_eq' (by rw [add_comm (dC m M _), hd])
   change Finsupp.single σ 1 - sB (m + 1) (hS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1)) - hS1 P hW₁ hW₂ m (sB m (Finsupp.single σ 1)) = _
   rw [h1, sBs, map_sum, map_sum]
   simp only [map_zsmul, hS1, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, smul_sub, Finset.sum_sub_distrib]
   abel
  rw [hid]
  refine iS1 P W₁ W₂ (sSs P hW₁ hW₂ hσ).1 ?_
  classical
  intro τ hτ
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  refine iS2 P W₁ W₂ _ (iS0 P W₁ W₂ (sSf P hW₁ hW₂ hσ i) ?_) τ hi
  have hsp := sSs P hW₁ hW₂ (sI0 P (W₁ ∪ W₂) hσ (xF i))
  cases m with
  | zero => exact hsp
  | succ _ => exact hsp.1
def SR {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup ↥(TK P k A) := RC P W₁ k A ⊓ RC P W₂ k A
def sR {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(SR P W₁ W₂ k A) →+ ↥(SR P W₁ W₂ (k + 1) A) where
 toFun c := ⟨tD P k A c.1, (rC P W₁ k A ⟨c.1, c.2.1⟩).2, (rC P W₂ k A ⟨c.1, c.2.2⟩).2⟩
 map_zero' := Subtype.ext (map_zero _)
 map_add' c₁ c₂ := Subtype.ext (map_add (tD P k A) c₁.1 c₂.1)
def rS {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(SR P W₁ W₂ k A) →+ ↥(RC P (W₁ ∪ W₂) k A) where
 toFun c := ⟨⟨fun σ => eS c.1.1 (rS1 P hW₁ hW₂ k (Finsupp.single σ 1)), fun σ => by
    dsimp only; rw [← sCM P.inv, ← rS7, eS5]⟩,
   fun σ hσ => eS0 c.1.1 _ fun τ hτ =>
    (rSi P hW₁ hW₂ hσ τ hτ).elim (c.2.1 τ) (c.2.2 τ)⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun _ => eS4 _))
 map_add' c₁ c₂ := Subtype.ext (Subtype.ext (funext fun _ =>
  eS2 c₁.1.1 c₂.1.1 _))
def hSC {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(SR P W₁ W₂ (k + 1) A) →+ ↥(SR P W₁ W₂ k A) where
 toFun c := ⟨⟨fun σ => eS c.1.1 (hS1 P hW₁ hW₂ k (Finsupp.single σ 1)), fun σ => by
    dsimp only; rw [← sCM P.inv, ← hSi, eS5]⟩,
   fun σ hσ => by dsimp only; rw [hSs P hW₁ hW₂ (Or.inl hσ), map_zero],
   fun σ hσ => by dsimp only; rw [hSs P hW₁ hW₂ (Or.inr hσ), map_zero]⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun _ => eS4 _))
 map_add' c₁ c₂ := Subtype.ext (Subtype.ext (funext fun _ =>
  eS2 c₁.1.1 c₂.1.1 _))
lemma rS0 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(SR P W₁ W₂ k A)) : rC P (W₁ ∪ W₂) k A (rS P hW₁ hW₂ k A c) = rS P hW₁ hW₂ (k + 1) A (sR P W₁ W₂ k A c) := by
 ext σ
 change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • eS c.1.1 (rS1 P hW₁ hW₂ k (Finsupp.single (σ.comp (xF i)) 1))) = eS (tD P k A c.1).1 (rS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1))
 rw [← eS3, sBr, sBs, map_sum, map_sum]
 exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul]
lemma rS2 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(RC P (W₁ ∪ W₂) k A)) : rS P hW₁ hW₂ k A ⟨c.1, fun σ h => c.2 σ fun t => Or.inl (h t), fun σ h => c.2 σ fun t => Or.inr (h t)⟩ = c := by
 cases k with
 | zero =>
  ext σ; change eS c.1.1 (Finsupp.single σ 1) = c.1.1 σ
  simp [eSC]
 | succ m =>
  ext σ
  change eS c.1.1 (rS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1)) = c.1.1 σ
  by_cases hσ : sI P (W₁ ∪ W₂) σ
  ·rw [c.2 σ hσ]
   exact eS0 c.1.1 _ fun τ hτ =>
    (rSi P hW₁ hW₂ hσ τ hτ).elim (fun h => c.2 τ fun t => Or.inl (h t)) (fun h => c.2 τ fun t => Or.inr (h t))
  ·
   have hM0 : sS P hW₁ hW₂ σ = 0 := by classical unfold sS; rw [dif_neg hσ]
   have hh0 : hS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1) = 0 := by
    simp [hS1, hM0, dC]
   change eS c.1.1 (Finsupp.single σ 1 - sB (m + 1) (hS1 P hW₁ hW₂ (m + 1) (Finsupp.single σ 1)) - hS1 P hW₁ hW₂ m (sB m (Finsupp.single σ 1))) = c.1.1 σ
   rw [hh0, map_zero, sub_zero, map_sub, eSC, one_smul, sBs, map_sum, map_sum]
   refine (sub_eq_self.2 ?_).trans rfl
   refine Finset.sum_eq_zero fun i _ => ?_
   rw [map_zsmul, map_zsmul]; refine (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_).trans (smul_zero _)
   let fi := σ.comp (xF i)
   by_cases hfi : sI P (W₁ ∪ W₂) fi
   ·refine eS0 c.1.1 _ fun τ hτ => c.2 τ ?_
    have hhs : hS1 P hW₁ hW₂ m (Finsupp.single (σ.comp (simplexFace i)) 1) = dC m (sS P hW₁ hW₂ fi) (Finsupp.single fi 1) := by simp [hS1, fi]
    rw [hhs] at hτ
    have hd_in : ∀ r : ℕ, ∀ ρ ∈ (dC m r (Finsupp.single fi 1)).support, sI P (W₁ ∪ W₂) ρ := fun r => by
     induction r with
     | zero => simp [dC]
     | succ r ih =>
      intro ρ hρ; classical
      rcases Finset.mem_union.1 (Finsupp.support_add hρ) with h1 | h2
      ·exact ih ρ h1
      ·refine tC7 P (W₁ ∪ W₂) ?_ ρ h2
       clear ih hρ h2
       induction r with
       | zero => intro q hq; rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]
       | succ r ihr =>
        intro q hq
        change q ∈ ((sC m)^[r + 1] (Finsupp.single fi 1)).support at hq
        rw [Function.iterate_succ_apply'] at hq
        exact sC1 P (W₁ ∪ W₂) ihr q hq
    exact hd_in _ τ hτ
   ·have h0 : sS P hW₁ hW₂ fi = 0 := by classical unfold sS; rw [dif_neg hfi]
    have hh0 : hS1 P hW₁ hW₂ m (Finsupp.single fi 1) = 0 := by simp [hS1, h0, dC]
    rw [hh0, map_zero]
lemma rS3 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (A : Type*) [AddCommGroup A] (c : ↥(SR P W₁ W₂ 0 A)) :
  (rS P hW₁ hW₂ 0 A c).1 = c.1 := by
 ext σ; change eS c.1.1 (Finsupp.single σ 1) = c.1.1 σ; simp [eSC]
lemma rS4 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(SR P W₁ W₂ (k + 1) A)) : c.1 - (rS P hW₁ hW₂ (k + 1) A c).1 = tD P k A (hSC P hW₁ hW₂ k A c).1 + (hSC P hW₁ hW₂ (k + 1) A (sR P W₁ W₂ (k + 1) A c)).1 := by
 ext σ
 change c.1.1 σ - eS c.1.1 (Finsupp.single σ 1 - sB (k + 1) (hS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1)) - hS1 P hW₁ hW₂ k (sB k (Finsupp.single σ 1))) = (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • eS c.1.1 (hS1 P hW₁ hW₂ k (Finsupp.single (σ.comp (xF i)) 1))) + eS (tD P (k + 1) A c.1).1 (hS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1))
 rw [map_sub, map_sub, eSC, one_smul, eS3, sBs, map_sum, map_sum]
 simp_rw [map_zsmul]; abel
lemma rSC {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (c : ↥(SR P W₁ W₂ (k + 1) A)) (hc : sR P W₁ W₂ (k + 1) A c = 0) : c.1 - (rS P hW₁ hW₂ (k + 1) A c).1 = tD P k A (hSC P hW₁ hW₂ k A c).1 := by
 have hh := rS4 P hW₁ hW₂ k A c
 have hz0 : hSC P hW₁ hW₂ (k + 1) A (sR P W₁ W₂ (k + 1) A c) = 0 := (congrArg (hSC P hW₁ hW₂ (k + 1) A) hc).trans (map_zero (hSC P hW₁ hW₂ (k + 1) A))
 have hz : (hSC P hW₁ hW₂ (k + 1) A (sR P W₁ W₂ (k + 1) A c)).1 = 0 := congrArg Subtype.val hz0
 exact hh.trans ((congrArg _ hz).trans (add_zero _))
def dcR {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) : DC ↥U where
 Total := { e : P.Total // P.proj e ∈ U }
 topTotal := instTopologicalSpaceSubtype
 proj := ⟨fun e => ⟨P.proj e.1, e.2⟩, Continuous.subtype_mk (P.proj.continuous.comp csv) _⟩
 inv := ⟨fun e => ⟨P.inv e.1, (P.proj_inv e.1).symm ▸ e.2⟩, Continuous.subtype_mk (P.inv.continuous.comp csv) _⟩
 proj_inv e := Subtype.ext (P.proj_inv e.1)
 inv_inv e := Subtype.ext (P.inv_inv e.1)
def dcM {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) : CM (dcR P U) P where
 base := ⟨Subtype.val, csv⟩
 total := ⟨Subtype.val, csv⟩
 proj_comp _ := rfl
 inv_comp _ := rfl
def eL {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) {r : ℕ} (τ : C(SD r, P.Total)) (hτ : sI P U τ) : C(SD r, (dcR P U).Total) := ⟨fun t => ⟨τ t, hτ t⟩, Continuous.subtype_mk τ.continuous _⟩
def eE {X : Type} [TopologicalSpace X] (P : DC X) (U W : Set X) {A : Type*} [AddCommGroup A] {r : ℕ} (c : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A))
  (τ : C(SD r, P.Total)) : A := by
 classical exact if h : sI P U τ then c.1.1 (eL P U τ h) else 0
lemma eEi {X : Type} [TopologicalSpace X] (P : DC X) (U W : Set X) {A : Type*} [AddCommGroup A] {r : ℕ} (c : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A)) (τ : C(SD r, P.Total)) :
  eE P U W c (P.inv.comp τ) = -eE P U W c τ := by
 classical unfold eE
 by_cases h : sI P U τ
 ·have h' : sI P U (P.inv.comp τ) := (sIS P U τ).2 h
  rw [dif_pos h', dif_pos h]; exact c.1.2 (eL P U τ h)
 ·have h' : ¬ sI P U (P.inv.comp τ) := fun hc => h ((sIS P U τ).1 hc)
  rw [dif_neg h', dif_neg h, neg_zero]
lemma eEW {X : Type} [TopologicalSpace X] (P : DC X) (U W : Set X) {A : Type*} [AddCommGroup A] {r : ℕ} (c : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A)) (τ : C(SD r, P.Total)) (hτ : sI P W τ) :
  eE P U W c τ = 0 := by
 classical unfold eE
 split_ifs with h
 ·exact c.2 (eL P U τ h) fun t => hτ t
 ·rfl
lemma eEb {X : Type} [TopologicalSpace X] (P : DC X) (U W : Set X) {A : Type*} [AddCommGroup A] {r : ℕ} (c : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A)) (z : SC P.Total (r + 1)) (hz : iS P U W z) : eS (eE P U W c) (sB r z) = eS (eE P U W (rC (dcR P U) (Subtype.val ⁻¹' W) r A c)) z := by
 classical
 have hze : z = ∑ τ ∈ z.support, z τ • Finsupp.single τ 1 := by
  ext τ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
 rw [hze, map_sum, map_sum, map_sum]
 refine Finset.sum_congr rfl fun τ hτ => ?_
 rw [map_zsmul, map_zsmul, map_zsmul]; congr 1
 rw [sBs, map_sum, eSC, one_smul]
 simp_rw [map_zsmul, eSC, one_smul]
 rcases hz τ hτ with hτU | hτW
 ·unfold eE; rw [dif_pos hτU]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
  rw [dif_pos (sI0 P U hτU _)]; rfl
 ·rw [eEW P U W _ τ hτW]
  exact Finset.sum_eq_zero fun i _ => by
   rw [eEW P U W c _ (sI0 P W hτW _), smul_zero]
def eP2 {X : Type} [TopologicalSpace X] (P : DC X) {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (A : Type*) [AddCommGroup A] (r : ℕ) : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A) →+ ↥(RC P W r A) where
 toFun c := ⟨⟨fun σ => eS (eE P U W c) (rS1 P hU hW r (Finsupp.single σ 1)), fun σ => by
    dsimp only; rw [← sCM P.inv, ← rS7, eS6]
    generalize rS1 P hU hW r (Finsupp.single σ 1) = z
    refine Finsupp.induction_linear z (by simp)
     (fun a b ha hb => by rw [map_add, map_add, ha, hb, neg_add]) fun τ m => by
      simp [eSC, eEi P U W c τ]⟩,
   fun σ hσ => by
    show eS (eE P U W c) (rS1 P hU hW r (Finsupp.single σ 1)) = 0
    rw [rSs P hU hW (Or.inr hσ), eSC, one_smul]
    exact eEW P U W c σ hσ⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun σ =>
  eS0 _ _ fun τ _ => by
   classical unfold eE; split_ifs <;> rfl))
 map_add' c₁ c₂ := Subtype.ext (Subtype.ext (funext fun σ => by
  have hadd : eE P U W (c₁ + c₂) = eE P U W c₁ + eE P U W c₂ := funext fun τ => by
    classical
    change (if h : sI P U τ then (c₁ + c₂).1.1 (eL P U τ h) else 0) = (if h : sI P U τ then c₁.1.1 (eL P U τ h) else 0) + (if h : sI P U τ then c₂.1.1 (eL P U τ h) else 0)
    by_cases h : sI P U τ
    ·rw [dif_pos h, dif_pos h, dif_pos h]; rfl
    ·rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  show eS (eE P U W (c₁ + c₂)) _ = eS (eE P U W c₁) _ + eS (eE P U W c₂) _
  rw [hadd]; exact eS2 _ _ _))
lemma ePc {X : Type} [TopologicalSpace X] (P : DC X) {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = Set.univ) (A : Type*) [AddCommGroup A] (r : ℕ) (c : ↥(RC (dcR P U) (Subtype.val ⁻¹' W) r A)) : rC P W r A (eP2 P hU hW A r c) = eP2 P hU hW A (r + 1) (rC (dcR P U) (Subtype.val ⁻¹' W) r A c) := by
 ext σ
 have hsm : iS P U W (rS1 P hU hW (r + 1) (Finsupp.single σ 1)) := rSi P hU hW (fun t => by
   have : P.proj (σ t) ∈ Set.univ := Set.mem_univ _; rwa [← hcov] at this)
 change (∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • eS (eE P U W c) (rS1 P hU hW r (Finsupp.single (σ.comp (xF i)) 1))) = eS (eE P U W (rC _ _ r A c)) (rS1 P hU hW (r + 1) (Finsupp.single σ 1))
 rw [← eEb P U W c _ hsm, sBr, sBs, map_sum, map_sum]
 exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul]
def eH {X : Type} [TopologicalSpace X] (P : DC X) {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (A : Type*) [AddCommGroup A] (r : ℕ) : ↥(RC P W (r + 1) A) →+ ↥(RC P W r A) where
 toFun c := ⟨⟨fun σ => -eS c.1.1 (hS1 P hU hW r (Finsupp.single σ 1)), fun σ => by
    dsimp only
    rw [← sCM P.inv, ← hSi, eS5, neg_neg]⟩,
   fun σ hσ => by
    show -eS c.1.1 (hS1 P hU hW r (Finsupp.single σ 1)) = 0
    rw [hSs P hU hW (Or.inr hσ), map_zero, neg_zero]⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun σ => by
  let zs := hS1 P hU hW r (Finsupp.single σ 1)
  show -eS (0 : C(SD (r + 1), P.Total) → A) zs = 0
  rw [eS4 zs, neg_zero]))
 map_add' c₁ c₂ := Subtype.ext (Subtype.ext (funext fun σ => by
  let zs := hS1 P hU hW r (Finsupp.single σ 1)
  show -eS (c₁.1.1 + c₂.1.1) zs = -(eS c₁.1.1 zs) + -(eS c₂.1.1 zs)
  rw [eS2 c₁.1.1 c₂.1.1 zs, neg_add]))
theorem rEb {X : Type} [TopologicalSpace X] (P : DC X) {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = Set.univ) (k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective
   (rP (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) k A) := by
 classical
 let invMap := lRC (eP2 P hU hW A) (ePc P hU hW hcov A) k
 let fwdMap := rP (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) k A
 have hright : ∀ β, fwdMap (invMap β) = β := by
  intro β
  obtain ⟨u, rfl⟩ := rCs β
  have hco : rPC (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W)
    (fun _ h => h) A k (eP2 P hU hW A k u.1) = u.1 := by
   ext σ
   have hUσ : sI P U ((dcM P U).total.comp σ) := fun t => (σ t).2
   show eS (eE P U W u.1) (rS1 P hU hW k (Finsupp.single ((dcM P U).total.comp σ) 1)) = u.1.1.1 σ
   rw [rSs P hU hW (Or.inl hUσ), eSC, one_smul]
   unfold eE; rw [dif_pos hUσ]; rfl
  have huc : eP2 P hU hW A k u.1 ∈ RC1 P W k A := by
   have huz : rC (dcR P U) (Subtype.val ⁻¹' W) k A u.1 = 0 := u.2
   show rC P W k A _ = 0
   rw [ePc P hU hW hcov A k u.1, huz, map_zero]
  let v : ↥(RC1 P W k A) := ⟨eP2 P hU hW A k u.1, huc⟩
  have h1 : invMap (rC0 u) = rC0 v := lR (eP2 P hU hW A) (ePc P hU hW hcov A) k u
  have h2 : fwdMap (rC0 v) = rC0 u := (lR _ _ k v).trans (congrArg rC0 (Subtype.ext hco))
  exact (congrArg fwdMap h1).trans h2
 have hleft : ∀ α, invMap (fwdMap α) = α := by
  have hco_eq : ∀ r (c : ↥(RC P W r A)) (σ : C(SD r, P.Total)), (eP2 P hU hW A r
     (rPC (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) A r c)).1.1 σ =
     eS c.1.1 (rS1 P hU hW r (Finsupp.single σ 1)) := fun r c σ => by
   have hsm : iS P U W (rS1 P hU hW r (Finsupp.single σ 1)) := rSi P hU hW (fun t => by
     have : P.proj (σ t) ∈ Set.univ := Set.mem_univ _; rwa [← hcov] at this)
   let ec := eE P U W
    (rPC (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) A r c)
   let zs := rS1 P hU hW r (Finsupp.single σ 1)
   show eS ec zs = eS c.1.1 zs
   refine sub_eq_zero.1 ?_
   have hsub : eS ec zs - eS c.1.1 zs = eS (ec - c.1.1) zs := by
    have ha := eS2 (ec - c.1.1) c.1.1 zs
    rw [sub_add_cancel] at ha; exact (eq_sub_of_add_eq ha.symm).symm
   rw [hsub]
   refine eS0 _ _ fun τ hτ => ?_
   show ec τ - c.1.1 τ = 0
   rcases hsm τ hτ with hτU | hτW
   ·dsimp only [ec]; unfold eE; rw [dif_pos hτU]; exact sub_self _
   ·rw [show ec τ = 0 from eEW P U W _ τ hτW, c.2 τ hτW, sub_self]
  let compCo (r : ℕ) := (eP2 P hU hW A r).comp
   (rPC (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) A r)
  have hcomp_comm : ∀ r c, rC P W r A (compCo r c) = compCo (r + 1) (rC P W r A c) := fun r c => ePc P hU hW hcov A r _
  have hcomp_eq : lRC compCo hcomp_comm k = lRC (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) k := by
   refine lR0 compCo (fun _ => AddMonoidHom.id _) hcomp_comm (fun _ _ => rfl) (eH P hU hW A) ?_ ?_ k
   ·intro c; ext σ
    have h0c : (compCo 0 c).1.1 σ = eS c.1.1 (rS1 P hU hW 0 (Finsupp.single σ 1)) := hco_eq 0 c σ
    show (compCo 0 c).1.1 σ - c.1.1 σ = -eS (rC P W 0 A c).1.1 (hS1 P hU hW 0 (Finsupp.single σ 1))
    rw [h0c, hSz, map_zero, neg_zero]
    show eS c.1.1 (Finsupp.single σ 1) - c.1.1 σ = 0
    rw [eSC, one_smul, sub_self]
   ·intro r c; ext σ
    have hrc : (compCo (r + 1) c).1.1 σ = eS c.1.1 (rS1 P hU hW (r + 1) (Finsupp.single σ 1)) := hco_eq (r + 1) c σ
    show (compCo (r + 1) c).1.1 σ - c.1.1 σ = _
    rw [hrc]
    change eS c.1.1 (Finsupp.single σ 1 - sB (r + 1) (hS1 P hU hW (r + 1) (Finsupp.single σ 1)) - hS1 P hU hW r (sB r (Finsupp.single σ 1))) - c.1.1 σ = (∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • (-eS c.1.1 (hS1 P hU hW r (Finsupp.single (σ.comp (xF i)) 1)))) + (-eS (tD P (r + 1) A c.1).1 (hS1 P hU hW (r + 1) (Finsupp.single σ 1)))
    rw [map_sub, map_sub, eSC, one_smul, eS3, sBs, map_sum, map_sum]
    simp_rw [map_zsmul, smul_neg]; rw [Finset.sum_neg_distrib]; abel
  intro α
  obtain ⟨u, rfl⟩ := rCs α
  have h0u : rC P W k A u.1 = 0 := u.2
  let fu : ↥(RC1 (dcR P U) (Subtype.val ⁻¹' W) k A) := ⟨rPC (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
     congrArg (fun q : ↥(RC P W (k + 1) A) => q.1.1 ((dcM P U).total.comp σ)) h0u))⟩
  have h12 : invMap (fwdMap (rC0 u)) = lRC compCo hcomp_comm k (rC0 u) := by
   have hf1 : fwdMap (rC0 u) = rC0 fu := lR _ _ k u
   rw [hf1]
   exact (lR (eP2 P hU hW A) (ePc P hU hW hcov A) k fu).trans (lR compCo hcomp_comm k u).symm
  exact h12.trans ((DFunLike.congr_fun hcomp_eq (rC0 u)).trans (lR (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) k u))
 exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
def rE {X : Type} [TopologicalSpace X] (P : DC X) {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = Set.univ) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 P W k A ≃+ RC0 (dcR P U) (Subtype.val ⁻¹' W) k A := AddEquiv.ofBijective
  (rP (dcM P U) (W₁ := Subtype.val ⁻¹' W) (W₂ := W) (fun _ h => h) k A)
  (rEb P hU hW hcov k A)
def rM9 {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 P (W₁ ∪ W₂) k A →+ RC0 P W₁ k A × RC0 P W₂ k A := AddMonoidHom.prod (rM P sUL k A) (rM P sUR k A)
def rMS {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 P W₁ k A × RC0 P W₂ k A →+ RC0 P (W₁ ∩ W₂) k A := (rM P sIL k A).comp (AddMonoidHom.fst _ _) - (rM P sIR k A).comp (AddMonoidHom.snd _ _)
def mS {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(RC P (W₁ ∩ W₂) k A) →+ ↥(RC P W₁ k A) where
 toFun d := open scoped Classical in ⟨⟨fun σ => if sI P W₁ σ then 0 else d.1.1 σ, fun σ => by
    simp only [sIS]
    have hiff : sI P W₁ (P.inv.comp σ) ↔ sI P W₁ σ := sIS P W₁ σ
    by_cases hs : sI P W₁ σ
    ·rw [if_pos (hiff.2 hs), if_pos hs, neg_zero]
    ·rw [if_neg (fun h => hs (hiff.1 h)), if_neg hs, d.1.2 σ]⟩,
   fun σ hσ => if_pos hσ⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun _ => by classical dsimp; split_ifs <;> rfl))
 map_add' d₁ d₂ := Subtype.ext (Subtype.ext (funext fun _ => by
  classical dsimp; split_ifs <;> [exact (add_zero 0).symm; rfl]))
def mSR {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(RC P (W₁ ∩ W₂) k A) →+ ↥(RC P W₂ k A) where
 toFun d := open scoped Classical in ⟨⟨fun σ => if sI P W₁ σ then -d.1.1 σ else 0, fun σ => by
    simp only [sIS]
    have hiff : sI P W₁ (P.inv.comp σ) ↔ sI P W₁ σ := sIS P W₁ σ
    by_cases hs : sI P W₁ σ
    ·rw [if_pos (hiff.2 hs), if_pos hs, d.1.2 σ]
    ·rw [if_neg (fun h => hs (hiff.1 h)), if_neg hs, neg_zero]⟩,
   fun σ hσ₂ => by
    dsimp; split_ifs with hσ₁
    ·rw [d.2 σ fun t => ⟨hσ₁ t, hσ₂ t⟩, neg_zero]
    ·rfl⟩
 map_zero' := Subtype.ext (Subtype.ext (funext fun _ => by
  classical dsimp; split_ifs <;> [exact neg_zero; rfl]))
 map_add' d₁ d₂ := Subtype.ext (Subtype.ext (funext fun _ => by
  classical dsimp; split_ifs <;> [exact neg_add _ _; exact (add_zero 0).symm]))
lemma mSs {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] (d : ↥(RC P (W₁ ∩ W₂) k A)) :
  (mS P W₁ W₂ k A d).1 - (mSR P W₁ W₂ k A d).1 = d.1 := by
 classical
 ext σ
 change (if sI P W₁ σ then 0 else d.1.1 σ) - (if sI P W₁ σ then -d.1.1 σ else 0) = d.1.1 σ
 split_ifs <;> simp
lemma mSc {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) {A : Type*} [AddCommGroup A] (u : ↥(RC1 P (W₁ ∩ W₂) k A)) : tD P k A (mS P W₁ W₂ k A u.1).1 = tD P k A (mSR P W₁ W₂ k A u.1).1 := by
 refine sub_eq_zero.1 ?_
 rw [← map_sub, mSs]
 exact congrArg Subtype.val u.2
def mSS {X : Type} [TopologicalSpace X] (P : DC X) (W₁ W₂ : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(RC1 P (W₁ ∩ W₂) k A) →+ ↥(SR P W₁ W₂ (k + 1) A) where
 toFun u := ⟨tD P k A (mS P W₁ W₂ k A u.1).1, (rC P W₁ k A (mS P W₁ W₂ k A u.1)).2, (mSc P W₁ W₂ k u).symm ▸ (rC P W₂ k A (mSR P W₁ W₂ k A u.1)).2⟩
 map_zero' := Subtype.ext (by
  change tD P k A (mS P W₁ W₂ k A (0 : ↥(RC1 P (W₁ ∩ W₂) k A)).1).1 = 0
  have h0 : (mS P W₁ W₂ k A (0 : ↥(RC P (W₁ ∩ W₂) k A))).1 = 0 := congrArg Subtype.val (map_zero (mS P W₁ W₂ k A))
  exact (congrArg (tD P k A) h0).trans (map_zero _))
 map_add' u₁ u₂ := Subtype.ext (by
  have h1 : (mS P W₁ W₂ k A (u₁.1 + u₂.1)).1 = (mS P W₁ W₂ k A u₁.1).1 + (mS P W₁ W₂ k A u₂.1).1 := congrArg Subtype.val (map_add (mS P W₁ W₂ k A) u₁.1 u₂.1)
  exact (congrArg (tD P k A) h1).trans (map_add (tD P k A) _ _))
def mD {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] : ↥(RC1 P (W₁ ∩ W₂) k A) →+ ↥(RC1 P (W₁ ∪ W₂) (k + 1) A) where
 toFun u := ⟨rS P hW₁ hW₂ (k + 1) A (mSS P W₁ W₂ k A u), by
   have hs0 : sR P W₁ W₂ (k + 1) A (mSS P W₁ W₂ k A u) = 0 := Subtype.ext (tCc P k A _)
   exact (rS0 P hW₁ hW₂ (k + 1) A _).trans ((congrArg (rS P hW₁ hW₂ (k + 2) A) hs0).trans (map_zero _))⟩
 map_zero' := Subtype.ext (by
  exact (congrArg (rS P hW₁ hW₂ (k + 1) A) (map_zero _)).trans (map_zero _))
 map_add' u₁ u₂ := Subtype.ext (by
  exact (congrArg (rS P hW₁ hW₂ (k + 1) A) (map_add _ u₁ u₂)).trans (map_add _ _ _))
lemma mDc {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (u : ↥(RC1 P (W₁ ∩ W₂) k A)) (c₁ : ↥(RC P W₁ k A)) (c₂ : ↥(RC P W₂ k A)) (hdiff : c₁.1 - c₂.1 = u.1.1) (s : ↥(SR P W₁ W₂ (k + 1) A)) (hs : s.1 = tD P k A c₁.1) : ∃ b : ↥(RC P (W₁ ∪ W₂) k A), rC P (W₁ ∪ W₂) k A b = (mD P hW₁ hW₂ k A u).1 - rS P hW₁ hW₂ (k + 1) A s := by
 let l := mS P W₁ W₂ k A u.1
 let r := mSR P W₁ W₂ k A u.1
 have heq12 : l.1 - c₁.1 = r.1 - c₂.1 := by
  have hsub : l.1 - r.1 = u.1.1 := mSs P W₁ W₂ k A u.1
  have : l.1 - c₁.1 = (l.1 - r.1) - (c₁.1 - c₂.1) + (r.1 - c₂.1) := by abel
  rw [this, hsub, hdiff, sub_self, zero_add]
 let e : ↥(SR P W₁ W₂ k A) := ⟨l.1 - c₁.1, (l - c₁).2, heq12.symm ▸ (r - c₂).2⟩
 have hde : sR P W₁ W₂ k A e = mSS P W₁ W₂ k A u - s := Subtype.ext (by
   show tD P k A (l.1 - c₁.1) = tD P k A l.1 - s.1
   rw [hs]; exact map_sub (tD P k A) l.1 c₁.1)
 exact ⟨rS P hW₁ hW₂ k A e, (rS0 P hW₁ hW₂ k A e).trans ((congrArg (rS P hW₁ hW₂ (k + 1) A) hde).trans (map_sub _ _ _))⟩
def rMD {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) (A : Type*) [AddCommGroup A] : RC0 P (W₁ ∩ W₂) k A →+ RC0 P (W₁ ∪ W₂) (k + 1) A := QuotientAddGroup.map _ _ (mD P hW₁ hW₂ k A) fun u hu => by
  cases k with
  | zero =>
   have : u = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hu)
   change (mD P hW₁ hW₂ 0 A u).1 ∈ RC2 P (W₁ ∪ W₂) 1 A
   rw [this, map_zero]; exact zero_mem _
  | succ m =>
   obtain ⟨w, hw⟩ := hu
   let c₁ := rC P W₁ m A (mS P W₁ W₂ m A w)
   let c₂ := rC P W₂ m A (mSR P W₁ W₂ m A w)
   have hdiff : c₁.1 - c₂.1 = u.1.1 := by
    change tD P m A _ - tD P m A _ = u.1.1
    rw [← map_sub, mSs]; exact congrArg Subtype.val hw
   have hdc1 : tD P (m + 1) A c₁.1 = 0 := tCc P m A _
   obtain ⟨b, hb⟩ := mDc P hW₁ hW₂ (m + 1) u c₁ c₂ hdiff 0 hdc1.symm
   have hz0 : rS P hW₁ hW₂ (m + 2) A 0 = 0 := map_zero (rS P hW₁ hW₂ (m + 2) A)
   exact ⟨b, hb.trans ((congrArg _ hz0).trans (sub_zero _))⟩
lemma rM2 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (u : ↥(RC1 P (W₁ ∩ W₂) k A)) (c₁ : ↥(RC P W₁ k A)) (c₂ : ↥(RC P W₂ k A)) (hdiff : c₁.1 - c₂.1 = u.1.1) : ∃ w : ↥(RC1 P (W₁ ∪ W₂) (k + 1) A), w.1 = rS P hW₁ hW₂ (k + 1) A ⟨tD P k A c₁.1, (rC P W₁ k A c₁).2, by
     have : tD P k A c₁.1 = tD P k A c₂.1 := sub_eq_zero.1 (by rw [← map_sub, hdiff]; exact congrArg Subtype.val u.2)
     rw [this]; exact (rC P W₂ k A c₂).2⟩ ∧
   rMD P hW₁ hW₂ k A (rC0 u) = rC0 w := by
 let s : ↥(SR P W₁ W₂ (k + 1) A) := ⟨tD P k A c₁.1, (rC P W₁ k A c₁).2, by
   have : tD P k A c₁.1 = tD P k A c₂.1 := sub_eq_zero.1 (by rw [← map_sub, hdiff]; exact congrArg Subtype.val u.2)
   rw [this]; exact (rC P W₂ k A c₂).2⟩
 let w : ↥(RC1 P (W₁ ∪ W₂) (k + 1) A) := ⟨rS P hW₁ hW₂ (k + 1) A s, by
   change rC P (W₁ ∪ W₂) (k + 1) A _ = 0
   rw [rS0]
   have : sR P W₁ W₂ (k + 1) A s = 0 := Subtype.ext (tCc P k A c₁.1)
   rw [this, map_zero]⟩
 refine ⟨w, rfl, sub_eq_zero.1 ?_⟩
 change rC0 (mD P hW₁ hW₂ k A u) - rC0 w = 0
 rw [← map_sub, rCe]
 have heq12 : (mS P W₁ W₂ k A u.1).1 - c₁.1 = (mSR P W₁ W₂ k A u.1).1 - c₂.1 := by
  have hs := mSs P W₁ W₂ k A u.1
  calc (mS P W₁ W₂ k A u.1).1 - c₁.1
    = ((mS P W₁ W₂ k A u.1).1 - (mSR P W₁ W₂ k A u.1).1) - (c₁.1 - c₂.1) + ((mSR P W₁ W₂ k A u.1).1 - c₂.1) := by abel
   _ = (mSR P W₁ W₂ k A u.1).1 - c₂.1 := by rw [hs, hdiff, sub_self, zero_add]
 let e : ↥(SR P W₁ W₂ k A) := ⟨(mS P W₁ W₂ k A u.1).1 - c₁.1, (mS P W₁ W₂ k A u.1 - c₁).2, heq12.symm ▸ (mSR P W₁ W₂ k A u.1 - c₂).2⟩
 refine ⟨rS P hW₁ hW₂ k A e, ?_⟩
 rw [rS0]
 change rS P hW₁ hW₂ (k + 1) A _ = rS P hW₁ hW₂ (k + 1) A _ - rS P hW₁ hW₂ (k + 1) A s
 rw [← map_sub]; congr 1; exact Subtype.ext (map_sub (tD P k A) _ _)
lemma rM8 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (β : RC0 P W₁ k A × RC0 P W₂ k A) :
  rMS P W₁ W₂ k A β = 0 ↔ ∃ α, rM9 P W₁ W₂ k A α = β := by
 constructor
 ·intro h0
  obtain ⟨u₁, hu₁⟩ := rCs β.1
  obtain ⟨u₂, hu₂⟩ := rCs β.2
  have hβ : β = (rC0 u₁, rC0 u₂) := Prod.ext hu₁.symm hu₂.symm
  subst hβ
  have hcb : (⟨u₁.1.1 - u₂.1.1, fun σ hσ => by
    change u₁.1.1.1 σ - u₂.1.1.1 σ = 0
    rw [u₁.1.2 σ fun t => (hσ t).1, u₂.1.2 σ fun t => (hσ t).2, sub_self]⟩ :
    ↥(RC P (W₁ ∩ W₂) k A)) ∈ RC2 P (W₁ ∩ W₂) k A := by
   cases k <;> exact (rCe _).1 h0
  cases k with
  | zero =>
   have heq : u₁.1.1 = u₂.1.1 := sub_eq_zero.1 (congrArg Subtype.val (AddSubgroup.mem_bot.1 hcb))
   let s : ↥(SR P W₁ W₂ 0 A) := ⟨u₁.1.1, u₁.1.2, heq ▸ u₂.1.2⟩
   let w : ↥(RC1 P (W₁ ∪ W₂) 0 A) := ⟨rS P hW₁ hW₂ 0 A s, by
     change rC P (W₁ ∪ W₂) 0 A _ = 0
     rw [rS0]
     have : sR P W₁ W₂ 0 A s = 0 := Subtype.ext (show tD P 0 A u₁.1.1 = 0 from congrArg Subtype.val u₁.2)
     rw [this, map_zero]⟩
   refine ⟨rC0 w, Prod.ext ?_ ?_⟩
   ·apply congrArg rC0; ext σ
    exact congrFun (congrArg Subtype.val (rS3 P hW₁ hW₂ A s)) σ
   ·apply congrArg rC0; ext σ
    exact (congrFun (congrArg Subtype.val (rS3 P hW₁ hW₂ A s)) σ).trans (congrFun (congrArg Subtype.val heq) σ)
  | succ m =>
   obtain ⟨d, hd⟩ := hcb
   let d₁ := mS P W₁ W₂ m A d
   let d₂ := mSR P W₁ W₂ m A d
   let u₁' := u₁.1 - rC P W₁ m A d₁
   let u₂' := u₂.1 - rC P W₂ m A d₂
   have heq : u₁'.1 = u₂'.1 := sub_eq_zero.1 (by
    change (u₁.1.1 - tD P m A d₁.1) - (u₂.1.1 - tD P m A d₂.1) = 0
    have h12 : tD P m A d₁.1 - tD P m A d₂.1 = u₁.1.1 - u₂.1.1 := by
     rw [← map_sub, mSs]; exact congrArg Subtype.val hd
    calc (u₁.1.1 - tD P m A d₁.1) -
       (u₂.1.1 - tD P m A d₂.1)
      = (u₁.1.1 - u₂.1.1) - (tD P m A d₁.1 - tD P m A d₂.1) := by abel
     _ = 0 := by rw [h12, sub_self])
   let s : ↥(SR P W₁ W₂ (m + 1) A) := ⟨u₁'.1, u₁'.2, heq ▸ u₂'.2⟩
   have hds : sR P W₁ W₂ (m + 1) A s = 0 := Subtype.ext (by
    change tD P (m + 1) A (u₁.1.1 - tD P m A d₁.1) = 0
    have hdu : tD P (m + 1) A u₁.1.1 = 0 := congrArg Subtype.val u₁.2
    rw [map_sub, hdu, tCc, sub_zero])
   let w : ↥(RC1 P (W₁ ∪ W₂) (m + 1) A) := ⟨rS P hW₁ hW₂ (m + 1) A s, by
     change rC P (W₁ ∪ W₂) (m + 1) A _ = 0
     rw [rS0, hds, map_zero]⟩
   have hhom := rSC P hW₁ hW₂ m A s hds
   let h := hSC P hW₁ hW₂ m A s
   refine ⟨rC0 w, Prod.ext (sub_eq_zero.1 ?_) (sub_eq_zero.1 ?_)⟩
   ·change rC0 _ - rC0 u₁ = 0
    rw [← map_sub, rCe]
    refine ⟨-(d₁ + ⟨h.1, h.2.1⟩), Subtype.ext ?_⟩
    change tD P m A (-(d₁.1 + h.1)) = (rS P hW₁ hW₂ (m + 1) A s).1 - u₁.1.1
    rw [map_neg, map_add, ← hhom]; change -(tD P m A d₁.1 + ((u₁.1.1 - tD P m A d₁.1) - _)) = _; abel
   ·change rC0 _ - rC0 u₂ = 0
    rw [← map_sub, rCe]
    refine ⟨-(d₂ + ⟨h.1, h.2.2⟩), Subtype.ext ?_⟩
    let δ := tD P m A
    let rs := (rS P hW₁ hW₂ (m + 1) A s).1
    have hdh : δ h.1 = s.1 - rs := hhom.symm
    have hs2 : s.1 = u₂.1.1 - δ d₂.1 := heq
    show δ (-(d₂.1 + h.1)) = rs - u₂.1.1
    calc δ (-(d₂.1 + h.1)) = -δ (d₂.1 + h.1) := map_neg δ (d₂.1 + h.1)
     _ = -(δ d₂.1 + δ h.1) := congrArg Neg.neg (map_add δ d₂.1 h.1)
     _ = -(δ d₂.1 + (s.1 - rs)) := by rw [hdh]
     _ = -(δ d₂.1 + ((u₂.1.1 - δ d₂.1) - rs)) := by rw [hs2]
     _ = rs - u₂.1.1 := by abel
 ·rintro ⟨α, rfl⟩
  obtain ⟨u, rfl⟩ := rCs α
  show rM P _ k A (rM P _ k A (rC0 u)) - rM P _ k A (rM P _ k A (rC0 u)) = 0
  dsimp only [rM]; rw [rPc, rPc]; exact sub_self _
lemma rM3 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (γ : RC0 P (W₁ ∩ W₂) k A) :
  rMD P hW₁ hW₂ k A γ = 0 ↔ ∃ β, rMS P W₁ W₂ k A β = γ := by
 constructor
 ·intro h0
  obtain ⟨u, rfl⟩ := rCs γ
  obtain ⟨b, hb⟩ := (rCe (mD P hW₁ hW₂ k A u)).1 h0
  let c₁ := mS P W₁ W₂ k A u.1
  let c₂ := mSR P W₁ W₂ k A u.1
  let s : ↥(SR P W₁ W₂ (k + 1) A) := ⟨tD P k A c₁.1, (rC P W₁ k A c₁).2, (mSc P W₁ W₂ k u).symm ▸ (rC P W₂ k A c₂).2⟩
  have hds : sR P W₁ W₂ (k + 1) A s = 0 := Subtype.ext (tCc P k A c₁.1)
  have hhom : s.1 - (rS P hW₁ hW₂ (k + 1) A s).1 = tD P k A (hSC P hW₁ hW₂ k A s).1 := rSC P hW₁ hW₂ k A s hds
  let h := hSC P hW₁ hW₂ k A s
  have hscob : s.1 = tD P k A (b.1 + h.1) := by
   rw [map_add]
   have hb' : tD P k A b.1 = (rS P hW₁ hW₂ (k + 1) A s).1 := congrArg Subtype.val hb
   rw [hb', ← hhom]; abel
  let z₁ : ↥(RC1 P W₁ k A) := ⟨c₁ - ⟨b.1 + h.1, AddSubgroup.add_mem _ (fun σ hσ => b.2 σ fun t => Or.inl (hσ t)) h.2.1⟩, Subtype.ext (by
     change tD P k A (c₁.1 - (b.1 + h.1)) = 0
     rw [map_sub, ← hscob]; exact sub_self s.1)⟩
  let z₂ : ↥(RC1 P W₂ k A) := ⟨c₂ - ⟨b.1 + h.1, AddSubgroup.add_mem _ (fun σ hσ => b.2 σ fun t => Or.inr (hσ t)) h.2.2⟩, Subtype.ext (by
     change tD P k A (c₂.1 - (b.1 + h.1)) = 0
     rw [map_sub, ← mSc P W₁ W₂ k u, ← hscob]; exact sub_self s.1)⟩
  refine ⟨(rC0 z₁, rC0 z₂), ?_⟩
  have heq : z₁.1.1 - z₂.1.1 = u.1.1 := by
   change (c₁.1 - (b.1 + h.1)) - (c₂.1 - (b.1 + h.1)) = u.1.1
   rw [sub_sub_sub_cancel_right]; exact mSs P W₁ W₂ k A u.1
  cases k <;>
  ·change rC0 _ - rC0 _ = rC0 u
   rw [← map_sub]; congr 1; exact Subtype.ext (Subtype.ext heq)
 ·rintro ⟨⟨β₁, β₂⟩, rfl⟩
  obtain ⟨z₁, rfl⟩ := rCs β₁
  obtain ⟨z₂, rfl⟩ := rCs β₂
  let u : ↥(RC1 P (W₁ ∩ W₂) k A) := ⟨⟨z₁.1.1 - z₂.1.1, fun σ hσ => by
     change z₁.1.1.1 σ - z₂.1.1.1 σ = 0
     rw [z₁.1.2 σ fun t => (hσ t).1, z₂.1.2 σ fun t => (hσ t).2, sub_self]⟩,
    Subtype.ext (by
     show tD P k A (z₁.1.1 - z₂.1.1) = 0
     rw [map_sub]
     have h1 : tD P k A z₁.1.1 = 0 := congrArg Subtype.val z₁.2
     have h2 : tD P k A z₂.1.1 = 0 := congrArg Subtype.val z₂.2
     rw [h1, h2, sub_self])⟩
  have hmv : rMS P W₁ W₂ k A (rC0 z₁, rC0 z₂) = rC0 u := by
   cases k <;> rfl
  rw [hmv]
  obtain ⟨w, hw, heq⟩ := rM2 P hW₁ hW₂ k u z₁.1 z₂.1 rfl
  rw [heq]
  have hdz1 : tD P k A z₁.1.1 = 0 := Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC P W₁ (k + 1) A) => q.1.1 σ) (show rC P W₁ k A z₁.1 = 0 from z₁.2))
  have hw0 : w = 0 := by
   apply Subtype.ext
   refine hw.trans ?_
   exact (congrArg (rS P hW₁ hW₂ (k + 1) A) (Subtype.ext hdz1)).trans (map_zero _)
  rw [hw0, map_zero]
lemma rM7 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (α : RC0 P (W₁ ∪ W₂) (k + 1) A) :
  rM9 P W₁ W₂ (k + 1) A α = 0 ↔ ∃ γ, rMD P hW₁ hW₂ k A γ = α := by
 constructor
 ·intro h0
  obtain ⟨w, rfl⟩ := rCs α
  obtain ⟨c₁, hc₁⟩ := (rCe _).1 (congrArg Prod.fst h0)
  obtain ⟨c₂, hc₂⟩ := (rCe _).1 (congrArg Prod.snd h0)
  have hdc1 : tD P k A c₁.1 = w.1.1 := congrArg Subtype.val hc₁
  have hdc2 : tD P k A c₂.1 = w.1.1 := congrArg Subtype.val hc₂
  let u : ↥(RC1 P (W₁ ∩ W₂) k A) := ⟨⟨c₁.1 - c₂.1, fun σ hσ => by
     change c₁.1.1 σ - c₂.1.1 σ = 0
     rw [c₁.2 σ fun t => (hσ t).1, c₂.2 σ fun t => (hσ t).2, sub_self]⟩,
    Subtype.ext (by
     change tD P k A (c₁.1 - c₂.1) = 0
     rw [map_sub, hdc1, hdc2, sub_self])⟩
  obtain ⟨w', hw', heq⟩ := rM2 P hW₁ hW₂ k u c₁ c₂ rfl
  refine ⟨rC0 u, heq.trans ?_⟩
  congr 1; apply Subtype.ext
  rw [hw', ← rS2 P hW₁ hW₂ (k + 1) A w.1]
  congr 1; exact Subtype.ext hdc1
 ·rintro ⟨γ, rfl⟩
  obtain ⟨u, rfl⟩ := rCs γ
  let c₁ := mS P W₁ W₂ k A u.1
  let c₂ := mSR P W₁ W₂ k A u.1
  let s : ↥(SR P W₁ W₂ (k + 1) A) := ⟨tD P k A c₁.1, (rC P W₁ k A c₁).2, (mSc P W₁ W₂ k u).symm ▸ (rC P W₂ k A c₂).2⟩
  have hds : sR P W₁ W₂ (k + 1) A s = 0 := Subtype.ext (tCc P k A c₁.1)
  have hhom : s.1 - (rS P hW₁ hW₂ (k + 1) A s).1 = tD P k A (hSC P hW₁ hW₂ k A s).1 := rSC P hW₁ hW₂ k A s hds
  let h := hSC P hW₁ hW₂ k A s
  refine Prod.ext ((rCe _).2 ?_) ((rCe _).2 ?_)
  ·refine ⟨c₁ - ⟨h.1, h.2.1⟩, Subtype.ext ?_⟩
   change tD P k A (c₁.1 - h.1) = (rS P hW₁ hW₂ (k + 1) A s).1
   rw [map_sub, ← hhom]; change s.1 - (s.1 - _) = _; abel
  ·refine ⟨c₂ - ⟨h.1, h.2.2⟩, Subtype.ext ?_⟩
   change tD P k A (c₂.1 - h.1) = (rS P hW₁ hW₂ (k + 1) A s).1
   rw [map_sub, ← mSc P W₁ W₂ k u, ← hhom]
   change s.1 - (s.1 - _) = _; abel
lemma rS5 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁' W₂' : Set X} {W₁ W₂ : Set Y} (hW₁' : IsOpen W₁') (hW₂' : IsOpen W₂') (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (h1 : ∀ x ∈ W₁', F.base x ∈ W₁) (h2 : ∀ x ∈ W₂', F.base x ∈ W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (s : ↥(SR Q W₁ W₂ (k + 1) A)) (hds : sR Q W₁ W₂ (k + 1) A s = 0) (s' : ↥(SR P W₁' W₂' (k + 1) A)) (hs' : s'.1 = F.pullbackCochain (k + 1) A s.1) : ∃ b : ↥(RC P (W₁' ∪ W₂') k A), rC P (W₁' ∪ W₂') k A b = rPC F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) (fun x hx => hx.elim (fun h => Or.inl (h1 x h)) (fun h => Or.inr (h2 x h))) A (k + 1) (rS Q hW₁ hW₂ (k + 1) A s) - rS P hW₁' hW₂' (k + 1) A s' := by
 have hhom := rSC Q hW₁ hW₂ k A s hds
 let hQ := hSC Q hW₁ hW₂ k A s
 let hP : ↥(SR P W₁' W₂' k A) := ⟨F.pullbackCochain k A hQ.1, (rPC F h1 A k ⟨hQ.1, hQ.2.1⟩).2, (rPC F h2 A k ⟨hQ.1, hQ.2.2⟩).2⟩
 let rs := rS Q hW₁ hW₂ (k + 1) A s
 let prs : ↥(SR P W₁' W₂' (k + 1) A) := ⟨F.pullbackCochain (k + 1) A rs.1, fun σ hσ => rs.2 (F.total.comp σ) fun t =>
    Or.inl (by change Q.proj (F.total (σ t)) ∈ W₁; rw [F.proj_comp]; exact h1 _ (hσ t)),
   fun σ hσ => rs.2 (F.total.comp σ) fun t =>
    Or.inr (by change Q.proj (F.total (σ t)) ∈ W₂; rw [F.proj_comp]; exact h2 _ (hσ t))⟩
 have hpeq : rPC F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) (fun x hx => hx.elim (fun h => Or.inl (h1 x h)) (fun h => Or.inr (h2 x h))) A (k + 1) rs = rS P hW₁' hW₂' (k + 1) A prs := (rS2 P hW₁' hW₂' (k + 1) A
   (rPC F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) (fun x hx => hx.elim (fun h => Or.inl (h1 x h)) (fun h => Or.inr (h2 x h))) A (k + 1) rs)).symm
 have hdP : -(sR P W₁' W₂' k A hP) = prs - s' := by
  apply Subtype.ext; ext σ
  have hhσ : s.1.1 (F.total.comp σ) - rs.1.1 (F.total.comp σ) = (tD Q k A hQ.1).1 (F.total.comp σ) := congrFun (congrArg Subtype.val hhom) (F.total.comp σ)
  have hsσ : s'.1.1 σ = s.1.1 (F.total.comp σ) := congrFun (congrArg Subtype.val hs') σ
  change -(tD Q k A hQ.1).1 (F.total.comp σ) = rs.1.1 (F.total.comp σ) - s'.1.1 σ
  rw [hsσ, ← hhσ]; abel
 refine ⟨-rS P hW₁' hW₂' k A hP, ?_⟩
 rw [map_neg, rS0, hpeq, ← map_neg, hdP, map_sub]
lemma rM5 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁' W₂' : Set X} {W₁ W₂ : Set Y} (hW₁' : IsOpen W₁') (hW₂' : IsOpen W₂') (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (h1 : ∀ x ∈ W₁', F.base x ∈ W₁) (h2 : ∀ x ∈ W₂', F.base x ∈ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (γ : RC0 Q (W₁ ∩ W₂) k A) :
  rP F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) (fun x hx => hx.elim (fun h => Or.inl (h1 x h)) (fun h => Or.inr (h2 x h))) (k + 1) A (rMD Q hW₁ hW₂ k A γ) = rMD P hW₁' hW₂' k A
    (rP F (W₁ := W₁' ∩ W₂') (W₂ := W₁ ∩ W₂) (fun x hx => ⟨h1 x hx.1, h2 x hx.2⟩) k A γ) := by
 obtain ⟨u, rfl⟩ := rCs γ
 let c₁ := rPC F h1 A k (mS Q W₁ W₂ k A u.1)
 let c₂ := rPC F h2 A k (mSR Q W₁ W₂ k A u.1)
 have hzu : rC Q (W₁ ∩ W₂) k A u.1 = 0 := u.2
 let u' : ↥(RC1 P (W₁' ∩ W₂') k A) := ⟨rPC F (W₁ := W₁' ∩ W₂') (W₂ := W₁ ∩ W₂) (fun x hx => ⟨h1 x hx.1, h2 x hx.2⟩) A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC Q (W₁ ∩ W₂) (k + 1) A) => q.1.1 (F.total.comp σ)) hzu))⟩
 have hu' : rP F (W₁ := W₁' ∩ W₂') (W₂ := W₁ ∩ W₂) (fun x hx => ⟨h1 x hx.1, h2 x hx.2⟩) k A (rC0 u) = rC0 u' := lR _ _ k u
 have hdiff : c₁.1 - c₂.1 = u'.1.1 := Subtype.ext (funext fun σ =>
   congrFun (congrArg Subtype.val (mSs Q W₁ W₂ k A u.1)) (F.total.comp σ))
 obtain ⟨w', hw', heq⟩ := rM2 P hW₁' hW₂' k u' c₁ c₂ hdiff
 rw [hu', heq]
 let du := mD Q hW₁ hW₂ k A u
 have hzdu : rC Q (W₁ ∪ W₂) (k + 1) A du.1 = 0 := du.2
 let hu12 : ∀ x ∈ W₁' ∪ W₂', F.base x ∈ W₁ ∪ W₂ := fun x hx => hx.elim (fun h => Or.inl (h1 x h)) (fun h => Or.inr (h2 x h))
 let pdu : ↥(RC1 P (W₁' ∪ W₂') (k + 1) A) := ⟨rPC F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) hu12 A (k + 1) du.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC Q (W₁ ∪ W₂) (k + 2) A) => q.1.1 (F.total.comp σ)) hzdu))⟩
 have hpl : rP F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) hu12 (k + 1) A (rMD Q hW₁ hW₂ k A (rC0 u)) = rC0 pdu := lR _ _ (k + 1) du
 rw [hpl]
 have hdu' : tD P k A u'.1.1 = 0 := Subtype.ext (funext fun σ =>
   congrArg (fun q : ↥(RC P (W₁' ∩ W₂') (k + 1) A) => q.1.1 σ) (show rC P (W₁' ∩ W₂') k A u'.1 = 0 from u'.2))
 let s' : ↥(SR P W₁' W₂' (k + 1) A) := ⟨tD P k A c₁.1, (rC P W₁' k A c₁).2, by
   have : tD P k A c₁.1 = tD P k A c₂.1 := sub_eq_zero.1 (by rw [← map_sub, hdiff]; exact hdu')
   rw [this]; exact (rC P W₂' k A c₂).2⟩
 obtain ⟨b, hb⟩ := rS5 F hW₁' hW₂' hW₁ hW₂ h1 h2 k (mSS Q W₁ W₂ k A u) (Subtype.ext (tCc Q k A _)) s' rfl
 have hwb : pdu.1 - w'.1 = rPC F (W₁ := W₁' ∪ W₂') (W₂ := W₁ ∪ W₂) hu12
   A (k + 1) du.1 - rS P hW₁' hW₂' (k + 1) A s' := by
  rw [hw']
 refine sub_eq_zero.1 ?_
 rw [← map_sub, rCe]
 exact ⟨b, hb.trans hwb.symm⟩
lemma rS6 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (k : ℕ) {A : Type*} [AddCommGroup A] (s12 : ↥(SR P W₁ W₂ (k + 1) A)) (hds12 : sR P W₁ W₂ (k + 1) A s12 = 0) :
  let s21 : ↥(SR P W₂ W₁ (k + 1) A) := ⟨-s12.1, AddSubgroup.neg_mem _ s12.2.2, AddSubgroup.neg_mem _ s12.2.1⟩
  ∃ b : ↥(RC P (W₁ ∪ W₂) k A), rC P (W₁ ∪ W₂) k A b = rPC (cmI X P)
     (W₁ := W₁ ∪ W₂) (W₂ := W₂ ∪ W₁) (fun _ h => h.symm) A (k + 1)
     (rS P hW₂ hW₁ (k + 1) A s21) +
    rS P hW₁ hW₂ (k + 1) A s12 := by
 intro s21
 have hds21 : sR P W₂ W₁ (k + 1) A s21 = 0 := Subtype.ext (by
   show tD P (k + 1) A (-s12.1) = 0
   rw [map_neg, show tD P (k + 1) A s12.1 = 0 from congrArg Subtype.val hds12, neg_zero])
 have hh12 := rSC P hW₁ hW₂ k A s12 hds12
 have hh21 := rSC P hW₂ hW₁ k A s21 hds21
 let h1 := hSC P hW₁ hW₂ k A s12
 let h2 := hSC P hW₂ hW₁ k A s21
 let r12 := rS P hW₁ hW₂ (k + 1) A s12
 let r21 := rS P hW₂ hW₁ (k + 1) A s21
 let pr21 := rPC (cmI X P)
  (W₁ := W₁ ∪ W₂) (W₂ := W₂ ∪ W₁) (fun _ h => h.symm) A (k + 1) r21
 let bsum : ↥(RC P (W₁ ∪ W₂) k A) := rS P hW₁ hW₂ k A ⟨h1.1 + h2.1, AddSubgroup.add_mem _ h1.2.1 h2.2.2, AddSubgroup.add_mem _ h1.2.2 h2.2.1⟩
 let sr21 : ↥(SR P W₁ W₂ (k + 1) A) := ⟨pr21.1, fun σ hσ => pr21.2 σ fun t => Or.inl (hσ t), fun σ hσ => pr21.2 σ fun t => Or.inr (hσ t)⟩
 let sr12 : ↥(SR P W₁ W₂ (k + 1) A) := ⟨r12.1, fun σ hσ => r12.2 σ fun t => Or.inl (hσ t), fun σ hσ => r12.2 σ fun t => Or.inr (hσ t)⟩
 have hd : -(sR P W₁ W₂ k A ⟨h1.1 + h2.1, AddSubgroup.add_mem _ h1.2.1 h2.2.2, AddSubgroup.add_mem _ h1.2.2 h2.2.1⟩) = sr21 + sr12 := by
  apply Subtype.ext
  show -tD P k A (h1.1 + h2.1) = r21.1 + r12.1
  rw [map_add, ← hh12, ← hh21]
  show -(s12.1 - r12.1 + (-s12.1 - r21.1)) = r21.1 + r12.1
  abel
 refine ⟨-bsum, ?_⟩
 rw [map_neg, rS0, ← map_neg, hd, map_add, rS2 P hW₁ hW₂ (k + 1) A pr21, rS2 P hW₁ hW₂ (k + 1) A r12]
lemma rM6 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁ W₂ : Set X} {V₁ V₂ : Set Y} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (h12 : ∀ x ∈ W₁, F.base x ∈ V₂) (h21 : ∀ x ∈ W₂, F.base x ∈ V₁) (k : ℕ) (A : Type*) [AddCommGroup A] (γ : RC0 Q (V₁ ∩ V₂) k A) :
  rP F (W₁ := W₁ ∪ W₂) (W₂ := V₁ ∪ V₂) (fun x hx => hx.elim (fun h => Or.inr (h12 x h)) (fun h => Or.inl (h21 x h))) (k + 1) A (rMD Q hV₁ hV₂ k A γ) = -rMD P hW₁ hW₂ k A
    (rP F (W₁ := W₁ ∩ W₂) (W₂ := V₁ ∩ V₂) (fun x hx => ⟨h21 x hx.2, h12 x hx.1⟩) k A γ) := by
 have hpull := rM5 F hW₂ hW₁ hV₁ hV₂ h21 h12 k A γ
 set γ' := rP F (W₁ := W₁ ∩ W₂) (W₂ := V₁ ∩ V₂) (fun x hx => ⟨h21 x hx.2, h12 x hx.1⟩) k A γ
 obtain ⟨u, hu⟩ := rCs γ'
 let uSwap : ↥(RC1 P (W₂ ∩ W₁) k A) := ⟨⟨u.1.1, fun σ (hσ : sI P (W₂ ∩ W₁) σ) => u.1.2 σ fun t => ⟨(hσ t).2, (hσ t).1⟩⟩, Subtype.ext (Subtype.ext (funext fun σ => congrArg (fun q : ↥(RC P (W₁ ∩ W₂) (k + 1) A) => q.1.1 σ) (show rC P (W₁ ∩ W₂) k A u.1 = 0 from u.2)))⟩
 have h1 : rP F (W₁ := W₁ ∪ W₂) (W₂ := V₁ ∪ V₂) (fun x hx => hx.elim (fun h => Or.inr (h12 x h)) (fun h => Or.inl (h21 x h))) (k + 1) A (rMD Q hV₁ hV₂ k A γ) = rM P (show W₁ ∪ W₂ ⊆ W₂ ∪ W₁ from fun _ h => h.symm) (k + 1) A
    (rMD P hW₂ hW₁ k A (rC0 uSwap)) := by
  have huS : rP F (W₁ := W₂ ∩ W₁) (W₂ := V₁ ∩ V₂) (fun x hx => ⟨h21 x hx.1, h12 x hx.2⟩) k A γ = rC0 uSwap := by
   have hsw : rM P (show W₂ ∩ W₁ ⊆ W₁ ∩ W₂ from fun _ h => ⟨h.2, h.1⟩) k A (rC0 u) = rC0 uSwap := lR (rPC (cmI X P)
     (W₁ := W₂ ∩ W₁) (W₂ := W₁ ∩ W₂) (fun _ h => ⟨h.2, h.1⟩) A) (fun _ _ => rfl) k u
   rw [← hsw, hu]; dsimp only [γ', rM]
   exact (rPc F (cmI X P) _ _ k A γ).symm
  rw [← huS, ← hpull]; dsimp only [rM]
  exact (rPc F (cmI X P) _ _ (k + 1) A (rMD Q hV₁ hV₂ k A γ)).symm
 rw [h1, ← hu]
 let c₁ := mS P W₁ W₂ k A u.1
 let c₂ := mSR P W₁ W₂ k A u.1
 have hdiff : (-c₂).1 - (-c₁).1 = uSwap.1.1 := by
  change -c₂.1 - -c₁.1 = u.1.1
  rw [← mSs P W₁ W₂ k A u.1]; abel
 obtain ⟨wS, hwS, heqS⟩ := rM2 P hW₂ hW₁ k uSwap (-c₂) (-c₁) hdiff
 rw [heqS]
 let s12 := mSS P W₁ W₂ k A u
 let s21 : ↥(SR P W₂ W₁ (k + 1) A) := ⟨-s12.1, AddSubgroup.neg_mem _ s12.2.2, AddSubgroup.neg_mem _ s12.2.1⟩
 have hwS_eq : wS.1 = rS P hW₂ hW₁ (k + 1) A s21 := by
  rw [hwS]; refine congrArg (rS P hW₂ hW₁ (k + 1) A) (Subtype.ext ?_)
  show tD P k A (-c₂.1) = -tD P k A c₁.1
  rw [map_neg, ← mSc P W₁ W₂ k u]
 let mwS : ↥(RC1 P (W₁ ∪ W₂) (k + 1) A) := ⟨rPC (cmI X P)
   (W₁ := W₁ ∪ W₂) (W₂ := W₂ ∪ W₁) (fun _ h => h.symm) A (k + 1) wS.1,
   Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC P (W₂ ∪ W₁) (k + 2) A) => q.1.1 σ) (show rC P (W₂ ∪ W₁) (k + 1) A wS.1 = 0 from wS.2)))⟩
 have hmwS : rM P (show W₁ ∪ W₂ ⊆ W₂ ∪ W₁ from fun _ h => h.symm) (k + 1) A (rC0 wS) = rC0 mwS := lR _ (fun _ _ => rfl) (k + 1) wS
 rw [hmwS]
 obtain ⟨b, hb⟩ := rS6 P hW₁ hW₂ k s12 (Subtype.ext (tCc P k A c₁.1))
 have hmw_eq : mwS.1 = rPC (cmI X P)
   (W₁ := W₁ ∪ W₂) (W₂ := W₂ ∪ W₁) (fun _ h => h.symm) A (k + 1)
   (rS P hW₂ hW₁ (k + 1) A s21) := by
  rw [← hwS_eq]
 refine eq_neg_of_add_eq_zero_left ?_
 change rC0 mwS + rC0 (mD P hW₁ hW₂ k A u) = 0
 rw [← map_add, rCe]
 exact ⟨b, hb.trans (by rw [← hmw_eq]; rfl)⟩
lemma rP0 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {F G : CM P Q} (hFG : ∀ e : P.Total, F.total e = G.total e) {W₁ : Set X} {W₂ : Set Y} (hF : ∀ x ∈ W₁, F.base x ∈ W₂) (hG : ∀ x ∈ W₁, G.base x ∈ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 Q W₂ k A) :
  rP F (W₁ := W₁) (W₂ := W₂) hF k A α = rP G (W₁ := W₁) (W₂ := W₂) hG k A α := by
 obtain ⟨u, rfl⟩ := rCs α
 have hzu : rC Q W₂ k A u.1 = 0 := u.2
 let uF : ↥(RC1 P W₁ k A) := ⟨rPC F (W₁ := W₁) (W₂ := W₂) hF A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC Q W₂ (k + 1) A) => q.1.1 (F.total.comp σ)) hzu))⟩
 let uG : ↥(RC1 P W₁ k A) := ⟨rPC G (W₁ := W₁) (W₂ := W₂) hG A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC Q W₂ (k + 1) A) => q.1.1 (G.total.comp σ)) hzu))⟩
 have h1 : rP F (W₁ := W₁) (W₂ := W₂) hF k A (rC0 u) = rC0 uF := lR _ (fun _ _ => rfl) k u
 have h2 : rP G (W₁ := W₁) (W₂ := W₂) hG k A (rC0 u) = rC0 uG := lR _ (fun _ _ => rfl) k u
 have heq : uF = uG := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ =>
  congrArg u.1.1.1 (ContinuousMap.ext fun t => hFG (σ t)))))
 exact h1.trans ((congrArg rC0 heq).trans h2.symm)
lemma rM4 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (γ : RC0 P (W₁ ∩ W₂) k A) : rCM P (W₁ ∪ W₂) φ (k + 1) (rMD P hW₁ hW₂ k A γ) = rMD P hW₁ hW₂ k B (rCM P (W₁ ∩ W₂) φ k γ) := by
 classical
 obtain ⟨u, rfl⟩ := rCs γ
 let du := mD P hW₁ hW₂ k A u
 let cdu : ↥(RC1 P (W₁ ∪ W₂) (k + 1) B) := ⟨rCC P (W₁ ∪ W₂) φ (k + 1) du.1, by
   have hz : rC P (W₁ ∪ W₂) (k + 1) A du.1 = 0 := du.2
   ext σ; show (∑ i : Fin (k + 3), (-1 : ℤ) ^ i.1 • φ (du.1.1.1 (σ.comp (xF i)))) = 0
   have h0 : (∑ i : Fin (k + 3), (-1 : ℤ) ^ i.1 • du.1.1.1 (σ.comp (xF i))) = 0 := congrArg (fun q : ↥(RC P (W₁ ∪ W₂) (k + 2) A) => q.1.1 σ) hz
   have hms : φ (∑ i : Fin (k + 3), (-1 : ℤ) ^ i.1 • du.1.1.1 (σ.comp (xF i))) = ∑ i : Fin (k + 3), (-1 : ℤ) ^ i.1 • φ (du.1.1.1 (σ.comp (xF i))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_zsmul φ _ _
   rw [← hms, h0, map_zero]⟩
 let cu : ↥(RC1 P (W₁ ∩ W₂) k B) := ⟨rCC P (W₁ ∩ W₂) φ k u.1, by
   have hz : rC P (W₁ ∩ W₂) k A u.1 = 0 := u.2
   ext σ; show (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • φ (u.1.1.1 (σ.comp (xF i)))) = 0
   have h0 : (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • u.1.1.1 (σ.comp (xF i))) = 0 := congrArg (fun q : ↥(RC P (W₁ ∩ W₂) (k + 1) A) => q.1.1 σ) hz
   have hms : φ (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • u.1.1.1 (σ.comp (xF i))) = ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • φ (u.1.1.1 (σ.comp (xF i))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_zsmul φ _ _
   rw [← hms, h0, map_zero]⟩
 have hl : rCM P (W₁ ∪ W₂) φ (k + 1) (rMD P hW₁ hW₂ k A (rC0 u)) = rC0 cdu := lR _ _ (k + 1) du
 have hr : rCM P (W₁ ∩ W₂) φ k (rC0 u) = rC0 cu := lR _ _ k u
 rw [hl, hr]
 change rC0 cdu = rC0 (mD P hW₁ hW₂ k B cu)
 refine congrArg rC0 ?_
 apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext σ
 change φ (eS _ (rS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1))) = eS _ (rS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1))
 rw [← eS9]
 refine congrArg (fun g => eS g (rS1 P hW₁ hW₂ (k + 1) (Finsupp.single σ 1))) (funext fun τ => ?_)
 change φ (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • (if sI P W₁ (τ.comp (xF i)) then 0 else u.1.1.1 (τ.comp (xF i)))) = ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • (if sI P W₁ (τ.comp (xF i)) then 0 else φ (u.1.1.1 (τ.comp (xF i))))
 rw [map_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_zsmul]; congr 1
 split_ifs <;> [exact map_zero φ; rfl]
abbrev Euc (d : ℕ) : Type := EucS d
def eP0 (d : ℕ) : Set (Euc d) := { x | x ≠ 0 }
abbrev tC (X : Type) [TopologicalSpace X] : DC X where
 Total := X × Bool
 topTotal := instTopologicalSpaceProd
 proj := ⟨Prod.fst, cF1⟩
 inv := ⟨fun p => (p.1, !p.2), cF1.prodMk ((continuous_of_discreteTopology : Continuous fun b : Bool => !b).comp cS2)⟩
 proj_inv _ := rfl
 inv_inv p := Prod.ext rfl (Bool.not_not p.2)
def tM {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (fl : Bool) : CM (tC X) (tC Y) where
 base := f
 total := ⟨fun p => (f p.1, xor fl p.2), (f.continuous.comp cF1).prodMk ((continuous_of_discreteTopology : Continuous fun b : Bool => xor fl b).comp cS2)⟩
 proj_comp _ := rfl
 inv_comp p := Prod.ext rfl (by show xor fl (!p.2) = !(xor fl p.2); cases fl <;> cases p.2 <;> rfl)
lemma rP2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} (F : CM P Q) {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, F.base x ∈ W₂) (hall : ∀ x : X, F.base x ∈ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 Q W₂ k A) :
  rP F (W₁ := W₁) (W₂ := W₂) hW k A α = 0 := by
 obtain ⟨u, rfl⟩ := rCs α
 have hzu : rC Q W₂ k A u.1 = 0 := u.2
 let pu : ↥(RC1 P W₁ k A) := ⟨rPC F (W₁ := W₁) (W₂ := W₂) hW A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC Q W₂ (k + 1) A) => q.1.1 (F.total.comp σ)) hzu))⟩
 have h0 : pu = 0 := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ =>
  u.1.2 (F.total.comp σ) fun t => by
   change Q.proj (F.total (σ t)) ∈ W₂; rw [F.proj_comp]; exact hall _)))
 exact (lR _ (fun _ _ => rfl) k u).trans ((congrArg rC0 h0).trans (map_zero rC0))
lemma rPt {X : Type} [TopologicalSpace X] (W : Set X) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 (tC X) W k A) :
  rP (tM (ContinuousMap.id X) false) (W₁ := W) (W₂ := W) (fun _ h => h) k A α = α :=
 (rP0 (F := tM (ContinuousMap.id X) false)
  (G := cmI X (tC X))
  (fun p => Prod.ext rfl (by show xor false (Prod.snd p) = Prod.snd p; cases (Prod.snd p) <;> rfl))
  (fun _ h => h) (fun _ h => h) k A α).trans (rPi (tC X) W k A α)
lemma rP3 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X)) (hfg : ∀ x, g (f x) = x) {W₁ : Set X} {W₂ : Set Y} (hf : ∀ x ∈ W₁, f x ∈ W₂) (hg : ∀ y ∈ W₂, g y ∈ W₁) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 (tC X) W₁ k A) :
  rP (tM f false) (W₁ := W₁) (W₂ := W₂) hf k A
   (rP (tM g false) (W₁ := W₂) (W₂ := W₁) hg k A α) = α :=
 (rPc (tM g false) (tM f false) hf hg k A α).trans
  ((rP0 (F := cmC (tM g false) (tM f false))
   (G := cmI X (tC X))
   (fun p => Prod.ext (hfg (Prod.fst p)) (by show xor false (xor false (Prod.snd p)) = Prod.snd p; cases (Prod.snd p) <;> rfl))
   (fun x hx => hg _ (hf x hx)) (fun _ h => h) k A α).trans (rPi (tC X) W₁ k A α))
lemma rP4 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, f x ∈ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 (tC Y) W₂ k A) :
  rP (tM f true) (W₁ := W₁) (W₂ := W₂) hW k A α = -rP (tM f false) (W₁ := W₁) (W₂ := W₂) hW k A α := by
 obtain ⟨u, rfl⟩ := rCs α
 refine eq_neg_of_add_eq_zero_left ?_
 have hco : ∀ σ : C(SD k, X × Bool), u.1.1.1 ((tM f true).total.comp σ) = -u.1.1.1 ((tM f false).total.comp σ) := by
  intro σ
  have heq : (tM f true).total.comp σ = (tC Y).inv.comp ((tM f false).total.comp σ) := by
   ext t : 1; refine Prod.ext rfl ?_; show xor true (σ t).2 = !(xor false (σ t).2); cases (σ t).2 <;> rfl
  rw [heq, u.1.1.2]
 have hzu : rC (tC Y) W₂ k A u.1 = 0 := u.2
 let ut : ↥(RC1 (tC X) W₁ k A) := ⟨rPC (tM f true) (W₁ := W₁) (W₂ := W₂) hW A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC _ W₂ (k + 1) A) => q.1.1 ((tM f true).total.comp σ)) hzu))⟩
 let uf : ↥(RC1 (tC X) W₁ k A) := ⟨rPC (tM f false) (W₁ := W₁) (W₂ := W₂) hW A k u.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg (fun q : ↥(RC _ W₂ (k + 1) A) => q.1.1 ((tM f false).total.comp σ)) hzu))⟩
 have ht : rP (tM f true) (W₁ := W₁) (W₂ := W₂) hW k A (rC0 u) = rC0 ut := lR _ (fun _ _ => rfl) k u
 have hf : rP (tM f false) (W₁ := W₁) (W₂ := W₂) hW k A (rC0 u) = rC0 uf := lR _ (fun _ _ => rfl) k u
 have hsum : ut + uf = 0 := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ => by
  show ut.1.1.1 σ + uf.1.1.1 σ = 0
  rw [show ut.1.1.1 σ = -uf.1.1.1 σ from hco σ, neg_add_cancel])))
 exact (congrArg₂ (· + ·) ht hf).trans ((map_add rC0 ut uf).symm.trans ((congrArg rC0 hsum).trans (map_zero rC0)))
def tH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} (H : C(X × Set.Icc (0 : ℝ) 1, Y)) (h0 : ∀ x, H (x, ⟨0, by norm_num⟩) = f₀ x)
  (h1 : ∀ x, H (x, ⟨1, by norm_num⟩) = f₁ x)
  {W₁ : Set X} {W₂ : Set Y} (hW : ∀ x ∈ W₁, ∀ s, H (x, s) ∈ W₂) :
  RCH (tM f₀ false) (tM f₁ false) W₁ W₂ where
 baseH := H
 totalH := ⟨fun q => (H (q.1.1, q.2), q.1.2), (H.continuous.comp ((cF1.comp cF1).prodMk cS2)).prodMk (cS2.comp cF1)⟩
 proj_comp _ _ := rfl
 inv_comp _ _ := rfl
 at_zero e := Prod.ext (h0 e.1) (Bool.false_xor e.2).symm
 at_one e := Prod.ext (h1 e.1) (Bool.false_xor e.2).symm
 map_rel := hW
lemma rC1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E} {w₀ : E} (hw₀ : w₀ ∈ W) (hstar : ∀ x ∈ W, ∀ s : Set.Icc (0 : ℝ) 1, (1 - s.1) • w₀ + s.1 • x ∈ W)
  (k : ℕ) {A : Type*} [AddCommGroup A] (α : RC0 (tC E) W k A) : α = 0 := by
 let H : C(E × Set.Icc (0 : ℝ) 1, E) := ⟨fun z => (1 - z.2.1) • w₀ + z.2.1 • z.1, ((cCt.sub (csv.comp cS2)).smul cCt).add ((csv.comp cS2).smul cF1)⟩
 let f₀ : C(E, E) := ContinuousMap.const E w₀
 let f₁ : C(E, E) := ContinuousMap.id E
 have hpull := rPe (F₀ := tM f₀ false) (F₁ := tM f₁ false)
  (W₁ := W) (W₂ := W) (fun _ _ => hw₀) (fun _ h => h)
  (tH H (fun x => by show (1 - (0 : ℝ)) • w₀ + (0 : ℝ) • x = w₀; simp)
   (fun x => by show (1 - (1 : ℝ)) • w₀ + (1 : ℝ) • x = x; simp) hstar) k A
 have hid : rP (tM f₁ false) (W₁ := W) (W₂ := W) (fun _ h => h) k A α = α := rPt W k A α
 rw [← hid, DFunLike.congr_fun hpull α]
 exact rP2 (tM f₀ false) (fun _ _ => hw₀) (fun _ => hw₀) k A α
def e10 (A : Type*) [AddCommGroup A] : A →+ ↥(RC1 (tC (Euc 1)) ∅ 0 A) where
 toFun a := ⟨⟨⟨fun σ => if (σ (sV 0)).2 then -a else a, fun σ => by
    show (if !(σ (sV 0)).2 then -a else a) = -(if (σ (sV 0)).2 then -a else a)
    cases (σ (sV 0)).2 <;> simp⟩,
   fun _ h => False.elim (h (sV 0))⟩,
   Subtype.ext (Subtype.ext (funext fun γ => by
    have : PreconnectedSpace (SD 1) := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    have hconst : IsPreconnected (Set.range (Prod.snd ∘ ⇑γ)) := by
     rw [← Set.image_univ]
     exact isPreconnected_univ.image _ (cS2.comp γ.continuous).continuousOn
    have hb : (γ (sV 1)).2 = (γ (sV 0)).2 := hconst.subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩
    show (∑ i : Fin 2, (-1 : ℤ) ^ i.1 • (if (γ (xF i (sV 0))).2 then -a else a)) = 0
    rw [Fin.sum_univ_two, sF0, sF0]
    have s0 : (0 : Fin 2).succAbove 0 = 1 := rfl
    have s1 : (1 : Fin 2).succAbove 0 = 0 := rfl
    rw [s0, s1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, hb, add_neg_cancel]))⟩
 map_zero' := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ => by
  show (if (σ (sV 0)).2 then -(0 : A) else 0) = 0
  cases (σ (sV 0)).2 <;> simp)))
 map_add' a b := Subtype.ext (Subtype.ext (Subtype.ext (funext fun σ => by
  show (if (σ (sV 0)).2 then -(a + b) else a + b) = (if (σ (sV 0)).2 then -a else a) + (if (σ (sV 0)).2 then -b else b)
  cases (σ (sV 0)).2 <;> [rfl; exact neg_add a b])))
def e1Z (A : Type*) [AddCommGroup A] : A →+ RC0 (tC (Euc 1)) ∅ 0 A := rC0.comp (e10 A)
lemma e11 (A : Type*) [AddCommGroup A] :
  Function.Bijective (e1Z A) := by
 let ptσ : C(SD 0, Euc 1 × Bool) := ContinuousMap.const _ (0, false)
 have hleft : ∀ a : A, (if (ptσ (sV 0)).2 then -a else a) = a := fun _ => rfl
 have hinj : Function.Injective (e1Z A) := by
  intro a b hab
  have h0 : e1Z A (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hcb := (rCe _).1 h0
  have hev := congrFun (congrArg Subtype.val (congrArg Subtype.val (AddSubgroup.mem_bot.1 hcb))) ptσ
  exact sub_eq_zero.1 hev
 have hsurj : Function.Surjective (e1Z A) := by
  intro α
  let f₀ : C(Euc 1, Euc 1) := ContinuousMap.const _ 0
  let f₁ : C(Euc 1, Euc 1) := ContinuousMap.id _
  let H : C(Euc 1 × Set.Icc (0 : ℝ) 1, Euc 1) := ⟨fun z => z.2.1 • z.1, (csv.comp cS2).smul cF1⟩
  have hpull := rPe (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) (fun _ h => h)
   (tH (f₀ := f₀) (f₁ := f₁) H (fun x => by dsimp only [H, f₀]; simp)
    (fun x => by dsimp only [H, f₁]; simp) (fun _ h => h.elim)) 0 A
  obtain ⟨u, rfl⟩ := rCs α
  have hid : rP (tM f₁ false) (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) 0 A (rC0 u) = rC0 u := rPt ∅ 0 A (rC0 u)
  have h0eq : rP (tM f₀ false) (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) 0 A (rC0 u) = rC0 u := (DFunLike.congr_fun hpull (rC0 u)).symm.trans hid
  refine ⟨u.1.1.1 ptσ, ?_⟩
  rw [← h0eq]
  refine ((lR _ (fun _ _ => rfl) 0 u).trans (congrArg rC0 ?_)).symm
  symm; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext σ
  have : PreconnectedSpace (SD 0) := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 1)).isPreconnected
  have hconst : ∀ t : SD 0, (σ t).2 = (σ (sV 0)).2 := fun t =>
   (isPreconnected_univ.image (Prod.snd ∘ σ) (cS2.comp σ.continuous).continuousOn).subsingleton ⟨t, trivial, rfl⟩ ⟨sV 0, trivial, rfl⟩
  change (if (σ (sV 0)).2 then -u.1.1.1 ptσ else u.1.1.1 ptσ) = u.1.1.1 ((tM f₀ false).total.comp σ)
  cases hb : (σ (sV 0)).2
  ·have heq : (tM f₀ false).total.comp σ = ptσ := ContinuousMap.ext fun t => Prod.ext rfl (by simp [tM, hconst t, hb, ptσ])
   rw [heq]; exact if_neg Bool.false_ne_true
  ·have heq : (tM f₀ false).total.comp σ = (tC (Euc 1)).inv.comp ptσ := ContinuousMap.ext fun t => Prod.ext rfl (by simp [tM, hconst t, hb, ptσ, tC])
   rw [heq, if_pos rfl, u.1.1.2]
 exact ⟨hinj, hsurj⟩
lemma e1E (m : ℕ) {A : Type*} [AddCommGroup A]
  (α : RC0 (tC (Euc 1)) ∅ (m + 1) A) : α = 0 := by
 let f₀ : C(Euc 1, Euc 1) := ContinuousMap.const _ 0
 let f₁ : C(Euc 1, Euc 1) := ContinuousMap.id _
 let H : C(Euc 1 × Set.Icc (0 : ℝ) 1, Euc 1) := ⟨fun z => z.2.1 • z.1, (csv.comp cS2).smul cF1⟩
 have hpull := rPe (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) (fun _ h => h)
  (tH (f₀ := f₀) (f₁ := f₁) H (fun x => by dsimp only [H, f₀]; simp)
   (fun x => by dsimp only [H, f₁]; simp) (fun _ h => h.elim)) (m + 1) A
 have hid : rP (tM f₁ false) (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) (m + 1) A α = α := rPt ∅ (m + 1) A α
 rw [← hid, hpull]
 obtain ⟨u, rfl⟩ := rCs α
 have hmk := lR (rPC (tM f₀ false) (W₁ := (∅ : Set (Euc 1))) (W₂ := ∅) (fun _ h => h) A) (fun _ _ => rfl) (m + 1) u
 refine hmk.trans ((rCe _).2 ?_)
 let pt (r : ℕ) : C(SD r, Euc 1 × Bool) := ContinuousMap.const _ (0, false)
 let a : A := u.1.1.1 (pt (m + 1))
 have hval : ∀ σ : C(SD (m + 1), Euc 1 × Bool), u.1.1.1 ((tM f₀ false).total.comp σ) = if (σ (sV 0)).2 then -a else a := fun σ => by
  have : PreconnectedSpace (SD (m + 1)) := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (m + 2))).isPreconnected
  have hconst : ∀ t, (σ t).2 = (σ (sV 0)).2 := fun t =>
   (isPreconnected_univ.image (Prod.snd ∘ σ) (cS2.comp σ.continuous).continuousOn).subsingleton ⟨t, trivial, rfl⟩ ⟨sV 0, trivial, rfl⟩
  cases hb : (σ (sV 0)).2
  ·rw [if_neg Bool.false_ne_true]; refine congrArg u.1.1.1 (ContinuousMap.ext fun t => Prod.ext rfl (by show xor false (σ t).2 = false; rw [hconst t, hb]; rfl))
  ·have hpt : (tM f₀ false).total.comp σ = (tC (Euc 1)).inv.comp (pt (m + 1)) := ContinuousMap.ext fun t => Prod.ext rfl (by simp [tM, hconst t, hb, pt, tC])
   rw [hpt, u.1.1.2, if_pos rfl]
 have halt_sum : ∀ r : ℕ, (∑ i : Fin (r + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even r then 1 else 0 := fun r => by
  induction r with
  | zero => simp
  | succ r ih =>
   rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [ih]
   have hlast : (Fin.last (r + 1)).1 = r + 1 := Fin.val_last (r + 1)
   rw [hlast]
   by_cases hr : Even r
   ·obtain ⟨q, rfl⟩ := hr
    have hnr : ¬ Even (q + q + 1) := fun ⟨p, hp⟩ => by omega
    have hodd : (-1 : ℤ) ^ (q + q + 1) = -1 := Odd.neg_one_pow ⟨q, by omega⟩
    rw [if_pos ⟨q, rfl⟩, if_neg hnr, hodd, add_neg_cancel]
   ·have hr' : Even (r + 1) := by rcases Nat.even_or_odd r with h | ⟨q, rfl⟩; exact (hr h).elim; exact ⟨q + 1, by omega⟩
    rw [if_neg hr, if_pos hr', hr'.neg_one_pow, zero_add]
 by_cases hm : Even m
 ·
  have ha0 : a = 0 := by
   have hcoc := congrArg (fun q : ↥(RC (tC (Euc 1)) ∅ (m + 2) A) => q.1.1 (pt (m + 2))) (show rC _ ∅ (m + 1) A u.1 = 0 from u.2)
   change (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • a) = 0 at hcoc
   rw [← Finset.sum_smul, halt_sum (m + 2), if_pos (hm.add even_two), one_smul] at hcoc
   exact hcoc
  refine ⟨0, (map_zero (rC (tC (Euc 1)) ∅ m A)).trans ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext σ
  show (0 : A) = u.1.1.1 ((tM f₀ false).total.comp σ)
  rw [hval σ, ha0]; split_ifs <;> simp
 ·
  have hm1 : Even (m + 1) := by rcases Nat.even_or_odd m with h | ⟨q, rfl⟩; exact (hm h).elim; exact ⟨q + 1, by omega⟩
  let b : ↥(RC (tC (Euc 1)) ∅ m A) := ⟨⟨fun τ => if (τ (sV 0)).2 then -a else a, fun τ => by show (if !(τ (sV 0)).2 then -a else a) = -(if (τ (sV 0)).2 then -a else a); cases (τ (sV 0)).2 <;> simp⟩,
    fun _ h => False.elim (h (sV 0))⟩
  refine ⟨b, ?_⟩
  ext σ
  have : PreconnectedSpace (SD (m + 1)) := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (m + 2))).isPreconnected
  have hconst : ∀ t, (σ t).2 = (σ (sV 0)).2 := fun t =>
   (isPreconnected_univ.image (Prod.snd ∘ σ) (cS2.comp σ.continuous).continuousOn).subsingleton ⟨t, trivial, rfl⟩ ⟨sV 0, trivial, rfl⟩
  change (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (if (σ (xF i (sV 0))).2 then -a else a)) = u.1.1.1 ((tM f₀ false).total.comp σ)
  simp_rw [hconst (xF _ (sV 0)), ← Finset.sum_smul, halt_sum (m + 1), if_pos hm1, one_smul, hval σ]
lemma ePd {d : ℕ} (hd : 1 ≤ d) {A : Type*} [AddCommGroup A]
  (α : RC0 (tC (Euc d)) (eP0 d) 0 A) : α = 0 := by
 obtain ⟨u, rfl⟩ := rCs α
 have hu0 : u = 0 := by
  ext σ
  let p1 : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hp1 : p1 ≠ 0 := fun h => by
   have := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩; simp [p1] at this
  let b := (σ (sV 0)).2
  let γ : C(SD 1, Euc d × Bool) := ⟨fun t => (t 0 • p1 + t 1 • (σ (sV 0)).1, b), (((continuous_apply 0).comp csv).smul cCt |>.add (((continuous_apply 1).comp csv).smul cCt)).prodMk cCt⟩
  have hcoc := congrFun (congrArg Subtype.val (congrArg Subtype.val u.2)) γ
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • u.1.1.1 (γ.comp (xF i))) = 0 at hcoc
  have h0 : γ.comp (xF 0) = σ := by
   ext t : 1
   have ht : t = sV 0 := by ext j; fin_cases j; have h1 := t.2.2; have h2 := (sV (0 : Fin 1)).2.2; simp at h1 h2; exact h1.trans h2.symm
   have hf : xF (0 : Fin 2) (sV 0) = sV 1 := by
    rw [sF0]; rfl
   rw [ht]; change γ (xF 0 (sV 0)) = σ (sV 0)
   rw [hf]; simp [γ, sVv, b]
  have h1 : sI (tC (Euc d)) (eP0 d) (γ.comp (xF 1)) := by
   intro t
   have ht : t = sV 0 := by ext j; fin_cases j; have h1 := t.2.2; have h2 := (sV (0 : Fin 1)).2.2; simp at h1 h2; exact h1.trans h2.symm
   have hf : xF (1 : Fin 2) (sV 0) = sV 0 := by
    rw [sF0]; rfl
   change (γ (xF 1 t)).1 ≠ 0
   rw [ht, hf]; simpa [γ, sVv] using hp1
  rw [Fin.sum_univ_two, h0, u.1.2 _ h1] at hcoc
  simpa using hcoc
 rw [hu0, map_zero]
def wHP (d : ℕ) : Set (Euc (d + 1)) :=
 {x | 0 < x.ofLp 0 ∨ ∃ i : Fin d, x.ofLp i.succ ≠ 0 }
def wH (d : ℕ) : Set (Euc (d + 1)) :=
 {x | x.ofLp 0 < 0 ∨ ∃ i : Fin d, x.ofLp i.succ ≠ 0 }
lemma iOw (d : ℕ) : IsOpen (wHP d) := by
 have heq : wHP d = { x : Euc (d + 1) | 0 < x.ofLp 0 } ∪
   ⋃ i : Fin d, { x : Euc (d + 1) | x.ofLp i.succ ≠ 0 } := by
  ext x; simp [wHP]
 rw [heq]
 exact (isOpen_lt cCt (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) 0)).union (isOpen_iUnion fun i : Fin d =>
   isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i.succ) cCt)
lemma iO (d : ℕ) : IsOpen (wH d) := by
 have heq : wH d = { x : Euc (d + 1) | x.ofLp 0 < 0 } ∪
   ⋃ i : Fin d, { x : Euc (d + 1) | x.ofLp i.succ ≠ 0 } := by
  ext x; simp [wH]
 rw [heq]
 exact (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) 0) cCt).union (isOpen_iUnion fun i : Fin d =>
   isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i.succ) cCt)
lemma wHu (d : ℕ) : wHP d ∪ wH d = eP0 (d + 1) := by
 ext x; simp only [Set.mem_union, wHP, wH, Set.mem_ofPred_eq, eP0]
 constructor
 ·rintro ((h | ⟨i, h⟩) | (h | ⟨i, h⟩)) <;> intro hx <;> simp [hx] at h
 ·intro hne
  by_cases h0 : x.ofLp 0 = 0
  ·have hex : ∃ i : Fin d, x.ofLp i.succ ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    apply WithLp.ofLp_injective 2; ext j
    cases j using Fin.cases with | zero => exact h0 | succ i => exact hall i
   exact Or.inl (Or.inr hex)
  ·rcases lt_or_gt_of_ne h0 with hn | hp
   ·exact Or.inr (Or.inl hn)
   ·exact Or.inl (Or.inl hp)
lemma wH1 (d : ℕ) :
  let e0 : Euc (d + 1) := EuclideanSpace.single 0 1
  e0 ∈ wHP d ∧ ∀ x ∈ wHP d, ∀ s : Set.Icc (0 : ℝ) 1, (1 - s.1) • e0 + s.1 • x ∈ wHP d := by
 intro e0
 refine ⟨Or.inl (by simp [e0]), fun x hx s => ?_⟩
 by_cases hs0 : s.1 = 0
 ·left; simp [hs0, e0]
 ·have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  rcases hx with hx0 | ⟨i, hi⟩
  ·left
   change 0 < (1 - s.1) * e0.ofLp 0 + s.1 * x.ofLp 0
   have he0 : e0.ofLp 0 = 1 := by simp [e0]
   rw [he0]; nlinarith [s.2.2]
  ·right; refine ⟨i, ?_⟩
   change (1 - s.1) * e0.ofLp i.succ + s.1 * x.ofLp i.succ ≠ 0
   have he : e0.ofLp i.succ = 0 := by simp [e0]
   rw [he, mul_zero, zero_add]; exact mul_ne_zero hs0 hi
lemma wHM (d : ℕ) :
  let e0 : Euc (d + 1) := -EuclideanSpace.single 0 1
  e0 ∈ wH d ∧ ∀ x ∈ wH d, ∀ s : Set.Icc (0 : ℝ) 1, (1 - s.1) • e0 + s.1 • x ∈ wH d := by
 intro e0
 refine ⟨Or.inl (by simp [e0]), fun x hx s => ?_⟩
 by_cases hs0 : s.1 = 0
 ·left; simp [hs0, e0]
 ·have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  rcases hx with hx0 | ⟨i, hi⟩
  ·left
   change (1 - s.1) * e0.ofLp 0 + s.1 * x.ofLp 0 < 0
   have he0 : e0.ofLp 0 = -1 := by simp [e0]
   rw [he0]; nlinarith [s.2.2]
  ·right; refine ⟨i, ?_⟩
   change (1 - s.1) * e0.ofLp i.succ + s.1 * x.ofLp i.succ ≠ 0
   have he : e0.ofLp i.succ = 0 := by simp [e0]
   rw [he, mul_zero, zero_add]; exact mul_ne_zero hs0 hi
lemma rM0 (d k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective
   (rMD (tC (Euc (d + 1))) (iOw d) (iO d) k A) := by
 have hP0 : ∀ r (x : RC0 (tC (Euc (d + 1))) (wHP d) r A), x = 0 := fun r => rC1 (wH1 d).1 (wH1 d).2 r
 have hM0 : ∀ r (x : RC0 (tC (Euc (d + 1))) (wH d) r A), x = 0 := fun r => rC1 (wHM d).1 (wHM d).2 r
 refine ⟨?_, fun α => ?_⟩
 ·rw [injective_iff_map_eq_zero]
  intro γ hγ
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (rM3 _ (iOw d) (iO d) k γ).1 hγ
  rw [hP0 k b₁, hM0 k b₂]; exact map_zero _
 ·refine (rM7 _ (iOw d) (iO d) k α).1 ?_
  exact Prod.ext (hP0 (k + 1) _) (hM0 (k + 1) _)
def eT (d : ℕ) : C(Euc (d + 1), Euc d) where
 toFun x := WithLp.toLp 2 fun i : Fin d => x.ofLp i.succ
 continuous_toFun := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph).symm.continuous.comp (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous)
def eTI (d : ℕ) : C(Euc d, Euc (d + 1)) where
 toFun y := WithLp.toLp 2 (Fin.cases (0 : ℝ) y.ofLp)
 continuous_toFun := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (d + 1) => ℝ).toHomeomorph).symm.continuous.comp (continuous_pi fun j => Fin.cases cCt (fun i => (EuclideanSpace.proj i).continuous) j)
lemma wHi (d : ℕ) (x : Euc (d + 1)) :
  x ∈ wHP d ∩ wH d ↔ eT d x ∈ eP0 d := by
 simp only [Set.mem_inter_iff, wHP, wH, Set.mem_ofPred_eq, eP0]
 constructor
 ·rintro ⟨h1, h2⟩ hz
  have hall : ∀ i : Fin d, x.ofLp i.succ = 0 := fun i =>
   congrFun (congrArg WithLp.ofLp hz) i
  rcases h1 with hp | ⟨i, hi⟩
  ·rcases h2 with hn | ⟨i, hi⟩
   ·linarith
   ·exact hi (hall i)
  ·exact hi (hall i)
 ·intro hne
  have hex : ∃ i : Fin d, x.ofLp i.succ ≠ 0 := by
   by_contra hall; push Not at hall; apply hne
   apply WithLp.ofLp_injective 2; ext i; exact hall i
  exact ⟨Or.inr hex, Or.inr hex⟩
lemma eTP (d k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective (rP (tM (eT d) false)
    (W₁ := wHP d ∩ wH d) (W₂ := eP0 d)
    (fun x hx => (wHi d x).1 hx) k A) := by
 have hinc : ∀ y ∈ eP0 d, eTI d y ∈ wHP d ∩ wH d := fun y hy =>
  (wHi d _).2 (by
   have : eT d (eTI d y) = y := by apply WithLp.ofLp_injective 2; ext i; rfl
   rwa [this])
 let fwd := rP (tM (eT d) false) (W₁ := wHP d ∩ wH d) (W₂ := eP0 d) (fun x hx => (wHi d x).1 hx) k A
 let bwd := rP (tM (eTI d) false) (W₁ := eP0 d)
  (W₂ := wHP d ∩ wH d) hinc k A
 have hleft : ∀ α, bwd (fwd α) = α := fun α => by
  refine (rPc (tM (eT d) false) (tM (eTI d) false) _ _ k A α).trans ?_
  exact (rP0 (F := cmC (tM (eT d) false) (tM (eTI d) false))
   (G := cmI _ (tC (Euc d)))
   (fun p => Prod.ext (WithLp.ofLp_injective 2 rfl) (by show xor false (xor false (Prod.snd p)) = Prod.snd p; cases (Prod.snd p) <;> rfl))
   _ (fun _ h => h) k A α).trans (rPi _ _ k A α)
 have hright : ∀ β, fwd (bwd β) = β := fun β => by
  refine (rPc (tM (eTI d) false) (tM (eT d) false) _ _ k A β).trans ?_
  let g₀ : C(Euc (d + 1), Euc (d + 1)) := (eTI d).comp (eT d)
  let g₁ : C(Euc (d + 1), Euc (d + 1)) := ContinuousMap.id _
  let H : C(Euc (d + 1) × Set.Icc (0 : ℝ) 1, Euc (d + 1)) := ⟨fun z => (1 - z.2.1) • g₀ z.1 + z.2.1 • z.1, ((cCt.sub (csv.comp cS2)).smul (g₀.continuous.comp cF1)).add ((csv.comp cS2).smul cF1)⟩
  have hHrel : ∀ x ∈ wHP d ∩ wH d, ∀ s, H (x, s) ∈ wHP d ∩ wH d := by
   intro x hx s
   rw [wHi] at hx ⊢
   have : eT d (H (x, s)) = eT d x := by
    apply WithLp.ofLp_injective 2; ext i
    change (1 - s.1) * x.ofLp i.succ + s.1 * x.ofLp i.succ = x.ofLp i.succ; ring
   rwa [this]
  have hh0 : ∀ x, H (x, ⟨0, by norm_num⟩) = g₀ x := fun x => by
   show (1 - (0 : ℝ)) • g₀ x + (0 : ℝ) • x = g₀ x; simp
  have hh1 : ∀ x, H (x, ⟨1, by norm_num⟩) = g₁ x := fun x => by
   show (1 - (1 : ℝ)) • g₀ x + (1 : ℝ) • x = x; simp
  have hpull := rPe (F₀ := tM g₀ false) (F₁ := tM g₁ false)
   (W₁ := wHP d ∩ wH d) (W₂ := wHP d ∩ wH d)
   (fun x hx => hh0 x ▸ hHrel x hx ⟨0, by norm_num⟩) (fun _ h => h)
   (tH (f₀ := g₀) (f₁ := g₁) H hh0 hh1 hHrel) k A
  refine (rP0 (F := cmC (tM (eTI d) false) (tM (eT d) false))
   (G := tM g₀ false)
   (fun p => Prod.ext rfl (by show xor false (xor false (Prod.snd p)) = xor false (Prod.snd p); cases (Prod.snd p) <;> rfl))
   _ (fun x hx => hh0 x ▸ hHrel x hx ⟨0, by norm_num⟩) k A β).trans ?_
  exact (DFunLike.congr_fun hpull β).symm.trans (rPt _ k A β)
 exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
def eSa (d k : ℕ) (A : Type*) [AddCommGroup A] : RC0 (tC (Euc d)) (eP0 d) k A →+ RC0 (tC (Euc (d + 1))) (eP0 (d + 1)) (k + 1) A := ((rM (tC (Euc (d + 1))) (wHu d).symm.subset (k + 1) A).comp (rMD (tC (Euc (d + 1))) (iOw d) (iO d) k A)).comp
  (rP (tM (eT d) false) (W₁ := wHP d ∩ wH d) (W₂ := eP0 d) (fun x hx => (wHi d x).1 hx) k A)
lemma rMe {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₁ = W₂) (k : ℕ) (A : Type*) [AddCommGroup A] :
  Function.Bijective (rM P h.subset k A) := by
 subst h
 exact ⟨fun a b hab => by simpa [rM, rPi] using hab,
  fun a => ⟨a, rPi P W₁ k A a⟩⟩
lemma eS7 (d k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective (eSa d k A) := ((rMe _ (wHu d).symm (k + 1) A).comp (rM0 d k A)).comp (eTP d k A)
lemma wH0 : wHP 0 ∩ wH 0 = ∅ := by
 ext x; rw [wHi]
 simp only [eP0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
 exact WithLp.ofLp_injective 2 (funext fun i => i.elim0)
def eG : (m : ℕ) → (A : Type*) → [AddCommGroup A] → A →+ RC0 (tC (Euc (m + 1))) (eP0 (m + 1)) (m + 1) A
 | 0, A, _ =>
   ((rM (tC (Euc 1)) (wHu 0).symm.subset 1 A).comp (rMD (tC (Euc 1)) (iOw 0) (iO 0) 0 A)).comp ((rM (tC (Euc 1)) wH0.subset 0 A).comp (e1Z A))
 | m + 1, A, _ =>
   (eSa (m + 1) (m + 1) A).comp (eG m A)
lemma eG0 : ∀ (m : ℕ) (A : Type*) [AddCommGroup A], Function.Bijective (eG m A)
 | 0, A, _ => by
  refine ((rMe _ (wHu 0).symm 1 A).comp (rM0 0 0 A)).comp ((rMe _ wH0 0 A).comp (e11 A))
 | m + 1, A, _ => (eS7 (m + 1) (m + 1) A).comp (eG0 m A)
lemma eG2 : ∀ (m : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (a : A), rCM (tC (Euc (m + 1))) (eP0 (m + 1)) φ (m + 1) (eG m A a) = eG m B (φ a)
 | 0, A, B, _, _, φ, a => by
  unfold eG
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply, rM]
  rw [rP1, rM4, rP1]
  have h0 : rCM (tC (Euc 1)) ∅ φ 0 (e1Z A a) = e1Z B (φ a) := by
   refine (lR _ _ 0 (e10 A a)).trans (congrArg rC0 ?_)
   apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext σ
   show φ (if (σ (sV 0)).2 then -a else a) = if (σ (sV 0)).2 then -φ a else φ a
   cases (σ (sV 0)).2 <;> [rfl; exact map_neg φ a]
  rw [h0]
 | m + 1, A, B, _, _, φ, a => by
  unfold eG eSa
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply, rM]
  rw [rP1, rM4]
  have hpc := rP1 (tM (eT (m + 1)) false)
   (W₁ := wHP (m + 1) ∩ wH (m + 1)) (W₂ := eP0 (m + 1))
   (fun x hx => (wHi (m + 1) x).1 hx) φ (m + 1) (eG m A a)
  rw [hpc, eG2 m φ a]
lemma ePz : ∀ (m k : ℕ), k ≠ m + 1 → ∀ {A : Type*} [AddCommGroup A] (α : RC0 (tC (Euc (m + 1))) (eP0 (m + 1)) k A), α = 0
 | 0, 0, _, _, _, α => ePd (Nat.succ_pos 0) α
 | 0, 1, h, _, _, _ => (h rfl).elim
 | 0, r + 2, _, A, _, α => by
  obtain ⟨α₁, rfl⟩ := (rMe (tC (Euc 1)) (wHu 0).symm (r + 2) A).2 α
  obtain ⟨α₂, rfl⟩ := (rM0 0 (r + 1) A).2 α₁
  obtain ⟨β, rfl⟩ := (rMe (tC (Euc 1)) wH0 (r + 1) A).2 α₂
  rw [e1E r β, map_zero, map_zero, map_zero]
 | m + 1, 0, _, _, _, α => ePd (Nat.succ_pos (m + 1)) α
 | m + 1, k + 1, hne, A, _, α => by
  obtain ⟨β, rfl⟩ := (eS7 (m + 1) k A).2 α
  rw [ePz m k (fun h => hne (by omega)) β, map_zero]
def fC (m : ℕ) : C(Euc (m + 1), Euc (m + 1)) := ⟨eF (Nat.succ_pos m), (eF (Nat.succ_pos m)).toLinearMap.continuous_of_finiteDimensional⟩
lemma eG6 (m : ℕ) {A : Type*} [AddCommGroup A] (a : A) : rP (tM (fC m) false)
   (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (fun _ hx h0 => hx ((eF (Nat.succ_pos m)).injective (h0.trans (map_zero _).symm)))
   (m + 1) A (eG m A a) = -eG m A a := by
 have h12 : ∀ x ∈ wHP m, fC m x ∈ wH m := fun x hx => by
  rcases hx with hp | ⟨i, hi⟩
  ·left; change -(x.ofLp 0) < 0; linarith
  ·right; exact ⟨i, hi⟩
 have h21 : ∀ x ∈ wH m, fC m x ∈ wHP m := fun x hx => by
  rcases hx with hn | ⟨i, hi⟩
  ·left; change 0 < -(x.ofLp 0); linarith
  ·right; exact ⟨i, hi⟩
 cases m with
 | zero =>
  unfold eG
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply]
  let z0 := rM (tC (Euc 1)) wH0.subset 0 A (e1Z A a)
  let dz0 := rMD (tC (Euc 1)) (iOw 0) (iO 0) 0 A z0
  have hfl_u : rP (tM (fC 0) false) (W₁ := eP0 1) (W₂ := eP0 1) (fun _ hx h0 => hx ((eF (Nat.succ_pos 0)).injective (h0.trans (map_zero _).symm))) 1 A (rM (tC (Euc 1)) (wHu 0).symm.subset 1 A dz0) = rM (tC (Euc 1)) (wHu 0).symm.subset 1 A (rP (tM (fC 0) false)
      (W₁ := wHP 0 ∪ wH 0) (W₂ := wHP 0 ∪ wH 0)
      (fun x hx => hx.elim (fun h => Or.inr (h12 x h)) (fun h => Or.inl (h21 x h))) 1 A dz0) := by
   dsimp only [rM]
   exact (rPc (cmI _ _) (tM (fC 0) false) _ _ 1 A dz0).trans
    ((rP0 (F := cmC (cmI _ _) (tM (fC 0) false)) (G := cmC (tM (fC 0) false) (cmI _ _)) (fun _ => rfl) _ _ 1 A dz0).trans (rPc (tM (fC 0) false) (cmI _ _) _ _ 1 A dz0).symm)
  rw [hfl_u, rM6 (tM (fC 0) false) (iOw 0) (iO 0) (iOw 0) (iO 0) h12 h21 0 A, map_neg]
  refine congrArg Neg.neg (congrArg (rM (tC (Euc 1)) (wHu 0).symm.subset 1 A) (congrArg (rMD (tC (Euc 1)) (iOw 0) (iO 0) 0 A) ?_))
  dsimp only [z0, rM]
  refine (rPc (cmI _ _) (tM (fC 0) false)
   (W₁ := wHP 0 ∩ wH 0) (W₂ := wHP 0 ∩ wH 0) (W₃ := ∅)
   (fun x hx => ⟨h21 x hx.2, h12 x hx.1⟩) wH0.subset 0 A (e1Z A a)).trans ?_
  refine (lR _ (fun _ _ => rfl) 0 (e10 A a)).trans (congrArg rC0 ?_)
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext σ
  show (if xor false (σ (sV 0)).2 then -a else a) = if (σ (sV 0)).2 then -a else a
  rw [Bool.false_xor]
 | succ r =>
  unfold eG eSa
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply]
  let zr := rP (tM (eT (r + 1)) false)
   (W₁ := wHP (r + 1) ∩ wH (r + 1)) (W₂ := eP0 (r + 1))
   (fun x hx => (wHi (r + 1) x).1 hx) (r + 1) A (eG r A a)
  let dzr := rMD (tC (Euc (r + 2))) (iOw (r + 1)) (iO (r + 1)) (r + 1) A zr
  have hfl_u : rP (tM (fC (r + 1)) false)
    (W₁ := eP0 (r + 2)) (W₂ := eP0 (r + 2))
    (fun _ hx h0 => hx ((eF (Nat.succ_pos (r + 1))).injective (h0.trans (map_zero _).symm))) (r + 2) A
    (rM (tC (Euc (r + 2))) (wHu (r + 1)).symm.subset (r + 2) A dzr) =
    rM (tC (Euc (r + 2))) (wHu (r + 1)).symm.subset (r + 2) A (rP (tM (fC (r + 1)) false)
      (W₁ := wHP (r + 1) ∪ wH (r + 1))
      (W₂ := wHP (r + 1) ∪ wH (r + 1))
      (fun x hx => hx.elim (fun h => Or.inr (h12 x h)) (fun h => Or.inl (h21 x h)))
      (r + 2) A dzr) := by
   dsimp only [rM]
   exact (rPc (cmI _ _) (tM (fC (r + 1)) false) _ _ (r + 2) A dzr).trans
    ((rP0 (F := cmC (cmI _ _) (tM (fC (r + 1)) false)) (G := cmC (tM (fC (r + 1)) false) (cmI _ _)) (fun _ => rfl) _ _ (r + 2) A dzr).trans (rPc (tM (fC (r + 1)) false) (cmI _ _) _ _ (r + 2) A dzr).symm)
  rw [hfl_u, rM6 (tM (fC (r + 1)) false) (iOw (r + 1)) (iO (r + 1)) (iOw (r + 1)) (iO (r + 1)) h12 h21 (r + 1) A, map_neg]
  refine congrArg Neg.neg (congrArg (rM (tC (Euc (r + 2))) (wHu (r + 1)).symm.subset (r + 2) A) (congrArg (rMD (tC (Euc (r + 2))) (iOw (r + 1)) (iO (r + 1)) (r + 1) A) ?_))
  dsimp only [zr]
  refine (rPc (tM (eT (r + 1)) false) (tM (fC (r + 1)) false) _ _ (r + 1) A (eG r A a)).trans ?_
  refine rP0 (F := cmC (tM (eT (r + 1)) false) (tM (fC (r + 1)) false)) (G := tM (eT (r + 1)) false) (fun p => Prod.ext ?_ ?_) _ _ (r + 1) A (eG r A a)
  ·apply WithLp.ofLp_injective 2; ext j
   show (if j.succ = 0 then -((Prod.fst p).ofLp j.succ) else (Prod.fst p).ofLp j.succ) = (Prod.fst p).ofLp j.succ
   exact if_neg (Fin.succ_ne_zero j)
  ·show xor false (xor false (Prod.snd p)) = xor false (Prod.snd p)
   cases (Prod.snd p) <;> rfl
def mTE {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : C(Euc d, Euc d) where
 toFun x := WithLp.toLp 2 (M.mulVec x.ofLp)
 continuous_toFun := (Matrix.toLin' M).continuous_of_finiteDimensional.comp ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph).continuous |> fun hc =>
   ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph).symm.continuous.comp hc
lemma mT {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
  (x : Euc d) (hx : x ∈ eP0 d) : mTE M x ∈ eP0 d := fun h0 =>
 hx ((WithLp.ofLp_injective 2) (Matrix.eq_zero_of_mulVec_eq_zero hM (show M.mulVec x.ofLp = 0 from congrArg WithLp.ofLp h0)))
lemma eGS {m : ℕ} (γ : C(Set.Icc (0 : ℝ) 1, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (hdet : ∀ s, (γ s).det ≠ 0) {A : Type*} [AddCommGroup A] (α : RC0 (tC (Euc (m + 1))) (eP0 (m + 1)) (m + 1) A) : rP (tM (mTE (γ ⟨1, by norm_num⟩)) false)
    (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT (hdet ⟨1, by norm_num⟩)) (m + 1) A α =
   rP (tM (mTE (γ ⟨0, by norm_num⟩)) false)
    (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT (hdet ⟨0, by norm_num⟩)) (m + 1) A α := by
 let H : C(Euc (m + 1) × Set.Icc (0 : ℝ) 1, Euc (m + 1)) := ⟨fun z => WithLp.toLp 2 ((γ z.2).mulVec z.1.ofLp), ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).toHomeomorph).symm.continuous.comp (continuous_pi fun i =>
     show Continuous fun z : Euc (m + 1) × Set.Icc (0 : ℝ) 1 =>
      ∑ j : Fin (m + 1), γ z.2 i j * z.1.ofLp j from
     continuous_finsetSum Finset.univ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp (γ.continuous.comp cS2)))).mul ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) j).comp cF1))⟩
 have hpull := rPe
  (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT (hdet ⟨0, by norm_num⟩))
  (mT (hdet ⟨1, by norm_num⟩))
  (tH H (fun _ => rfl) (fun _ => rfl) fun x hx s => mT (hdet s) x hx) (m + 1) A
 exact congrFun (congrArg DFunLike.coe hpull) α
lemma eG4 (m : ℕ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hM : M.det ≠ 0) {A : Type*} [AddCommGroup A] (a : A) :
  rP (tM (mTE M) false) (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT hM) (m + 1) A (eG m A a) = (if 0 < M.det then (1 : ℤ) else -1) • eG m A a := by
 let Good (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop := ∀ hN : N.det ≠ 0, ∀ b : A, rP (tM (mTE N) false) (mT hN) (m + 1) A (eG m A b) = (if 0 < N.det then (1 : ℤ) else -1) • eG m A b
 have hmul : ∀ N₁ N₂, N₁.det ≠ 0 → N₂.det ≠ 0 → Good N₁ → Good N₂ → Good (N₁ * N₂) := by
  intro N₁ N₂ h1 h2 g1 g2 h12 b
  have heq : rP (tM (mTE (N₁ * N₂)) false)
     (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT h12) (m + 1) A
     (eG m A b) =
    rP (tM (mTE N₂) false)
     (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT h2) (m + 1) A
     (rP (tM (mTE N₁) false)
      (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT h1) (m + 1) A
      (eG m A b)) := by
   symm
   refine (rPc (tM (mTE N₁) false) (tM (mTE N₂) false) (mT h2) (mT h1) (m + 1) A (eG m A b)).trans ?_
   refine rP0 (fun p => Prod.ext ?_ ?_) _ _ (m + 1) A _
   ·exact WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec (Prod.fst p).ofLp N₁ N₂)
   ·show xor false (xor false (Prod.snd p)) = xor false (Prod.snd p)
    cases (Prod.snd p) <;> rfl
  rw [heq, g1 h1 b, map_zsmul, g2 h2 b, smul_smul, Matrix.det_mul]
  congr 1
  rcases lt_or_gt_of_ne h1 with hn1 | hp1 <;> rcases lt_or_gt_of_ne h2 with hn2 | hp2
  ·rw [if_neg (not_lt.2 hn1.le), if_neg (not_lt.2 hn2.le), if_pos (mul_pos_of_neg_of_neg hn1 hn2)]
   norm_num
  ·rw [if_neg (not_lt.2 hn1.le), if_pos hp2, if_neg (not_lt.2 (mul_neg_of_neg_of_pos hn1 hp2).le)]
   norm_num
  ·rw [if_pos hp1, if_neg (not_lt.2 hn2.le), if_neg (not_lt.2 (mul_neg_of_pos_of_neg hp1 hn2).le)]
   norm_num
  ·rw [if_pos hp1, if_pos hp2, if_pos (mul_pos hp1 hp2)]; norm_num
 have h1 : Good 1 := fun h1' b => by
  rw [Matrix.det_one, if_pos zero_lt_one, one_smul]
  have heq : rP (tM (mTE 1) false) (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (mT h1') (m + 1) A
    (eG m A b) = rP (cmI _ _) (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (fun _ h => h) (m + 1) A
    (eG m A b) := rP0 (F := tM (mTE 1) false) (G := cmI _ _) (fun p => Prod.ext (WithLp.ofLp_injective 2 (Matrix.one_mulVec (Prod.fst p).ofLp)) (by show xor false (Prod.snd p) = Prod.snd p; cases (Prod.snd p) <;> rfl)) _ _ (m + 1) A _
  rw [heq]; exact rPi _ _ (m + 1) A _
 have htrans : ∀ t : Matrix.TransvectionStruct (Fin (m + 1)) ℝ, Good t.toMatrix := by
  intro t ht b
  let γ : C(Set.Icc (0 : ℝ) 1, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := ⟨fun s => Matrix.transvection t.i t.j (s.1 * t.c), continuous_matrix fun a c => by
     simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
     exact cCt.add (by
      split_ifs <;> [exact (csv.mul cCt);
       exact cCt])⟩
  have hγdet : ∀ s, (γ s).det ≠ 0 := fun s => by
   change (Matrix.transvection t.i t.j (s.1 * t.c)).det ≠ 0
   rw [Matrix.det_transvection_of_ne t.i t.j t.hij]; norm_num
  have hγ1 : γ ⟨1, by norm_num⟩ = t.toMatrix := by
   simp [γ, Matrix.TransvectionStruct.toMatrix]
  have hγ0 : γ ⟨0, by norm_num⟩ = 1 := by simp [γ]
  have hp := eGS γ hγdet (eG m A b)
  have hdet1 : 0 < t.toMatrix.det := by simp
  rw [if_pos hdet1, one_smul]
  have he1 : rP (tM (mTE t.toMatrix) false) (mT ht) (m + 1) A (eG m A b) = rP (tM (mTE (γ ⟨1, by norm_num⟩)) false)
     (mT (hγdet ⟨1, by norm_num⟩)) (m + 1) A (eG m A b) := by
   exact rP0 (fun p => by rw [hγ1]) _ _ (m + 1) A _
  have he0 : rP (tM (mTE (γ ⟨0, by norm_num⟩)) false)
    (mT (hγdet ⟨0, by norm_num⟩)) (m + 1) A (eG m A b) =
    rP (tM (mTE 1) false) (mT (by simp)) (m + 1) A
     (eG m A b) := by
   exact rP0 (fun p => by rw [hγ0]) _ _ (m + 1) A _
  rw [he1, hp, he0, h1 (by simp) b, Matrix.det_one, if_pos zero_lt_one, one_smul]
 have hsingle_neg : ∀ i : Fin (m + 1), Good (Matrix.diagonal fun k : Fin (m + 1) => if k = i then (-1 : ℝ) else 1) := by
  intro i
  let D (j : Fin (m + 1)) := Matrix.diagonal fun k : Fin (m + 1) => if k = j then (-1 : ℝ) else 1
  have hDdet : ∀ j, (D j).det = -1 := fun j => by
   rw [Matrix.det_diagonal, Finset.prod_eq_single j]
   ·simp
   ·intro k _ hkj; simp [hkj]
   ·intro h; exact (h (Finset.mem_univ j)).elim
  have hD0 : Good (D 0) := fun hD b => by
   rw [hDdet 0, if_neg (by norm_num), neg_one_smul]
   have hmap : mTE (D 0) = fC m := by
    ext x : 1; apply WithLp.ofLp_injective 2; ext k
    show (Matrix.mulVec (D 0) x.ofLp) k = (eF (Nat.succ_pos m) x).ofLp k
    rw [Matrix.mulVec_diagonal]; dsimp only [D]
    change (if k = 0 then (-1 : ℝ) else 1) * x.ofLp k = if k = 0 then -x.ofLp k else x.ofLp k
    split_ifs <;> ring
   have heq : rP (tM (mTE (D 0)) false) (mT hD) (m + 1) A (eG m A b) = rP (tM (fC m) false)
      (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (fun _ hx h0 => hx ((eF (Nat.succ_pos m)).injective
       (h0.trans (map_zero _).symm))) (m + 1) A (eG m A b) := by
    exact rP0 (fun p => by rw [hmap]) _ _ (m + 1) A _
   rw [heq]; exact eG6 m b
  by_cases hi0 : i = 0
  ·subst hi0; exact hD0
  ·
   let rot (θ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a c =>
    if a = 0 ∧ c = 0 then Real.cos θ
    else if a = 0 ∧ c = i then -Real.sin θ
    else if a = i ∧ c = 0 then Real.sin θ
    else if a = i ∧ c = i then Real.cos θ
    else if a = c then 1 else 0
   have hrot_orth : ∀ θ, rot θ * rot (-θ) = 1 := fun θ => by
    ext a c
    simp only [Matrix.mul_apply, rot, Matrix.of_apply, Matrix.one_apply, Real.cos_neg, Real.sin_neg]
    have h0i : (0 : Fin (m + 1)) ≠ i := Ne.symm hi0
    by_cases ha0 : a = 0
    ·subst ha0
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ i⟩)]
     rw [Finset.sum_eq_zero fun x hx => by
      have hxi : x ≠ i := (Finset.mem_erase.1 hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      simp [hx0, hxi, Ne.symm hx0, h0i], add_zero]
     by_cases hc0 : c = 0
     ·subst hc0; simp [h0i, hi0]; nlinarith [Real.cos_sq_add_sin_sq θ]
     ·by_cases hci : c = i
      ·subst hci; simp [h0i, hi0]; ring
      ·simp [hc0, hci, h0i, hi0, Ne.symm hc0, Ne.symm hci]
    ·by_cases hai : a = i
     ·subst hai
      have hi_mem : a ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0 := Finset.mem_erase.2 ⟨hi0, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), ← Finset.add_sum_erase _ _ hi_mem]
      rw [Finset.sum_eq_zero fun x hx => by
       have hxi : x ≠ a := (Finset.mem_erase.1 hx).1
       have hx0 : x ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
       simp [hx0, hxi, Ne.symm hxi, hi0], add_zero]
      by_cases hc0 : c = 0
      ·subst hc0; simp [h0i, hi0]; ring
      ·by_cases hci : c = a
       ·subst hci; simp [h0i, hi0]; nlinarith [Real.cos_sq_add_sin_sq θ]
       ·simp [hc0, hci, h0i, hi0, Ne.symm hc0, Ne.symm hci]
     ·rw [Finset.sum_eq_single a]
      ·simp [ha0, hai]
      ·intro x _ hxa; simp [ha0, hai, Ne.symm hxa]
      ·intro h; exact (h (Finset.mem_univ a)).elim
   have hrot_det : ∀ θ, (rot θ).det ≠ 0 := fun θ h0 => by
    have := congrArg Matrix.det (hrot_orth θ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; norm_num at this
   let γ : C(Set.Icc (0 : ℝ) 1, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := ⟨fun s => rot (Real.pi * s.1), continuous_matrix fun a c => by
      dsimp [rot]
      have hθ : Continuous fun s : Set.Icc (0 : ℝ) 1 => Real.pi * s.1 := cCt.mul csv
      split_ifs <;> first | exact Real.continuous_cos.comp hθ |
       exact (Real.continuous_sin.comp hθ).neg | exact Real.continuous_sin.comp hθ |
       exact cCt⟩
   have hγ0 : γ ⟨0, by norm_num⟩ = 1 := by
    ext a c; simp only [γ, ContinuousMap.coe_mk, mul_zero, rot, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
    by_cases ha0 : a = 0 <;> by_cases hai : a = i <;> by_cases hc0 : c = 0 <;> by_cases hci : c = i <;> simp_all
   have hγ1 : γ ⟨1, by norm_num⟩ = D 0 * D i := by
    ext a c; simp only [γ, ContinuousMap.coe_mk, mul_one, rot, Matrix.of_apply, Real.cos_pi, Real.sin_pi, neg_zero, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hac : a = c
    ·subst hac; split_ifs <;> simp_all
    ·split_ifs <;> simp_all
   have hD0Di : Good (D 0 * D i) := fun hDD b => by
    have hpos : 0 < (D 0 * D i).det := by rw [Matrix.det_mul, hDdet, hDdet]; norm_num
    rw [if_pos hpos, one_smul]
    have hp := eGS γ (fun s => hrot_det _) (eG m A b)
    have he1 : rP (tM (mTE (D 0 * D i)) false) (mT hDD) (m + 1) A (eG m A b) = rP (tM (mTE (γ ⟨1, by norm_num⟩)) false)
       (mT (hrot_det _)) (m + 1) A (eG m A b) := by
     exact rP0 (fun p => by rw [hγ1]) _ _ (m + 1) A _
    have he0 : rP (tM (mTE (γ ⟨0, by norm_num⟩)) false)
      (mT (hrot_det _)) (m + 1) A (eG m A b) =
      rP (tM (mTE 1) false) (mT (by simp))
       (m + 1) A (eG m A b) := by
     exact rP0 (fun p => by rw [hγ0]) _ _ (m + 1) A _
    rw [he1, hp, he0, h1 (by simp) b, Matrix.det_one, if_pos zero_lt_one, one_smul]
   have hDi_eq : D i = D 0 * (D 0 * D i) := by
    rw [← mul_assoc]
    have : D 0 * D 0 = 1 := by
     simp only [D, Matrix.diagonal_mul_diagonal]
     convert Matrix.diagonal_one with k; split_ifs <;> norm_num
    rw [this, one_mul]
   change Good (D i); rw [hDi_eq]
   exact hmul (D 0) (D 0 * D i) (by simp [hDdet]) (by simp [Matrix.det_mul, hDdet]) hD0 hD0Di
 have hdiag : ∀ d : Fin (m + 1) → ℝ, (Matrix.diagonal d).det ≠ 0 → Good (Matrix.diagonal d) := by
  intro d hd
  have hnz : ∀ i, d i ≠ 0 := fun i hi => hd (by
   rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let dPos : Fin (m + 1) → ℝ := fun i => |d i|
  let dSgn : Fin (m + 1) → ℝ := fun i => if 0 < d i then 1 else -1
  have hsplit : Matrix.diagonal d = Matrix.diagonal dPos * Matrix.diagonal dSgn := by
   rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
   dsimp [dPos, dSgn]
   rcases lt_or_gt_of_ne (hnz i) with hn | hp
   ·rw [if_neg (not_lt.2 hn.le), abs_of_neg hn]; ring
   ·rw [if_pos hp, abs_of_pos hp]; ring
  have hGoodPos : Good (Matrix.diagonal dPos) := fun hP b => by
   have hp : ∀ i, 0 < dPos i := fun i => abs_pos.2 (hnz i)
   let γ : C(Set.Icc (0 : ℝ) 1, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := ⟨fun s => Matrix.diagonal fun i => (1 - s.1) + s.1 * dPos i, continuous_matrix fun a c => by
      simp only [Matrix.diagonal_apply]
      split_ifs
      ·exact (cCt.sub csv).add (csv.mul cCt)
      ·exact cCt⟩
   have hγdet : ∀ s, (γ s).det ≠ 0 := fun s => by
    show (Matrix.diagonal fun i => (1 - s.1) + s.1 * dPos i).det ≠ 0
    rw [Matrix.det_diagonal]
    refine ne_of_gt (Finset.prod_pos fun i _ => ?_)
    by_cases hs0 : s.1 = 0
    ·simp [hs0]
    ·have : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
     nlinarith [s.2.2, hp i]
   have hγ0 : γ ⟨0, by norm_num⟩ = 1 := by simp [γ]
   have hγ1 : γ ⟨1, by norm_num⟩ = Matrix.diagonal dPos := by simp [γ]
   rw [if_pos (by rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ => hp i), one_smul]
   have hpath := eGS γ hγdet (eG m A b)
   have he1 : rP (tM (mTE (Matrix.diagonal dPos)) false) (mT hP) (m + 1) A (eG m A b) = rP (tM (mTE (γ ⟨1, by norm_num⟩)) false)
      (mT (hγdet _)) (m + 1) A (eG m A b) := by
    exact rP0 (fun p => by rw [hγ1]) _ _ (m + 1) A _
   have he0 : rP (tM (mTE (γ ⟨0, by norm_num⟩)) false)
     (mT (hγdet _)) (m + 1) A (eG m A b) =
     rP (tM (mTE 1) false) (mT (by simp))
      (m + 1) A (eG m A b) := by
    exact rP0 (fun p => by rw [hγ0]) _ _ (m + 1) A _
   rw [he1, hpath, he0, h1 (by simp) b, Matrix.det_one, if_pos zero_lt_one, one_smul]
  have hGoodSgn : ∀ S : Finset (Fin (m + 1)), Good (Matrix.diagonal fun k => if k ∈ S then (-1 : ℝ) else 1) := fun S => by
   classical
   refine Finset.induction_on S (by simpa using h1) fun i S hiS ih => ?_
   have heq : (Matrix.diagonal fun k => if k ∈ insert i S then (-1 : ℝ) else 1) = (Matrix.diagonal fun k => if k = i then (-1 : ℝ) else 1) * (Matrix.diagonal fun k => if k ∈ S then (-1 : ℝ) else 1) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k
    by_cases hki : k = i
    ·subst hki; simp [hiS]
    ·simp [hki]
   rw [heq]
   refine hmul _ _ ?_ ?_ (hsingle_neg i) ih <;>
   ·rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    split_ifs <;> norm_num
  let Sneg := (Finset.univ : Finset (Fin (m + 1))).filter fun k => ¬ 0 < d k
  have hsgn_eq : Matrix.diagonal dSgn = Matrix.diagonal (fun k => if k ∈ Sneg then (-1 : ℝ) else 1) := by
   congr 1; ext k; simp only [dSgn, Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
   split_ifs <;> rfl
  rw [hsplit, hsgn_eq]
  refine hmul _ _ ?_ ?_ hGoodPos (hGoodSgn Sneg)
  ·rw [Matrix.det_diagonal]; exact ne_of_gt (Finset.prod_pos fun i _ => abs_pos.2 (hnz i))
  ·rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
   split_ifs <;> norm_num
 have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin (m + 1)) ℝ), ((L.map Matrix.TransvectionStruct.toMatrix).prod.det ≠ 0) ∧ Good (L.map Matrix.TransvectionStruct.toMatrix).prod := fun L => by
  induction L with
  | nil => exact ⟨by simp, h1⟩
  | cons t L ih =>
   simp only [List.map_cons, List.prod_cons]
   have ht : t.toMatrix.det ≠ 0 := by simp
   exact ⟨by rw [Matrix.det_mul]; exact mul_ne_zero ht ih.1, hmul _ _ ht ih.1 (htrans t) ih.2⟩
 obtain ⟨L, L', D, hfac⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
 have hD : (Matrix.diagonal D).det ≠ 0 := by
  intro h0; apply hM; rw [hfac, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
 have hGM : Good M := by
  rw [hfac]
  exact hmul _ _ (by rw [Matrix.det_mul]; exact mul_ne_zero (hlist L).1 hD) (hlist L').1
   (hmul _ _ (hlist L).1 hD (hlist L).2 (hdiag D hD)) (hlist L').2
 exact hGM hM a
lemma eG3 (m : ℕ) (L : Euc (m + 1) ≃L[ℝ] Euc (m + 1)) {A : Type*} [AddCommGroup A] (a : A) : rP (tM ⟨L, L.continuous⟩ false)
   (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (fun _ hx h0 => hx (L.injective (h0.trans (map_zero L).symm)))
   (m + 1) A (eG m A a) =
   (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) • eG m A a := by
 let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
 let M := LinearMap.toMatrix b b L.toLinearMap
 have hdet : M.det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix b L.toLinearMap
 have hM : M.det ≠ 0 := by rw [hdet]; exact L.toLinearEquiv.isUnit_det'.ne_zero
 have hmap : mTE M = ⟨L, L.continuous⟩ := by
  ext x : 1; apply WithLp.ofLp_injective 2; ext i
  show (M.mulVec x.ofLp) i = (L x).ofLp i
  have hx : x = ∑ j, x.ofLp j • b j := (b.sum_repr x).symm
  conv_rhs => rw [hx, map_sum]
  simp only [Matrix.mulVec, dotProduct, M, LinearMap.toMatrix_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (L (b j)).ofLp i * x.ofLp j = x.ofLp j * (L (b j)).ofLp i; ring
 rw [← hdet, ← eG4 m M hM a]
 exact rP0 (fun p => by rw [hmap]) _ _ (m + 1) A _
def eB {d : ℕ} (lo hi : Fin d → ℝ) : Set (Euc d) :=
 {x | ∀ i : Fin d, lo i < x.ofLp i ∧ x.ofLp i < hi i }
def eCB {d : ℕ} (lo hi : Fin d → ℝ) : Set (Euc d) :=
 {x | ∀ i : Fin d, lo i ≤ x.ofLp i ∧ x.ofLp i ≤ hi i }
lemma iOe {d : ℕ} (lo hi : Fin d → ℝ) : IsOpen (eB lo hi) := by
 have heq : eB lo hi = ⋂ i : Fin d, { x : Euc d | lo i < x.ofLp i } ∩ { x : Euc d | x.ofLp i < hi i } := by
  ext x; simp [eB]
 rw [heq]
 exact isOpen_iInter_of_finite fun i =>
  (isOpen_lt cCt (PiLp.continuous_apply 2 _ i)).inter (isOpen_lt (PiLp.continuous_apply 2 _ i) cCt)
lemma iC {d : ℕ} (lo hi : Fin d → ℝ) : IsCompact (eCB lo hi) := by
 have heq : eCB lo hi = ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph).symm '' Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i)) := by
  ext x; simp only [eCB, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
  exact ⟨fun h => ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by rw [← hxy]; exact hy⟩
 rw [heq]
 exact (isCompact_univ_pi fun i => isCompact_Icc).image ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).toHomeomorph).symm.continuous
lemma eBi {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ) : eB lo₁ hi₁ ∩ eB lo₂ hi₂ = eB (fun i => max (lo₁ i) (lo₂ i)) (fun i => min (hi₁ i) (hi₂ i)) := by
 ext x; simp only [Set.mem_inter_iff, eB, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff]
 exact ⟨fun ⟨h1, h2⟩ i => ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩, fun h => ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩⟩
def eC1 (d : ℕ) (p : Euc d) (r : ℝ) : Set (Euc d) := eB (fun i => p.ofLp i - r) (fun i => p.ofLp i + r)
def eC (d : ℕ) (p : Euc d) (r : ℝ) : Set (Euc d) := eCB (fun i => p.ofLp i - r) (fun i => p.ofLp i + r)
lemma eC0 {m : ℕ} (p : Euc (m + 1)) {r : ℝ} (hr : 0 < r) (k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective (rM (tC (Euc (m + 1))) (show (eC (m + 1) p r)ᶜ ⊆ ({p} : Set (Euc (m + 1)))ᶜ from cSC (Set.singleton_subset_iff.2 (show p ∈ eC (m + 1) p r from fun i => ⟨by linarith, by linarith⟩)))
    k A) := by
 let supN (v : Euc (m + 1)) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) => |v.ofLp i|
 have hsup_cont : Continuous supN := Continuous.finset_sup'_apply _ fun i _ => (EuclideanSpace.proj i).continuous.abs
 have hsup_pos : ∀ v : Euc (m + 1), v ≠ 0 → 0 < supN v := fun v hv => by
  have hex : ∃ i, v.ofLp i ≠ 0 := by
   by_contra h; push Not at h; exact hv ((WithLp.ofLp_injective 2) (funext h))
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (abs_pos.2 hi) (Finset.le_sup' (fun j : Fin (m + 1) => |v.ofLp j|) (Finset.mem_univ i))
 have hmem_compl : ∀ x : Euc (m + 1), x ∈ (eC (m + 1) p r)ᶜ ↔ r < supN (x - p) := by
  intro x
  simp only [Set.mem_compl_iff, eC, eCB, Set.mem_ofPred_eq, supN, Finset.lt_sup'_iff, Finset.mem_univ, true_and, WithLp.ofLp_sub, Pi.sub_apply]
  push Not
  refine exists_congr fun i => ?_
  rw [lt_abs]; constructor
  ·intro h; by_cases h1 : p.ofLp i - r ≤ x.ofLp i
   ·have h2 := h h1; exact Or.inl (by linarith)
   ·exact Or.inr (by linarith [not_le.1 h1])
  ·rintro (h | h) <;> intro h1 <;> linarith
 let U : Set (Euc (m + 1)) := ({p} : Set (Euc (m + 1)))ᶜ
 let W : Set (Euc (m + 1)) := (eC (m + 1) p r)ᶜ
 have hWU : W ⊆ U := fun x hx hxp => by
  rw [hxp, hmem_compl, sub_self] at hx
  have : supN 0 = 0 := by simp [supN]
  linarith
 let W' : Set ↥U := Subtype.val ⁻¹' W
 have hpair_zero : ∀ q (γ : RC0 (dcR (tC (Euc (m + 1))) U) W' q A), γ = 0 := by
  intro q γ
  let P' := dcR (tC (Euc (m + 1))) U
  let fH : ↥U × Set.Icc (0 : ℝ) 1 → ↥U := fun z =>
   let v := z.1.1 - p
   let u := supN v
   ⟨p + ((z.2.1 * (2 * r) + u) / u) • v, fun heq => by
    have hv : v ≠ 0 := sub_ne_zero.2 z.1.2
    have hu : 0 < u := hsup_pos v hv
    have hpos : 0 < (z.2.1 * (2 * r) + u) / u := div_pos (by nlinarith [z.2.2.1]) hu
    have h0 : ((z.2.1 * (2 * r) + u) / u) • v = 0 := by
     have := congrArg (· - p) heq; simpa using this
    exact hv ((smul_eq_zero.1 h0).resolve_left hpos.ne')⟩
  have hfH_cont : Continuous fH := by
   have hv : Continuous fun z : ↥U × Set.Icc (0 : ℝ) 1 => z.1.1 - p := (csv.comp cF1).sub cCt
   have hu : Continuous fun z : ↥U × Set.Icc (0 : ℝ) 1 => supN (z.1.1 - p) := hsup_cont.comp hv
   have hune : ∀ z : ↥U × Set.Icc (0 : ℝ) 1, supN (z.1.1 - p) ≠ 0 := fun z =>
    (hsup_pos _ (sub_ne_zero.2 z.1.2)).ne'
   have hcoef : Continuous fun z : ↥U × Set.Icc (0 : ℝ) 1 =>
     (z.2.1 * (2 * r) + supN (z.1.1 - p)) / supN (z.1.1 - p) :=
    (((csv.comp cS2).mul cCt).add hu).div hu hune
   exact Continuous.subtype_mk (cCt.add (hcoef.smul hv)) _
  have hfH_scale : ∀ (x : ↥U) (s : Set.Icc (0 : ℝ) 1), supN ((fH (x, s)).1 - p) = s.1 * (2 * r) + supN (x.1 - p) := by
   intro x s
   have hu : 0 < supN (x.1 - p) := hsup_pos _ (sub_ne_zero.2 x.2)
   let c := (s.1 * (2 * r) + supN (x.1 - p)) / supN (x.1 - p)
   have hc : 0 < c := div_pos (by nlinarith [s.2.1]) hu
   have hsub : (fH (x, s)).1 - p = c • (x.1 - p) := add_sub_cancel_left p _
   rw [hsub]
   have hsc : supN (c • (x.1 - p)) = c * supN (x.1 - p) := by
    simp only [supN, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |(x.1 - p).ofLp j|) (Finset.mem_univ i)) hc.le) (by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) => |(x.1 - p).ofLp j|)
      rw [hi₀]
      exact Finset.le_sup' (fun j : Fin (m + 1) => c * |(x.1 - p).ofLp j|) (Finset.mem_univ i₀))
   rw [hsc]; exact div_mul_cancel₀ _ hu.ne'
  have hfH_W : ∀ x ∈ W', ∀ s, fH (x, s) ∈ W' := fun x hx s => by
   change (fH (x, s)).1 ∈ W; rw [hmem_compl, hfH_scale]
   have hx' : r < supN (x.1 - p) := (hmem_compl x.1).1 hx
   nlinarith [s.2.1]
  have hfH_1 : ∀ x : ↥U, fH (x, ⟨1, by norm_num⟩) ∈ W' := fun x => by
   change (fH (x, ⟨1, _⟩)).1 ∈ W; rw [hmem_compl, hfH_scale]
   have := hsup_pos _ (sub_ne_zero.2 x.2); linarith
  have hfH_0 : ∀ x : ↥U, fH (x, ⟨0, by norm_num⟩) = x := fun x => by
   apply Subtype.ext
   have hu : (supN (x.1 - p)) ≠ 0 := (hsup_pos _ (sub_ne_zero.2 x.2)).ne'
   change p + ((0 * (2 * r) + supN (x.1 - p)) / supN (x.1 - p)) • (x.1 - p) = x.1
   rw [zero_mul, zero_add, div_self hu, one_smul, add_sub_cancel]
  let F₀ : CM P' P' := cmI ↥U P'
  let fHmap : C(↥U × Set.Icc (0 : ℝ) 1, ↥U) := ⟨fH, hfH_cont⟩
  let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let projP' : C(P'.Total, ↥U) := P'.proj
  have hsndP' : Continuous fun e : P'.Total => (e.1 : Euc (m + 1) × Bool).2 := cS2.comp csv
  let totH : P'.Total × Set.Icc (0 : ℝ) 1 → P'.Total := fun z =>
   ⟨((fHmap (projP' z.1, z.2)).1, (z.1.1 : Euc (m + 1) × Bool).2), (fHmap (projP' z.1, z.2)).2⟩
  have htotH : Continuous totH := Continuous.subtype_mk ((csv.comp (fHmap.continuous.comp ((projP'.continuous.comp cF1).prodMk cS2))).prodMk (hsndP'.comp cF1)) _
  let F₁ : CM P' P' :=
   {base := ⟨fun x => fHmap (x, s1), fHmap.continuous.comp (continuous_id.prodMk cCt)⟩
    total := ⟨fun e => totH (e, s1), htotH.comp (continuous_id.prodMk cCt)⟩
    proj_comp := fun _ => rfl
    inv_comp := fun _ => rfl }
  let RH : RCH F₀ F₁ W' W' :=
   {baseH := fHmap
    totalH := ⟨totH, htotH⟩
    proj_comp := fun _ _ => rfl
    inv_comp := fun _ _ => rfl
    at_zero := fun e => Subtype.ext (Prod.ext (congrArg Subtype.val (hfH_0 (projP' e))) rfl)
    at_one := fun _ => rfl
    map_rel := hfH_W }
  have hpull := rPe (F₀ := F₀) (F₁ := F₁) (W₁ := W') (W₂ := W') (fun _ h => h) (fun x _ => hfH_1 x) RH q A
  refine (rPi P' W' q A γ).symm.trans ((DFunLike.congr_fun hpull γ).symm.trans ?_)
  exact rP2 F₁ (fun x _ => hfH_1 x) hfH_1 q A γ
 classical
 let P := tC (Euc (m + 1))
 let resCo (q : ℕ) := rPC (dcM P U) (W₁ := W') (W₂ := W) (fun _ h => h) A q
 let extCo (q : ℕ) (b : ↥(RC (dcR P U) W' q A)) : ↥(RC P W q A) := ⟨⟨fun σ => if h : sI P U σ then b.1.1 ⟨fun t => ⟨σ t, h t⟩, Continuous.subtype_mk σ.continuous _⟩ else 0, fun σ => by
    by_cases h : sI P U σ
    ·have h' : sI P U (P.inv.comp σ) := (sIS P U σ).2 h
     dsimp only; rw [dif_pos h', dif_pos h]; exact b.1.2 ⟨fun t => ⟨σ t, h t⟩, Continuous.subtype_mk σ.continuous _⟩
    ·have h' : ¬ sI P U (P.inv.comp σ) := fun hc => h ((sIS P U σ).1 hc)
     dsimp only; rw [dif_neg h', dif_neg h, neg_zero]⟩,
   fun σ hσ => by
    have hU : sI P U σ := fun t => hWU (hσ t)
    dsimp; rw [dif_pos hU]; exact b.2 _ hσ⟩
 have hres_ext : ∀ q b, resCo q (extCo q b) = b := fun q b => by
  ext σ; have hU : sI P U ((dcM P U).total.comp σ) := fun t => (σ t).2
  change (if h : sI P U _ then _ else 0) = b.1.1 σ; rw [dif_pos hU]; rfl
 refine ⟨?_, ?_⟩
 ·rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨u, rfl⟩ := rCs α
  rw [rCe]
  cases k with
  | zero =>
   have : u.1.1 = 0 := congrArg Subtype.val (AddSubgroup.mem_bot.1 ((rCe _).1 hα))
   exact AddSubgroup.mem_bot.2 (Subtype.ext this)
  | succ q =>
   obtain ⟨b, hb⟩ := (rCe _).1 hα
   let bRes : ↥(RC1 (dcR P U) W' q A) := ⟨resCo q b, Subtype.ext (Subtype.ext (funext fun σ => by
     have := congrFun (congrArg Subtype.val (congrArg Subtype.val hb)) ((dcM P U).total.comp σ)
     exact this.trans (u.1.2 _ fun t => (σ t).2)))⟩
   have hb0 := (rCe bRes).1 (hpair_zero q (rC0 bRes))
   cases q with
   | zero =>
    have hbRes0 : resCo 0 b = 0 := AddSubgroup.mem_bot.1 hb0
    refine ⟨⟨b.1, fun σ hσ => ?_⟩, Subtype.ext (congrArg (fun z : ↥(RC P W _ A) => z.1) hb)⟩
    exact congrFun (congrArg Subtype.val (congrArg Subtype.val hbRes0)) ⟨fun t => ⟨σ t, hσ t⟩, Continuous.subtype_mk σ.continuous _⟩
   | succ l =>
    obtain ⟨e, he⟩ := hb0
    let b' := b - rC P W l A (extCo l e)
    have hb'U : ∀ σ, sI P U σ → b'.1.1 σ = 0 := fun σ hσ => by
     let σU : C(SD (l + 1), (dcR P U).Total) := ⟨fun t => ⟨σ t, hσ t⟩, Continuous.subtype_mk σ.continuous _⟩
     have h1 : (resCo (l + 1) b').1.1 σU = 0 := by
      change b.1.1 _ - (rC (dcR P U) W' l A (resCo l (extCo l e))).1.1 σU = 0
      rw [hres_ext, he]; exact sub_self _
     exact h1
    refine ⟨⟨b'.1, hb'U⟩, Subtype.ext ?_⟩
    change tD P (l + 1) A (b.1 - tD P l A _) = u.1.1
    rw [map_sub, tCc, sub_zero]
    exact congrArg Subtype.val hb
 ·intro β
  obtain ⟨v, rfl⟩ := rCs β
  let vRes : ↥(RC1 (dcR P U) W' k A) := ⟨resCo k v.1, Subtype.ext (Subtype.ext (funext fun σ =>
    congrFun (congrArg Subtype.val (congrArg Subtype.val v.2)) ((dcM P U).total.comp σ)))⟩
  have hv0 := (rCe vRes).1 (hpair_zero k (rC0 vRes))
  cases k with
  | zero =>
   have hvRes0 : resCo 0 v.1 = 0 := AddSubgroup.mem_bot.1 hv0
   let u : ↥(RC1 P U 0 A) := ⟨⟨v.1.1, fun σ hσ => congrFun (congrArg Subtype.val (congrArg Subtype.val hvRes0)) ⟨fun t => ⟨σ t, hσ t⟩, Continuous.subtype_mk σ.continuous _⟩⟩, Subtype.ext (Subtype.ext (funext fun σ => congrArg (fun z : ↥(RC P W 1 A) => z.1.1 σ) (show rC P W 0 A v.1 = 0 from v.2)))⟩
   exact ⟨rC0 u, rfl⟩
  | succ q =>
   obtain ⟨b, hb⟩ := hv0
   let v' := v.1 - rC P W q A (extCo q b)
   have hv'U : ∀ σ, sI P U σ → v'.1.1 σ = 0 := fun σ hσ => by
    let σU : C(SD (q + 1), (dcR P U).Total) := ⟨fun t => ⟨σ t, hσ t⟩, Continuous.subtype_mk σ.continuous _⟩
    change v.1.1.1 _ - (rC (dcR P U) W' q A (resCo q (extCo q b))).1.1 σU = 0
    rw [hres_ext, hb]; exact sub_self _
   let u : ↥(RC1 P U (q + 1) A) := ⟨⟨v'.1, hv'U⟩, Subtype.ext (by
     change tD P (q + 1) A (v.1.1 - tD P q A _) = 0
     have hvz : tD P (q + 1) A v.1.1 = 0 := Subtype.ext (funext fun σ => congrArg (fun z : ↥(RC P W (q + 2) A) => z.1.1 σ) (show rC P W (q + 1) A v.1 = 0 from v.2))
     rw [map_sub, hvz, tCc, sub_zero])⟩
   refine ⟨rC0 u, sub_eq_zero.1 ?_⟩
   change rC0 _ - rC0 v = 0
   rw [← map_sub, rCe]
   exact ⟨-extCo q b, Subtype.ext (by
    change tD P q A (-(extCo q b).1) = (v.1.1 - tD P q A (extCo q b).1) - v.1.1
    rw [map_neg]; abel)⟩
def eSM {d : ℕ} (p : Euc d) : C(Euc d, Euc d) := ⟨fun x => x - p, continuous_id.sub cCt⟩
def eGA (m : ℕ) (p : Euc (m + 1)) (A : Type*) [AddCommGroup A] : A →+ RC0 (tC (Euc (m + 1))) ({p} : Set (Euc (m + 1)))ᶜ (m + 1) A := (rP (tM (eSM p) false) (W₁ := ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (fun _ hx => sub_ne_zero.2 hx) (m + 1) A).comp (eG m A)
lemma eS8 (m : ℕ) (p : Euc (m + 1)) (k : ℕ) (A : Type*) [AddCommGroup A] : Function.Bijective (rP (tM (eSM p) false)
    (W₁ := ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1))
    (fun _ hx => sub_ne_zero.2 hx) k A) := by
 let addP : C(Euc (m + 1), Euc (m + 1)) := ⟨fun x => x + p, continuous_id.add cCt⟩
 have hadd : ∀ x ∈ eP0 (m + 1), addP x ∈ ({p} : Set (Euc (m + 1)))ᶜ := fun x hx h => hx (add_right_cancel (h.trans (zero_add p).symm))
 exact ⟨Function.LeftInverse.injective (rP3 addP (eSM p) (fun x => add_sub_cancel_right x p) hadd (fun _ hx => sub_ne_zero.2 hx) k A), Function.RightInverse.surjective (rP3 (eSM p) addP (fun x => sub_add_cancel x p) (fun _ hx => sub_ne_zero.2 hx) hadd k A)⟩
lemma eG1 (m : ℕ) (p : Euc (m + 1)) (A : Type*) [AddCommGroup A] : Function.Bijective (eGA m p A) := (eS8 m p (m + 1) A).comp (eG0 m A)
lemma eG7 (m : ℕ) (p : Euc (m + 1)) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (a : A) : rCM (tC (Euc (m + 1))) ({p}ᶜ) φ (m + 1) (eGA m p A a) = eGA m p B (φ a) := by
 unfold eGA; dsimp only [AddMonoidHom.coe_comp, Function.comp_apply]
 exact (rP1 (tM (eSM p) false)
  (W₁ := ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1))
  (fun _ hx => sub_ne_zero.2 hx) φ (m + 1) (eG m A a)).trans
  (congrArg _ (eG2 m φ a))
lemma eG5 (m : ℕ) (c p : Euc (m + 1)) {r : ℝ} (hp : p ∈ eC (m + 1) c r) {A : Type*} [AddCommGroup A] (a : A) : rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 hp)) (m + 1) A (eGA m p A a) = rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 (show c ∈ eC (m + 1) c r from fun i =>
     ⟨by linarith [(hp i).1, (hp i).2], by linarith [(hp i).1, (hp i).2]⟩)))
   (m + 1) A (eGA m c A a) := by
 let H : C(Euc (m + 1) × Set.Icc (0 : ℝ) 1, Euc (m + 1)) := ⟨fun z => z.1 - ((1 - z.2.1) • c + z.2.1 • p), cF1.sub (((cCt.sub (csv.comp cS2)).smul cCt).add ((csv.comp cS2).smul cCt))⟩
 have hrel : ∀ x ∈ (eC (m + 1) c r)ᶜ, ∀ s, H (x, s) ∈ eP0 (m + 1) := by
  intro x hx s h0
  apply hx; intro i
  have hxi : x.ofLp i = (1 - s.1) * c.ofLp i + s.1 * p.ofLp i := sub_eq_zero.1 (congrFun (congrArg WithLp.ofLp h0) i)
  have hs0 := s.2.1; have hs1 := s.2.2
  have h1s : 0 ≤ 1 - s.1 := by linarith
  have h1 := (hp i).1; have h2 := (hp i).2; have hr0 : 0 ≤ r := by linarith
  constructor <;> nlinarith
 have hc0 : ∀ x, H (x, ⟨0, by norm_num⟩) = eSM c x := fun x => by
  show x - ((1 - (0 : ℝ)) • c + (0 : ℝ) • p) = x - c; simp
 have hc1 : ∀ x, H (x, ⟨1, by norm_num⟩) = eSM p x := fun x => by
  show x - ((1 - (1 : ℝ)) • c + (1 : ℝ) • p) = x - p; simp
 have hpull := rPe
  (F₀ := tM (eSM c) false) (F₁ := tM (eSM p) false)
  (W₁ := (eC (m + 1) c r)ᶜ) (W₂ := eP0 (m + 1))
  (fun x hx => hc0 x ▸ hrel x hx ⟨0, by norm_num⟩)
  (fun x hx => hc1 x ▸ hrel x hx ⟨1, by norm_num⟩)
  (tH (f₀ := eSM c) (f₁ := eSM p) H hc0 hc1 hrel) (m + 1) A
 dsimp only [eGA, rM, AddMonoidHom.coe_comp, Function.comp_apply]
 have hcp := rPc (tM (eSM p) false) (cmI _ (tC (Euc (m + 1)))) (cSC (Set.singleton_subset_iff.2 hp)) (fun _ hx => sub_ne_zero.2 hx) (m + 1) A (eG m A a)
 have hcc := rPc (tM (eSM c) false) (cmI _ (tC (Euc (m + 1)))) (cSC (Set.singleton_subset_iff.2 (show c ∈ eC (m + 1) c r from fun i =>
    ⟨by linarith [(hp i).1, (hp i).2], by linarith [(hp i).1, (hp i).2]⟩)))
  (fun _ hx => sub_ne_zero.2 hx) (m + 1) A (eG m A a)
 rw [hcp, hcc]
 refine (rP0 (F := cmC (tM (eSM p) false) (cmI _ _))
  (G := tM (eSM p) false) (fun _ => rfl)
  (fun x hx => sub_ne_zero.2 ((cSC (Set.singleton_subset_iff.2 hp)) hx))
  (fun x hx => hc1 x ▸ hrel x hx ⟨1, by norm_num⟩) (m + 1) A (eG m A a)).trans ?_
 refine (DFunLike.congr_fun hpull (eG m A a)).trans ?_
 exact (rP0 (F := cmC (tM (eSM c) false) (cmI _ _))
  (G := tM (eSM c) false) (fun _ => rfl)
  (fun x hx => sub_ne_zero.2 ((cSC (Set.singleton_subset_iff.2 (show c ∈ eC (m + 1) c r from fun i =>
    ⟨by linarith [(hp i).1, (hp i).2], by linarith [(hp i).1, (hp i).2]⟩))) hx))
  (fun x hx => hc0 x ▸ hrel x hx ⟨0, by norm_num⟩) (m + 1) A (eG m A a)).symm
def rT {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (V : Set X) (f : C(↥V, Y)) (fl : Bool) : CM (dcR (tC X) V) (tC Y) where
 base := f
 total := ⟨fun e => (f ⟨e.1.1, e.2⟩, xor fl e.1.2), (f.continuous.comp (Continuous.subtype_mk (cF1.comp csv) _)).prodMk ((continuous_of_discreteTopology : Continuous fun b : Bool => xor fl b).comp (cS2.comp csv))⟩
 proj_comp _ := rfl
 inv_comp e := Prod.ext rfl (by show xor fl (!e.1.2) = !(xor fl e.1.2); cases fl <;> cases e.1.2 <;> rfl)
lemma c1l (m : ℕ) (φ : Euc (m + 1) → Euc (m + 1)) (p : Euc (m + 1)) (L : Euc (m + 1) ≃L[ℝ] Euc (m + 1)) (hφ : HasFDerivAt φ L.toContinuousLinearMap p) : ∃ δ > (0 : ℝ), ∀ (V : Set (Euc (m + 1))), V ⊆ Metric.ball p δ → ∀ (f : C(↥V, Euc (m + 1))), (∀ x : ↥V, f x = φ x.1) → ∃ hne : ∀ x : ↥V, x.1 ∈ ({p} : Set (Euc (m + 1)))ᶜ → f x ∈ ({φ p} : Set (Euc (m + 1)))ᶜ, ∀ (A : Type*) [AddCommGroup A] (a : A), rP (rT V f false)
      (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ)
      (W₂ := ({φ p} : Set (Euc (m + 1)))ᶜ) hne (m + 1) A (eGA m (φ p) A a) =
     (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) • rP (dcM (tC (Euc (m + 1))) V) (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := ({p} : Set (Euc (m + 1)))ᶜ) (fun _ h => h) (m + 1) A
       (eGA m p A a) := by
 have hLinv_pos : 0 < ‖(L.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ := norm_pos_iff.2 fun h0 => by
   have h1 : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) = 0 := by
    have := congrArg (fun T : Euc (m + 1) →L[ℝ] Euc (m + 1) =>
     T (L (EuclideanSpace.single 0 1))) h0
    simp at this
   have := congrFun (congrArg WithLp.ofLp h1) 0; simp at this
 let c : ℝ := (2 * ‖(L.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖)⁻¹
 have hc_pos : 0 < c := by positivity
 have hlow : ∀ v : Euc (m + 1), 2 * c * ‖v‖ ≤ ‖L v‖ := fun v => by
  have hv : ‖v‖ ≤ ‖(L.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ * ‖L v‖ := by
   simpa using (L.symm : Euc (m + 1) →L[ℝ] Euc (m + 1)).le_opNorm (L v)
  have h2c : 2 * c = ‖(L.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖⁻¹ := by
   dsimp only [c]; field_simp
  rw [h2c]; exact (inv_mul_le_iff₀ hLinv_pos).2 hv
 have hdiff := hφ.isLittleO.bound hc_pos
 obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hdiff
 refine ⟨δ, hδ, fun V hV f hf => ?_⟩
 have hhom_ne : ∀ (x : ↥V), x.1 ≠ p → ∀ s : Set.Icc (0 : ℝ) 1, (1 - s.1) • (f x - φ p) + s.1 • L (x.1 - p) ≠ 0 := by
  intro x hx s h0
  have hrem : ‖φ x.1 - φ p - L (x.1 - p)‖ ≤ c * ‖x.1 - p‖ := hball (hV x.2)
  have hrew : (1 - s.1) • (f x - φ p) + s.1 • L (x.1 - p) = L (x.1 - p) + (1 - s.1) • (φ x.1 - φ p - L (x.1 - p)) := by
   rw [hf x]; module
  have h1s : |1 - s.1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have hup : ‖(1 - s.1) • (φ x.1 - φ p - L (x.1 - p))‖ ≤ c * ‖x.1 - p‖ := by
   rw [norm_smul, Real.norm_eq_abs]
   calc |1 - s.1| * ‖φ x.1 - φ p - L (x.1 - p)‖
     ≤ 1 * (c * ‖x.1 - p‖) := mul_le_mul h1s hrem (norm_nonneg _) zero_le_one
    _ = c * ‖x.1 - p‖ := one_mul _
  have htri : ‖L (x.1 - p)‖ ≤ ‖(1 - s.1) • (φ x.1 - φ p - L (x.1 - p))‖ := by
   have hneg : L (x.1 - p) = -((1 - s.1) • (φ x.1 - φ p - L (x.1 - p))) := eq_neg_of_add_eq_zero_left (hrew.symm.trans h0)
   exact le_of_eq ((congrArg norm hneg).trans (norm_neg _))
  have hvp : 0 < ‖x.1 - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  nlinarith [hlow (x.1 - p)]
 have hne : ∀ x : ↥V, x.1 ∈ ({p} : Set (Euc (m + 1)))ᶜ → f x ∈ ({φ p} : Set (Euc (m + 1)))ᶜ := fun x hx => sub_ne_zero.1 (by simpa using hhom_ne x hx ⟨0, by norm_num⟩)
 refine ⟨hne, fun A _ a => ?_⟩
 let g₀ : C(↥V, Euc (m + 1)) := ⟨fun x => f x - φ p, f.continuous.sub cCt⟩
 let g₁ : C(↥V, Euc (m + 1)) := ⟨fun x => L (x.1 - p), L.continuous.comp (csv.sub cCt)⟩
 let H : C(↥V × Set.Icc (0 : ℝ) 1, Euc (m + 1)) := ⟨fun z => (1 - z.2.1) • g₀ z.1 + z.2.1 • g₁ z.1, ((cCt.sub (csv.comp cS2)).smul (g₀.continuous.comp cF1)).add ((csv.comp cS2).smul (g₁.continuous.comp cF1))⟩
 let RH : RCH (rT V g₀ false) (rT V g₁ false) (Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (eP0 (m + 1)) :=
  {baseH := H
   totalH := ⟨fun z => (H (⟨z.1.1.1, z.1.2⟩, z.2), z.1.1.2), (H.continuous.comp ((Continuous.subtype_mk (cF1.comp (csv.comp cF1)) _).prodMk cS2)).prodMk (cS2.comp (csv.comp cF1))⟩
   proj_comp := fun _ _ => rfl
   inv_comp := fun _ _ => rfl
   at_zero := fun e => Prod.ext (by show (1 - (0 : ℝ)) • g₀ _ + (0 : ℝ) • g₁ _ = g₀ _; simp) (Bool.false_xor e.1.2).symm
   at_one := fun e => Prod.ext (by show (1 - (1 : ℝ)) • g₀ _ + (1 : ℝ) • g₁ _ = g₁ _; simp) (Bool.false_xor e.1.2).symm
   map_rel := fun x hx s => hhom_ne x hx s }
 have hg0 : ∀ x : ↥V, H (x, ⟨0, by norm_num⟩) = g₀ x := fun x => by
  show (1 - (0 : ℝ)) • g₀ x + (0 : ℝ) • g₁ x = g₀ x; simp
 have hg1 : ∀ x : ↥V, H (x, ⟨1, by norm_num⟩) = g₁ x := fun x => by
  show (1 - (1 : ℝ)) • g₀ x + (1 : ℝ) • g₁ x = g₁ x; simp
 have hpull := rPe
  (F₀ := rT V g₀ false) (F₁ := rT V g₁ false)
  (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1))
  (fun x hx => hg0 x ▸ hhom_ne x hx ⟨0, by norm_num⟩)
  (fun x hx => hg1 x ▸ hhom_ne x hx ⟨1, by norm_num⟩) RH (m + 1) A
 dsimp only [eGA, AddMonoidHom.coe_comp, Function.comp_apply]
 have hcf := rPc (tM (eSM (φ p)) false) (rT V f false)
  (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ)
  (W₂ := ({φ p} : Set (Euc (m + 1)))ᶜ) (W₃ := eP0 (m + 1))
  hne (fun _ hx => sub_ne_zero.2 hx) (m + 1) A (eG m A a)
 rw [hcf]
 have h0eq : rP (cmC (tM (eSM (φ p)) false) (rT V f false))
   (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (fun x hx => sub_ne_zero.2 (hne x hx)) (m + 1) A (eG m A a) =
   rP (rT V g₀ false) (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (fun x hx => hg0 x ▸ hhom_ne x hx ⟨0, by norm_num⟩) (m + 1) A
    (eG m A a) := by
  exact rP0 (F := cmC (tM (eSM (φ p)) false) (rT V f false))
   (G := rT V g₀ false)
   (fun e => Prod.ext rfl (by show xor false (xor false (Prod.snd e.1)) = xor false (Prod.snd e.1); cases (Prod.snd e.1) <;> rfl))
   _ _ (m + 1) A _
 have h1eq : rP (rT V g₁ false) (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (fun x hx => hg1 x ▸ hhom_ne x hx ⟨1, by norm_num⟩)
   (m + 1) A (eG m A a) =
   rP (dcM (tC (Euc (m + 1))) V) (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := ({p} : Set (Euc (m + 1)))ᶜ) (fun _ h => h) (m + 1) A
    (rP (tM (eSM p) false) (W₁ := ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (fun _ hx => sub_ne_zero.2 hx) (m + 1) A (rP (tM ⟨L, L.continuous⟩ false)
      (W₁ := eP0 (m + 1)) (W₂ := eP0 (m + 1)) (fun _ hx h0 => hx (L.injective (h0.trans (map_zero L).symm))) (m + 1) A
      (eG m A a))) := by
  symm
  refine (congrArg (rP (dcM (tC (Euc (m + 1))) V)
   (W₁ := Subtype.val ⁻¹' ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := ({p} : Set (Euc (m + 1)))ᶜ)
   (fun _ h => h) (m + 1) A)
   (rPc (tM ⟨L, L.continuous⟩ false) (tM (eSM p) false)
    (W₁ := ({p} : Set (Euc (m + 1)))ᶜ) (W₂ := eP0 (m + 1)) (W₃ := eP0 (m + 1))
    (fun _ hx => sub_ne_zero.2 hx)
    (fun (y : Euc (m + 1)) (hy : y ∈ eP0 (m + 1)) h0 =>
     hy (L.injective (h0.trans (map_zero L).symm)))
    (m + 1) A (eG m A a))).trans ?_
  refine (rPc (cmC (tM ⟨L, L.continuous⟩ false) (tM (eSM p) false)) (dcM (tC (Euc (m + 1))) V) (fun _ h => h) _ (m + 1) A (eG m A a)).trans ?_
  exact rP0
   (F := cmC (cmC (tM ⟨L, L.continuous⟩ false) (tM (eSM p) false)) (dcM (tC (Euc (m + 1))) V))
   (G := rT V g₁ false)
   (fun e => Prod.ext rfl (by
    show xor false (xor false (Prod.snd e.1)) = xor false (Prod.snd e.1)
    cases (Prod.snd e.1) <;> rfl))
   _ _ (m + 1) A _
 rw [h0eq, ← congrFun (congrArg DFunLike.coe hpull) (eG m A a), h1eq, eG3 m L a, map_zsmul, map_zsmul]
lemma rMs {X : Type} [TopologicalSpace X] (P : DC X) {W : Set X} (h : W ⊆ W) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 P W k A) : rM P h k A α = α := rPi P W k A α
lemma rMz {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₂ ⊆ W₁) (k : ℕ) (A : Type*) [AddCommGroup A] :
  rM P h k A 0 = 0 := (rM P h k A).map_zero
lemma rMa {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₂ ⊆ W₁) (k : ℕ) (A : Type*) [AddCommGroup A] (α β : RC0 P W₁ k A) : rM P h k A (α + β) = rM P h k A α + rM P h k A β := (rM P h k A).map_add α β
lemma rMn {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₂ ⊆ W₁) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 P W₁ k A) : rM P h k A (-α) = -rM P h k A α := (rM P h k A).map_neg α
lemma rMc {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ W₃ : Set X} (h₁ : W₂ ⊆ W₁) (h₂ : W₃ ⊆ W₂) (k : ℕ) (A : Type*) [AddCommGroup A] (α : RC0 P W₁ k A) :
  rM P h₂ k A (rM P h₁ k A α) = rM P (h₂.trans h₁) k A α := by
 obtain ⟨u, rfl⟩ := rCs α
 cases k <;> rfl
lemma rM1 {X : Type} [TopologicalSpace X] (P : DC X) {W₁ W₂ : Set X} (h : W₂ ⊆ W₁) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (α : RC0 P W₁ k A) : rCM P W₂ φ k (rM P h k A α) = rM P h k B (rCM P W₁ φ k α) := rP1 (cmI X P) (fun _ hx => h hx) φ k α
abbrev CSS (X : Type) [TopologicalSpace X] (U : Set X) : Type :=
 {K : Set X // IsCompact K ∧ K ⊆ U }
def CSR {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : Type := Σ K : CSS X U, RC0 P K.1ᶜ k A
def cS {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : Setoid (CSR P U k A) where
 r r₁ r₂ := ∃ (L : CSS X U) (h₁ : r₁.1.1 ⊆ L.1) (h₂ : r₂.1.1 ⊆ L.1), rM P (cSC h₁) k A r₁.2 = rM P (cSC h₂) k A r₂.2
 iseqv :=
  {refl := fun r => ⟨r.1, sRf, sRf, rfl⟩
   symm := fun ⟨L, h₁, h₂, he⟩ => ⟨L, h₂, h₁, he.symm⟩
   trans := fun ⟨L₁, h1, h2, he1⟩ ⟨L₂, h2', h3, he2⟩ => by
    let L : CSS X U := ⟨L₁.1 ∪ L₂.1, L₁.2.1.union L₂.2.1, uSb L₁.2.2 L₂.2.2⟩
    have g1 : L₁.1 ⊆ L.1 := sUL
    have g2 : L₂.1 ⊆ L.1 := sUR
    refine ⟨L, h1.trans g1, h3.trans g2, ?_⟩
    rw [← rMc P (cSC h1) (cSC g1), he1, rMc, ← rMc P (cSC h3) (cSC g2), ← he2, rMc] }
def CS {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : Type := Quotient (cS P U k A)
def cM {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (α : RC0 P Kᶜ k A) : CS P U k A := Quotient.mk (cS P U k A) ⟨⟨K, hK, hKU⟩, α⟩
lemma cMm {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₂U : K₂ ⊆ U) (h : K₁ ⊆ K₂) (α : RC0 P K₁ᶜ k A) : cM P U k A K₁ hK₁ (h.trans hK₂U) α = cM P U k A K₂ hK₂ hK₂U (rM P (cSC h) k A α) := Quotient.sound ⟨⟨K₂, hK₂, hK₂U⟩, h, sRf, (rMs P _ k A _).symm⟩
def cA {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (r₁ r₂ : CSR P U k A) : CSR P U k A := ⟨⟨r₁.1.1 ∪ r₂.1.1, r₁.1.2.1.union r₂.1.2.1, uSb r₁.1.2.2 r₂.1.2.2⟩, rM P (cSC sUL) k A r₁.2 + rM P (cSC sUR) k A r₂.2⟩
def cNR {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (r : CSR P U k A) : CSR P U k A := ⟨r.1, -r.2⟩
def cZ {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : CS P U k A := cM P U k A ∅ isCompact_empty (eSb U) 0
def cAV {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : CS P U k A → CS P U k A → CS P U k A := Quotient.lift₂ (fun r₁ r₂ => Quotient.mk (cS P U k A) (cA P U k A r₁ r₂)) fun r₁ r₂ s₁ s₂ ⟨L₁, hr₁, hs₁, he₁⟩ ⟨L₂, hr₂, hs₂, he₂⟩ => Quotient.sound <| by
   let L : CSS X U := ⟨L₁.1 ∪ L₂.1, L₁.2.1.union L₂.2.1, uSb L₁.2.2 L₂.2.2⟩
   have hsub1 : r₁.1.1 ∪ r₂.1.1 ⊆ L.1 := uSb (hr₁.trans sUL) (hr₂.trans sUR)
   have hsub2 : s₁.1.1 ∪ s₂.1.1 ⊆ L.1 := uSb (hs₁.trans sUL) (hs₂.trans sUR)
   refine ⟨L, hsub1, hsub2, ?_⟩
   have e1 : rM P (cSC (hr₁.trans sUL)) k A r₁.2 = rM P (cSC (hs₁.trans sUL)) k A s₁.2 := ((rMc P (cSC hr₁)
     (cSC (Set.subset_union_left (s := L₁.1) (t := L₂.1))) k A r₁.2).symm.trans
     (congrArg (rM P _ k A) he₁)).trans (rMc P _ _ k A s₁.2)
   have e2 : rM P (cSC (hr₂.trans sUR)) k A r₂.2 = rM P (cSC (hs₂.trans sUR)) k A s₂.2 := ((rMc P (cSC hr₂)
     (cSC (Set.subset_union_right (s := L₁.1) (t := L₂.1))) k A r₂.2).symm.trans
     (congrArg (rM P _ k A) he₂)).trans (rMc P _ _ k A s₂.2)
   exact ((rMa P (cSC hsub1) k A (rM P (cSC sUL) k A r₁.2) (rM P (cSC sUR) k A r₂.2)).trans (congrArg₂ (· + ·) ((rMc P _ _ k A r₁.2).trans (e1.trans (rMc P _ _ k A s₁.2).symm)) ((rMc P _ _ k A r₂.2).trans (e2.trans (rMc P _ _ k A s₂.2).symm)))).trans (rMa P (cSC hsub2) k A (rM P (cSC sUL) k A s₁.2) (rM P (cSC sUR) k A s₂.2)).symm
def cNV {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : CS P U k A → CS P U k A := Quotient.lift (fun r => Quotient.mk (cS P U k A) (cNR P U k A r)) fun r₁ r₂ ⟨L, h₁, h₂, he⟩ => Quotient.sound ⟨L, h₁, h₂, ((rMn P (cSC h₁) k A r₁.2).trans (congrArg Neg.neg he)).trans (rMn P (cSC h₂) k A r₂.2).symm⟩
def cN {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : ℕ → CS P U k A → CS P U k A
 | 0, _ => cZ P U k A
 | n + 1, x => cAV P U k A (cN P U k A n x) x
def cZ0 {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : ℤ → CS P U k A → CS P U k A
 | Int.ofNat n, x => cN P U k A n x
 | Int.negSucc n, x => cNV P U k A (cN P U k A (n + 1) x)
local instance iA0 {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : AddCommGroup (CS P U k A) where
 zero := cZ P U k A
 add := cAV P U k A
 neg := cNV P U k A
 add_assoc x y z := Quotient.inductionOn₃ x y z fun r₁ r₂ r₃ => Quotient.sound <| by
  let L : CSS X U := ⟨r₁.1.1 ∪ r₂.1.1 ∪ r₃.1.1, (r₁.1.2.1.union r₂.1.2.1).union r₃.1.2.1, uSb (uSb r₁.1.2.2 r₂.1.2.2) r₃.1.2.2⟩
  have hR : r₁.1.1 ∪ (r₂.1.1 ∪ r₃.1.1) ⊆ L.1 := uSb (sUL.trans sUL) (uSb (sUR.trans sUL) sUR)
  refine ⟨L, sRf, hR, ?_⟩
  have h1 := (rMs P sRf k A (cA P U k A (cA P U k A r₁ r₂) r₃).2).trans (congrArg (· + rM P (cSC sUR) k A r₃.2) ((rMa P (cSC
     (Set.subset_union_left (s := r₁.1.1 ∪ r₂.1.1) (t := r₃.1.1))) k A _ _).trans
     (congrArg₂ (· + ·) (rMc P _ _ k A r₁.2) (rMc P _ _ k A r₂.2))))
  let b23 := rM P (cSC
   (Set.subset_union_left (s := r₂.1.1) (t := r₃.1.1))) k A r₂.2 +
   rM P (cSC
    (Set.subset_union_right (s := r₂.1.1) (t := r₃.1.1))) k A r₃.2
  have h2 := (rMa P (cSC hR) k A (rM P (cSC sUL) k A r₁.2) (rM P (cSC sUR) k A b23)).trans (congrArg₂ (· + ·) (rMc P _ _ k A r₁.2) ((rMc P _ _ k A b23).trans ((rMa P _ k A _ _).trans (congrArg₂ (· + ·) (rMc P _ _ k A r₂.2) (rMc P _ _ k A r₃.2)))))
  exact (h1.trans (add_assoc _ _ _)).trans h2.symm
 zero_add x := Quotient.inductionOn x fun r => Quotient.sound ⟨r.1, uSb (eSb _) sRf, sRf, (rMa P _ k A _ _).trans ((congrArg₂ (· + ·) ((rMc P _ _ k A 0).trans (rMz P _ k A)) (rMc P _ _ k A r.2)).trans (zero_add _))⟩
 add_zero x := Quotient.inductionOn x fun r => Quotient.sound ⟨r.1, uSb sRf (eSb _), sRf, (rMa P _ k A _ _).trans ((congrArg₂ (· + ·) (rMc P _ _ k A r.2) ((rMc P _ _ k A 0).trans (rMz P _ k A))).trans (add_zero _))⟩
 add_comm x y := Quotient.inductionOn₂ x y fun r₁ r₂ => Quotient.sound ⟨⟨r₁.1.1 ∪ r₂.1.1, r₁.1.2.1.union r₂.1.2.1, uSb r₁.1.2.2 r₂.1.2.2⟩, sRf, uSb sUR sUL, (rMs P sRf k A (cA P U k A r₁ r₂).2).trans ((add_comm _ _).trans ((rMa P _ k A _ _).trans (congrArg₂ (· + ·) (rMc P _ _ k A r₂.2) (rMc P _ _ k A r₁.2))).symm)⟩
 neg_add_cancel x := Quotient.inductionOn x fun r => Quotient.sound ⟨r.1, uSb sRf sRf, eSb _, ((rMa P _ k A _ _).trans ((congrArg₂ (· + ·) ((rMc P _ _ k A (-r.2)).trans (rMn P _ k A r.2)) (rMc P _ _ k A r.2)).trans (neg_add_cancel _))).trans (rMz P _ k A).symm⟩
 nsmul := cN P U k A
 nsmul_zero _ := rfl
 nsmul_succ _ _ := rfl
 zsmul := cZ0 P U k A
 zsmul_zero' _ := rfl
 zsmul_succ' _ _ := rfl
 zsmul_neg' _ _ := rfl
lemma cMz {X : Type} [TopologicalSpace X] (P : DoubleCover X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) : cM P U k A K hK hKU 0 = 0 := Quotient.sound ⟨⟨K, hK, hKU⟩, sRf, eSb K, by simp⟩
lemma cMa {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (α β : RC0 P Kᶜ k A) : cM P U k A K hK hKU α + cM P U k A K hK hKU β = cM P U k A K hK hKU (α + β) := Quotient.sound ⟨⟨K, hK, hKU⟩, uSb sRf sRf, sRf, ((rMa P _ k A _ _).trans (congrArg₂ (· + ·) (rMc P _ _ k A α) (rMc P _ _ k A β))).trans (rMa P _ k A α β).symm⟩
lemma cMn {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (α : RC0 P Kᶜ k A) :
  -cM P U k A K hK hKU α = cM P U k A K hK hKU (-α) := rfl
lemma cMe {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (α : RC0 P Kᶜ k A) : cM P U k A K hK hKU α = 0 ↔ ∃ (L : Set X), IsCompact L ∧ L ⊆ U ∧ ∃ hKL : K ⊆ L, rM P (cSC hKL) k A α = 0 := by
 constructor
 ·intro h
  obtain ⟨L, hKL, _, he⟩ := Quotient.exact h
  exact ⟨L.1, L.2.1, L.2.2, hKL, he.trans (map_zero _)⟩
 ·rintro ⟨L, hL, hLU, hKL, h0⟩
  exact Quotient.sound ⟨⟨L, hL, hLU⟩, hKL, eSb L, h0.trans (map_zero _).symm⟩
lemma ce {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) (k : ℕ) (A : Type) [AddCommGroup A] (x : CS P U k A) : ∃ (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (α : RC0 P Kᶜ k A), x = cM P U k A K hK hKU α := Quotient.inductionOn x fun r => ⟨r.1.1, r.1.2.1, r.1.2.2, r.2, rfl⟩
def cP0 {X : Type} [TopologicalSpace X] (P : DC X) {U₁ U₂ : Set X} (h : U₁ ⊆ U₂) (k : ℕ) (A : Type) [AddCommGroup A] : CS P U₁ k A →+ CS P U₂ k A where
 toFun := Quotient.lift (fun r => cM P U₂ k A r.1.1 r.1.2.1 (r.1.2.2.trans h) r.2) fun _ _ ⟨L, h₁, h₂, he⟩ => Quotient.sound ⟨⟨L.1, L.2.1, L.2.2.trans h⟩, h₁, h₂, he⟩
 map_zero' := rfl
 map_add' x y := Quotient.inductionOn₂ x y fun _ _ => rfl
lemma cPm {X : Type} [TopologicalSpace X] (P : DC X) {U₁ U₂ : Set X} (h : U₁ ⊆ U₂) (k : ℕ) (A : Type) [AddCommGroup A] (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U₁) (α : RC0 P Kᶜ k A) : cP0 P h k A (cM P U₁ k A K hK hKU α) = cM P U₂ k A K hK (hKU.trans h) α := rfl
lemma cPc {X : Type} [TopologicalSpace X] (P : DC X) {U₁ U₂ U₃ : Set X} (h₁ : U₁ ⊆ U₂) (h₂ : U₂ ⊆ U₃) (k : ℕ) (A : Type) [AddCommGroup A] (x : CS P U₁ k A) : cP0 P h₂ k A (cP0 P h₁ k A x) = cP0 P (h₁.trans h₂) k A x := Quotient.inductionOn x fun _ => rfl
def cC {X : Type} [TopologicalSpace X] (P : DC X) (U : Set X) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) : CS P U k A →+ CS P U k B where
 toFun := Quotient.lift (fun r => cM P U k B r.1.1 r.1.2.1 r.1.2.2 (rCM P r.1.1ᶜ φ k r.2)) fun r₁ r₂ ⟨L, h₁, h₂, he⟩ => Quotient.sound ⟨L, h₁, h₂, by
   rw [← rM1, ← rM1, he]⟩
 map_zero' := Quotient.sound ⟨⟨∅, isCompact_empty, eSb U⟩, sRf, sRf, by simp⟩
 map_add' x y := Quotient.inductionOn₂ x y fun r₁ r₂ => Quotient.sound ⟨⟨r₁.1.1 ∪ r₂.1.1, r₁.1.2.1.union r₂.1.2.1, uSb r₁.1.2.2 r₂.1.2.2⟩, sRf, sRf, (rMs P sRf k B _).trans ((((rCM P (r₁.1.1 ∪ r₂.1.1)ᶜ φ k).map_add _ _).trans (congrArg₂ (· + ·) (rM1 P _ φ k r₁.2) (rM1 P _ φ k r₂.2))).trans (rMs P sRf k B _).symm)⟩
lemma cCp {X : Type} [TopologicalSpace X] (P : DC X) {U₁ U₂ : Set X} (h : U₁ ⊆ U₂) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (x : CS P U₁ k A) : cC P U₂ φ k (cP0 P h k A x) = cP0 P h k B (cC P U₁ φ k x) := Quotient.inductionOn x fun _ => rfl
def cU {X : Type} [TopologicalSpace X] [CompactSpace X] (P : DC X) (k : ℕ) (A : Type) [AddCommGroup A] : CS P Set.univ k A ≃+ TH P k A := let fwd : CS P Set.univ k A →+ TH P k A :=
  {toFun := Quotient.lift (fun r => rEE P k A (rM P (eSb _) k A r.2)) fun r₁ r₂ ⟨_, h₁, h₂, he⟩ => congrArg (rEE P k A) <| by
     rw [← rMc P (cSC h₁) (eSb _), he, rMc]
   map_zero' := by
    change rEE P k A (rM P _ k A 0) = 0
    rw [rMz, map_zero]
   map_add' := fun x y => Quotient.inductionOn₂ x y fun r₁ r₂ =>
    (congrArg (rEE P k A) ((rMa P _ k A _ _).trans (congrArg₂ (· + ·) (rMc P _ _ k A r₁.2) (rMc P _ _ k A r₂.2)))).trans ((rEE P k A).map_add _ _) }
 let bwd : TH P k A →+ CS P Set.univ k A :=
  {toFun := fun β => cM P Set.univ k A Set.univ isCompact_univ sRf (rM P (by simp : (Set.univ : Set X)ᶜ ⊆ ∅) k A ((rEE P k A).symm β))
   map_zero' := by simp [cMz]
   map_add' := fun β₁ β₂ => by rw [map_add, map_add, cMa] }
 {toFun := fwd
  invFun := bwd
  left_inv := fun x => Quotient.inductionOn x fun r => by
   change cM P Set.univ k A Set.univ isCompact_univ sRf (rM P _ k A ((rEE P k A).symm (rEE P k A (rM P _ k A r.2)))) = cM P Set.univ k A r.1.1 r.1.2.1 r.1.2.2 r.2
   rw [AddEquiv.symm_apply_apply, rMc]
   exact (cMm P Set.univ k A r.1.2.1 isCompact_univ sRf (Set.subset_univ r.1.1) r.2).symm
  right_inv := fun β => by
   change rEE P k A _ = β
   rw [rMc, rMs, AddEquiv.apply_symm_apply]
  map_add' := fwd.map_add }
lemma cUE {X : Type} [TopologicalSpace X] [CompactSpace X] (P : DC X) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (x : CS P Set.univ k A) : tCM P φ k (cU P k A x) = cU P k B (cC P Set.univ φ k x) := Quotient.inductionOn x fun r => by
  change tCM P φ k (rEE P k A (rM P _ k A r.2)) = rEE P k B (rM P _ k B (rCM P _ φ k r.2))
  rw [rE0, rM1]
def HC (X : Type) [TopologicalSpace X] : Prop := ∀ (x : X) (V : Set X), IsOpen V → x ∈ V → ∃ W K : Set X, IsOpen W ∧ IsCompact K ∧ x ∈ W ∧ W ⊆ K ∧ K ⊆ V
lemma csu {X : Type} [TopologicalSpace X] [T2Space X] (hX : HC X) {U₁ U₂ K : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hK : IsCompact K) (hKU : K ⊆ U₁ ∪ U₂) :
  ∃ K₁ K₂ : Set X, IsCompact K₁ ∧ IsCompact K₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ K = K₁ ∪ K₂ := by
 classical
 have hloc : ∀ x : ↥K, ∃ W L : Set X, IsOpen W ∧ IsCompact L ∧ x.1 ∈ W ∧ W ⊆ L ∧ (if x.1 ∈ U₁ then L ⊆ U₁ else L ⊆ U₂) := fun x => by
  by_cases hx₁ : x.1 ∈ U₁
  ·obtain ⟨W, L, hW, hL, hxW, hWL, hLU⟩ := hX x.1 U₁ hU₁ hx₁
   exact ⟨W, L, hW, hL, hxW, hWL, by rw [if_pos hx₁]; exact hLU⟩
  ·have hx₂ : x.1 ∈ U₂ := (hKU x.2).resolve_left hx₁
   obtain ⟨W, L, hW, hL, hxW, hWL, hLU⟩ := hX x.1 U₂ hU₂ hx₂
   exact ⟨W, L, hW, hL, hxW, hWL, by rw [if_neg hx₁]; exact hLU⟩
 choose W L hW hL hxW hWL hLU using hloc
 obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover W hW fun x hx =>
  Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
 let F₁ := F.filter fun x : ↥K => x.1 ∈ U₁
 let F₂ := F.filter fun x : ↥K => x.1 ∉ U₁
 let L₁ : Set X := ⋃ x ∈ F₁, L x
 let L₂ : Set X := ⋃ x ∈ F₂, L x
 have hL₁c : IsCompact L₁ := F₁.isCompact_biUnion fun x _ => hL x
 have hL₂c : IsCompact L₂ := F₂.isCompact_biUnion fun x _ => hL x
 refine ⟨K ∩ L₁, K ∩ L₂, hK.inter_right hL₁c.isClosed, hK.inter_right hL₂c.isClosed, fun z hz => ?_, fun z hz => ?_, ?_⟩
 ·obtain ⟨x, hxF₁, hzL⟩ := Set.mem_iUnion₂.1 hz.2
  have hx₁ : x.1 ∈ U₁ := (Finset.mem_filter.1 hxF₁).2
  have hsub := hLU x; rw [if_pos hx₁] at hsub; exact hsub hzL
 ·obtain ⟨x, hxF₂, hzL⟩ := Set.mem_iUnion₂.1 hz.2
  have hx₁ : x.1 ∉ U₁ := (Finset.mem_filter.1 hxF₂).2
  have hsub := hLU x; rw [if_neg hx₁] at hsub; exact hsub hzL
 ·ext z; constructor
  ·intro hz
   obtain ⟨x, hxF, hzW⟩ := Set.mem_iUnion₂.1 (hFcov hz)
   by_cases hx₁ : x.1 ∈ U₁
   ·exact Or.inl ⟨hz, Set.mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hxF, hx₁⟩, hWL x hzW⟩⟩
   ·exact Or.inr ⟨hz, Set.mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hxF, hx₁⟩, hWL x hzW⟩⟩
  ·rintro (hz | hz) <;> exact hz.1
def cMS {X : Type} [TopologicalSpace X] (P : DC X) (U₁ U₂ : Set X) (k : ℕ) (A : Type) [AddCommGroup A] : CS P U₁ k A × CS P U₂ k A →+ CS P (U₁ ∪ U₂) k A := (cP0 P sUL k A).comp (AddMonoidHom.fst _ _) - (cP0 P sUR k A).comp (AddMonoidHom.snd _ _)
lemma cM1 {X : Type} [TopologicalSpace X] [T2Space X] (hX : HC X) (P : DC X) {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (k : ℕ) {A : Type} [AddCommGroup A] (β₁ : CS P U₁ k A) (β₂ : CS P U₂ k A) (h0 : cMS P U₁ U₂ k A (β₁, β₂) = 0) : ∃ α : CS P (U₁ ∩ U₂) k A, cP0 P sIL k A α = β₁ ∧ cP0 P sIR k A α = β₂ := by
 obtain ⟨K₁, hK₁, hK₁U, b₁, rfl⟩ := ce P U₁ k A β₁
 obtain ⟨K₂, hK₂, hK₂U, b₂, rfl⟩ := ce P U₂ k A β₂
 have hsub_eq : cMS P U₁ U₂ k A (cM P U₁ k A K₁ hK₁ hK₁U b₁, cM P U₂ k A K₂ hK₂ hK₂U b₂) = cM P (U₁ ∪ U₂) k A (K₁ ∪ K₂) (hK₁.union hK₂) (uSb (hK₁U.trans sUL) (hK₂U.trans sUR)) (rM P (cSC sUL) k A b₁ - rM P (cSC sUR) k A b₂) := by
  change cM P (U₁ ∪ U₂) k A K₁ hK₁ (hK₁U.trans sUL) b₁ - cM P (U₁ ∪ U₂) k A K₂ hK₂ (hK₂U.trans sUR) b₂ = _
  rw [sub_eq_add_neg, cMn]
  refine Quotient.sound ⟨⟨K₁ ∪ K₂, hK₁.union hK₂, uSb (hK₁U.trans sUL) (hK₂U.trans sUR)⟩, sRf, sRf, ?_⟩
  refine (rMs P sRf k A _).trans (Eq.trans ?_ (rMs P sRf k A _).symm)
  exact (congrArg _ (rMn P _ k A b₂)).trans (sub_eq_add_neg _ _).symm
 rw [hsub_eq, cMe] at h0
 obtain ⟨L, hL, hLU, hKL, hL0⟩ := h0
 obtain ⟨L₁, L₂, hL₁, hL₂, hL₁U, hL₂U, hLeq⟩ := csu hX hU₁ hU₂ hL hLU
 let M₁ : Set X := K₁ ∪ L₁
 let M₂ : Set X := K₂ ∪ L₂
 have hM₁ : IsCompact M₁ := hK₁.union hL₁
 have hM₂ : IsCompact M₂ := hK₂.union hL₂
 have hM₁U : M₁ ⊆ U₁ := uSb hK₁U hL₁U
 have hM₂U : M₂ ⊆ U₂ := uSb hK₂U hL₂U
 have hML : M₁ ∪ M₂ = L := Set.Subset.antisymm (uSb (uSb (sUL.trans hKL) (hLeq ▸ sUL)) (uSb (sUR.trans hKL) (hLeq ▸ sUR))) (hLeq ▸ Set.union_subset_union sUR sUR)
 have hmv : rMS P M₁ᶜ M₂ᶜ k A (rM P (cSC sUL) k A b₁, rM P (cSC sUL) k A b₂) = 0 := by
  change rM P sIL k A (rM P (cSC sUL) k A b₁) - rM P sIR k A (rM P (cSC sUL) k A b₂) = 0
  rw [rMc, rMc]
  have hinter : M₁ᶜ ∩ M₂ᶜ = Lᶜ := by rw [← Set.compl_union, hML]
  have hL0' : rM P (cSC (sUL.trans hKL)) k A b₁ - rM P (cSC
    (sUR.trans hKL)) k A b₂ = 0 := by
   rwa [map_sub, rMc, rMc] at hL0
  have hinc : M₁ᶜ ∩ M₂ᶜ ⊆ Lᶜ := hinter.le
  have := congrArg (rM P hinc k A) hL0'
  rwa [map_sub, map_zero, rMc, rMc] at this
 obtain ⟨a, ha⟩ := (rM8 P hM₁.isClosed.isOpen_compl hM₂.isClosed.isOpen_compl k _).1 hmv
 have hM12 : IsCompact (M₁ ∩ M₂) := hM₁.inter hM₂
 have hM12U : M₁ ∩ M₂ ⊆ U₁ ∩ U₂ := Set.inter_subset_inter hM₁U hM₂U
 have hcu : (M₁ ∩ M₂)ᶜ ⊆ M₁ᶜ ∪ M₂ᶜ := (Set.compl_inter M₁ M₂).le
 refine ⟨cM P (U₁ ∩ U₂) k A (M₁ ∩ M₂) hM12 hM12U (rM P hcu k A a), ?_, ?_⟩
 ·rw [cPm, cMm P U₁ k A hM12 hM₁ hM₁U sIL, cMm P U₁ k A hK₁ hM₁ hM₁U sUL, rMc]
  exact congrArg (cM P U₁ k A M₁ hM₁ hM₁U) (congrArg Prod.fst ha)
 ·rw [cPm, cMm P U₂ k A hM12 hM₂ hM₂U sIR, cMm P U₂ k A hK₂ hM₂ hM₂U sUL, rMc]
  exact congrArg (cM P U₂ k A M₂ hM₂ hM₂U) (congrArg Prod.snd ha)
lemma cMs {X : Type} [TopologicalSpace X] [T2Space X] (hX : HC X) (P : DC X) {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (k : ℕ) {A : Type} [AddCommGroup A] (hzero : ∀ γ : CS P (U₁ ∩ U₂) (k + 1) A, γ = 0) :
  Function.Surjective (cMS P U₁ U₂ k A) := by
 intro z
 obtain ⟨K, hK, hKU, c, rfl⟩ := ce P (U₁ ∪ U₂) k A z
 obtain ⟨K₁, K₂, hK₁, hK₂, hK₁U, hK₂U, hKeq⟩ := csu hX hU₁ hU₂ hK hKU
 have hK12 : IsCompact (K₁ ∩ K₂) := hK₁.inter hK₂
 have hK12U : K₁ ∩ K₂ ⊆ U₁ ∩ U₂ := Set.inter_subset_inter hK₁U hK₂U
 have hc_sub : K₁ᶜ ∩ K₂ᶜ ⊆ Kᶜ := by rw [← Set.compl_union, ← hKeq]
 let c₀ : RC0 P (K₁ᶜ ∩ K₂ᶜ) k A := rM P hc_sub k A c
 let d₀ : RC0 P (K₁ᶜ ∪ K₂ᶜ) (k + 1) A := rMD P hK₁.isClosed.isOpen_compl hK₂.isClosed.isOpen_compl k A c₀
 have hcu : (K₁ ∩ K₂)ᶜ ⊆ K₁ᶜ ∪ K₂ᶜ := (Set.compl_inter K₁ K₂).le
 have hd_zero : cM P (U₁ ∩ U₂) (k + 1) A (K₁ ∩ K₂) hK12 hK12U (rM P hcu (k + 1) A d₀) = 0 := hzero _
 obtain ⟨L, hL, hLU, hK12L, hLd0⟩ := (cMe P (U₁ ∩ U₂) (k + 1) A hK12 hK12U _).1 hd_zero
 let M₁ : Set X := K₁ ∪ L
 let M₂ : Set X := K₂ ∪ L
 have hM₁ : IsCompact M₁ := hK₁.union hL
 have hM₂ : IsCompact M₂ := hK₂.union hL
 have hM₁U : M₁ ⊆ U₁ := uSb hK₁U (hLU.trans sIL)
 have hM₂U : M₂ ⊆ U₂ := uSb hK₂U (hLU.trans sIR)
 have hM_inter : M₁ ∩ M₂ = L := Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ => by
   rcases hx1 with hx1 | hxL
   ·rcases hx2 with hx2 | hxL
    ·exact hK12L ⟨hx1, hx2⟩
    ·exact hxL
   ·exact hxL)
  (Set.subset_inter sUR sUR)
 have hKM : K ⊆ M₁ ∪ M₂ := hKeq ▸ Set.union_subset_union sUL sUL
 have hnat := rM5 (cmI X P) hM₁.isClosed.isOpen_compl hM₂.isClosed.isOpen_compl hK₁.isClosed.isOpen_compl hK₂.isClosed.isOpen_compl (fun _ hx => (cSC sUL) hx) (fun _ hx => (cSC sUL) hx) k A c₀
 have hMW : ∀ x ∈ M₁ᶜ ∩ M₂ᶜ, (cmI X P).base x ∈ K₁ᶜ ∩ K₂ᶜ := fun _ hx => ⟨(cSC sUL) hx.1, (cSC sUL) hx.2⟩
 have hdelM : rMD P hM₁.isClosed.isOpen_compl hM₂.isClosed.isOpen_compl k A
   (rP (cmI X P) hMW k A c₀) = 0 := by
  rw [← hnat]
  have hsubL : M₁ᶜ ∪ M₂ᶜ ⊆ Lᶜ := by rw [← Set.compl_inter, hM_inter]
  have hcomp : rM P (cSC hK12L) (k + 1) A
    (rM P hcu (k + 1) A d₀) = 0 := hLd0
  rw [rMc] at hcomp
  have hcomp2 := congrArg (rM P hsubL (k + 1) A) hcomp
  rw [map_zero, rMc] at hcomp2
  exact hcomp2
 obtain ⟨⟨b₁, b₂⟩, hb⟩ := (rM3 P hM₁.isClosed.isOpen_compl hM₂.isClosed.isOpen_compl k _).1 hdelM
 refine ⟨(cM P U₁ k A M₁ hM₁ hM₁U b₁, cM P U₂ k A M₂ hM₂ hM₂U b₂), ?_⟩
 have hMU : M₁ ∪ M₂ ⊆ U₁ ∪ U₂ := uSb (hM₁U.trans sUL) (hM₂U.trans sUR)
 have hM12c : (M₁ ∪ M₂)ᶜ ⊆ M₁ᶜ ∩ M₂ᶜ := (Set.compl_union M₁ M₂).le
 change cM P (U₁ ∪ U₂) k A M₁ hM₁ (hM₁U.trans sUL) b₁ - cM P (U₁ ∪ U₂) k A M₂ hM₂ (hM₂U.trans sUR) b₂ = _
 rw [cMm P (U₁ ∪ U₂) k A hM₁ (hM₁.union hM₂) hMU sUL, cMm P (U₁ ∪ U₂) k A hM₂ (hM₁.union hM₂) hMU sUR, sub_eq_add_neg, cMn, cMa, ← sub_eq_add_neg, cMm P (U₁ ∪ U₂) k A hK (hM₁.union hM₂) hMU hKM]
 refine congrArg (cM P (U₁ ∪ U₂) k A (M₁ ∪ M₂) (hM₁.union hM₂) hMU) ?_
 have hb' := congrArg (rM P hM12c k A) hb
 have hMWs : M₁ᶜ ∩ M₂ᶜ ⊆ K₁ᶜ ∩ K₂ᶜ := hMW
 change rM P hM12c k A (rM P sIL k A b₁ - rM P sIR k A b₂) = rM P hM12c k A (rM P hMWs k A (rM P hc_sub k A c)) at hb'
 rwa [map_sub, rMc, rMc, rMc, rMc] at hb'
lemma csm {X : Type} [TopologicalSpace X] {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) {K : Set X} (hK : IsCompact K)
  (hKU : K ⊆ ⋃ n, U n) : ∃ n, K ⊆ U n := by
 obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hKU
 refine ⟨s.sup id, fun x hx => ?_⟩
 obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.1 (hs hx)
 exact hmono (Finset.le_sup (f := id) his) hxi
lemma ci {X : Type} [TopologicalSpace X] (P : DC X) {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (k : ℕ) (A : Type) [AddCommGroup A] (x : CS P (⋃ n, U n) k A) :
  ∃ (n : ℕ) (y : CS P (U n) k A), cP0 P (Set.subset_iUnion U n) k A y = x := by
 obtain ⟨K, hK, hKU, α, rfl⟩ := ce P (⋃ n, U n) k A x
 obtain ⟨n, hKn⟩ := csm hU hmono hK hKU
 exact ⟨n, cM P (U n) k A K hK hKn α, rfl⟩
lemma ciU {X : Type} [TopologicalSpace X] (P : DC X) {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (k : ℕ) (A : Type) [AddCommGroup A] (n : ℕ) (y : CS P (U n) k A) (h0 : cP0 P (Set.subset_iUnion U n) k A y = 0) :
  ∃ (N : ℕ) (hN : n ≤ N), cP0 P (hmono hN) k A y = 0 := by
 obtain ⟨K, hK, hKn, α, rfl⟩ := ce P (U n) k A y
 obtain ⟨L, hL, hLU, hKL, hL0⟩ := (cMe P (⋃ m, U m) k A hK (hKn.trans (Set.subset_iUnion U n)) α).1 h0
 obtain ⟨M, hLM⟩ := csm hU hmono hL hLU
 refine ⟨max n M, le_max_left n M, ?_⟩
 rw [cPm, cMe]
 exact ⟨L, hL, hLM.trans (hmono (le_max_right n M)), hKL, hL0⟩
structure OC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (P : DC X) (Q : DC Y) (U : Set X) (V : Set Y) where
 hU : IsOpen U
 hV : IsOpen V
 homeo : ↥U ≃ₜ ↥V
 fwd : CM (dcR P U) (dcR Q V)
 bwd : CM (dcR Q V) (dcR P U)
 fwd_base : ∀ u : ↥U, fwd.base u = homeo u
 bwd_base : ∀ v : ↥V, bwd.base v = homeo.symm v
 bwd_fwd : ∀ e, bwd.total (fwd.total e) = e
 fwd_bwd : ∀ e, fwd.total (bwd.total e) = e
def OC.symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) : OC Q P V U where
 hU := E.hV
 hV := E.hU
 homeo := E.homeo.symm
 fwd := E.bwd
 bwd := E.fwd
 fwd_base := E.bwd_base
 bwd_base := E.fwd_base
 bwd_fwd := E.fwd_bwd
 fwd_bwd := E.bwd_fwd
def OC.pC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) (L : CSS Y V) : CSS X U := let L' : Set ↥V := Subtype.val ⁻¹' L.1
 have hL' : IsCompact L' := Topology.IsInducing.subtypeVal.isCompact_preimage' L.2.1 (by rw [Subtype.range_coe]; exact L.2.2)
 ⟨Subtype.val '' (E.homeo.symm '' L'), (hL'.image E.homeo.symm.continuous).image csv, fun _ ⟨u, _, hux⟩ => hux ▸ u.2⟩
lemma OC.mpC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) (L : CSS Y V) (u : ↥U) :
  u.1 ∈ (E.pC L).1 ↔ (E.fwd.base u).1 ∈ L.1 := by
 rw [E.fwd_base u]
 constructor
 ·rintro ⟨u', ⟨v, hv, rfl⟩, hu'⟩
  have : u = E.homeo.symm v := Subtype.ext hu'.symm
  rw [this, E.homeo.apply_symm_apply]; exact hv
 ·intro hv
  exact ⟨u, ⟨E.homeo u, hv, E.homeo.symm_apply_apply u⟩, rfl⟩
lemma sc {Z : Type} {U K : Set Z} (hKU : K ⊆ U) : U ∪ Kᶜ = Set.univ := Set.eq_univ_of_forall fun z => by
  by_cases hz : z ∈ K
  ·exact Or.inl (hKU hz)
  ·exact Or.inr hz
lemma OC.prM {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) {L₁ L₂ : CSS Y V} (hL : L₁.1 ⊆ L₂.1) (k : ℕ) (A : Type) [AddCommGroup A] (β : RC0 Q L₁.1ᶜ k A) :
  let K₁ := E.pC L₁
  let K₂ := E.pC L₂
  have hK : K₁.1 ⊆ K₂.1 := fun _ ⟨u, ⟨v, hv, huv⟩, hux⟩ => ⟨u, ⟨v, hL hv, huv⟩, hux⟩
  rM P (cSC hK) k A ((rE P E.hU K₁.2.1.isClosed.isOpen_compl (sc K₁.2.2) k A).symm
    (rP E.fwd (W₁ := Subtype.val ⁻¹' K₁.1ᶜ) (W₂ := Subtype.val ⁻¹' L₁.1ᶜ) (fun u hu hfu => hu ((E.mpC L₁ u).2 hfu)) k A (rE Q E.hV L₁.2.1.isClosed.isOpen_compl (sc L₁.2.2) k A β))) =
  (rE P E.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A).symm
   (rP E.fwd (W₁ := Subtype.val ⁻¹' K₂.1ᶜ) (W₂ := Subtype.val ⁻¹' L₂.1ᶜ) (fun u hu hfu => hu ((E.mpC L₂ u).2 hfu)) k A (rE Q E.hV L₂.2.1.isClosed.isOpen_compl (sc L₂.2.2) k A
     (rM Q (cSC hL) k A β))) := by
 intro K₁ K₂ hK
 apply (rE P E.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A).injective
 rw [AddEquiv.apply_symm_apply]
 have hcommP : ∀ γ : RC0 P K₁.1ᶜ k A, rE P E.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A (rM P (cSC hK) k A γ) = rP (cmI ↥U (dcR P U))
    (W₁ := Subtype.val ⁻¹' K₂.1ᶜ) (W₂ := Subtype.val ⁻¹' K₁.1ᶜ)
    (fun _ hx => (cSC hK) hx) k A
    (rE P E.hU K₁.2.1.isClosed.isOpen_compl (sc K₁.2.2) k A γ) :=
  fun γ =>
   (rPc (cmI X P) (dcM P U) _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U) (cmI ↥U (dcR P U)) _ _ k A γ).symm)
 rw [hcommP, AddEquiv.apply_symm_apply]
 refine (rPc E.fwd (cmI ↥U (dcR P U)) _ _ k A _).trans ?_
 refine (rPc (dcM Q V) (cmC E.fwd (cmI ↥U (dcR P U))) _ _ k A β).trans ?_
 symm
 refine (rPc (dcM Q V) E.fwd _ _ k A _).trans ?_
 refine (rPc (cmI Y Q) (cmC (dcM Q V) E.fwd) _ _ k A β).trans ?_
 exact rP0 (fun _ => rfl) _ _ k A β
def OC.cP {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) (k : ℕ) (A : Type) [AddCommGroup A] : CS Q V k A →+ CS P U k A where
 toFun := Quotient.lift (fun r =>
   let K := E.pC r.1
   cM P U k A K.1 K.2.1 K.2.2 ((rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A).symm
     (rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E.mpC r.1 u).2 hfu)) k A (rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A r.2))))
  fun r₁ r₂ ⟨L, h₁, h₂, he⟩ => Quotient.sound <| by
   refine ⟨E.pC L, fun _ ⟨u, ⟨v, hv, huv⟩, hux⟩ => ⟨u, ⟨v, h₁ hv, huv⟩, hux⟩, fun _ ⟨u, ⟨v, hv, huv⟩, hux⟩ => ⟨u, ⟨v, h₂ hv, huv⟩, hux⟩, ?_⟩
   rw [E.prM h₁ k A r₁.2, E.prM h₂ k A r₂.2, he]
 map_zero' := by
  let e0 : CSS Y V := ⟨∅, isCompact_empty, eSb V⟩
  let K0 := E.pC e0
  change cM P U k A K0.1 K0.2.1 K0.2.2 ((rE P E.hU _ _ k A).symm (rP E.fwd _ k A (rE Q E.hV _ _ k A 0))) = 0
  rw [map_zero, map_zero, map_zero, cMz]
 map_add' x y := Quotient.inductionOn₂ x y fun r₁ r₂ => by
  let L : CSS Y V := ⟨r₁.1.1 ∪ r₂.1.1, r₁.1.2.1.union r₂.1.2.1, uSb r₁.1.2.2 r₂.1.2.2⟩
  let K := E.pC L
  let a₁ := rM Q (cSC (Set.subset_union_left (s := r₁.1.1) (t := r₂.1.1))) k A r₁.2
  let a₂ := rM Q (cSC (Set.subset_union_right (s := r₁.1.1) (t := r₂.1.1))) k A r₂.2
  let eP := (rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A).symm
  let eQ := rE Q E.hV L.2.1.isClosed.isOpen_compl (sc L.2.2) k A
  let pF := rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' L.1ᶜ) (fun u hu hfu => hu ((E.mpC L u).2 hfu)) k A
  have hsplit : cM P U k A K.1 K.2.1 K.2.2 (eP (pF (eQ (a₁ + a₂)))) = cM P U k A K.1 K.2.1 K.2.2 (eP (pF (eQ a₁)) + eP (pF (eQ a₂))) := congrArg (cM P U k A K.1 K.2.1 K.2.2) (((congrArg eP ((congrArg pF (eQ.map_add a₁ a₂)).trans (pF.map_add _ _)))).trans (eP.map_add _ _))
  refine hsplit.trans ?_
  have hK₁ : (E.pC r₁.1).1 ⊆ K.1 := fun _ ⟨u, ⟨v, hv, huv⟩, hux⟩ => ⟨u, ⟨v, Or.inl hv, huv⟩, hux⟩
  have hK₂ : (E.pC r₂.1).1 ⊆ K.1 := fun _ ⟨u, ⟨v, hv, huv⟩, hux⟩ => ⟨u, ⟨v, Or.inr hv, huv⟩, hux⟩
  have hm1 := (E.prM (L₁ := r₁.1) (L₂ := L) sUL k A r₁.2).symm
  have hm2 := (E.prM (L₁ := r₂.1) (L₂ := L) sUR k A r₂.2).symm
  exact ((congrArg (cM P U k A K.1 K.2.1 K.2.2) (congrArg₂ (· + ·) hm1 hm2)).trans (cMa P U k A K.1 K.2.1 K.2.2 _ _).symm).trans (congrArg₂ (· + ·) (cMm P U k A (E.pC r₁.1).2.1 K.2.1 K.2.2 hK₁ _).symm (cMm P U k A (E.pC r₂.1).2.1 K.2.1 K.2.2 hK₂ _).symm)
lemma OC.cpS {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) (k : ℕ) (A : Type) [AddCommGroup A] (y : CS Q V k A) : E.symm.cP k A (E.cP k A y) = y := Quotient.inductionOn y fun r => by
  let K := E.pC r.1
  let L₂ := E.symm.pC K
  have hLeq : L₂.1 = r.1.1 := by
   ext z; constructor
   ·rintro ⟨_, ⟨u, huK, rfl⟩, rfl⟩
    have h1 : (E.fwd.base u).1 ∈ r.1.1 := (E.mpC r.1 u).1 huK
    rw [E.fwd_base] at h1; exact h1
   ·intro hz
    let v : ↥V := ⟨z, r.1.2.2 hz⟩
    refine ⟨v, ⟨E.homeo.symm v, (E.mpC r.1 _).2 ?_, E.homeo.apply_symm_apply v⟩, rfl⟩
    rw [E.fwd_base, E.homeo.apply_symm_apply]; exact hz
  refine Quotient.sound ⟨r.1, hLeq.le, sRf, ?_⟩
  rw [rMs]
  apply (rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A).injective
  have hcommQ : ∀ γ : RC0 Q L₂.1ᶜ k A, rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A (rM Q (cSC hLeq.le) k A γ) = rP (cmI ↥V (dcR Q V))
     (W₁ := Subtype.val ⁻¹' r.1.1ᶜ) (W₂ := Subtype.val ⁻¹' L₂.1ᶜ)
     (fun _ hx => (cSC hLeq.le) hx) k A
     (rE Q E.hV L₂.2.1.isClosed.isOpen_compl (sc L₂.2.2) k A
      γ) := fun γ =>
   (rPc (cmI Y Q) (dcM Q V) _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM Q V) (cmI ↥V (dcR Q V)) _ _ k A γ).symm)
  rw [hcommQ, AddEquiv.apply_symm_apply]
  let gQ := rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A r.2
  have hmid : rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A ((rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A).symm
     (rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E.mpC r.1 u).2 hfu)) k A gQ)) =
    rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E.mpC r.1 u).2 hfu)) k A gQ :=
   AddEquiv.apply_symm_apply _ _
  change rP (cmI ↥V (dcR Q V)) _ k A (rP E.symm.fwd _ k A _) = gQ
  rw [hmid]
  refine (rPc E.symm.fwd (cmI ↥V (dcR Q V)) _ _ k A _).trans ?_
  refine (rPc E.fwd (cmC E.symm.fwd (cmI ↥V (dcR Q V))) _ _ k A gQ).trans ?_
  exact (rP0 (F := cmC E.fwd (cmC E.symm.fwd (cmI ↥V (dcR Q V))))
   (G := cmI ↥V (dcR Q V)) (fun e => E.fwd_bwd e) _ _ k A gQ).trans
   (rPi _ _ k A gQ)
def OC.cE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) (k : ℕ) (A : Type) [AddCommGroup A] : CS Q V k A ≃+ CS P U k A :=
 {toFun := E.cP k A
  invFun := E.symm.cP k A
  left_inv := E.cpS k A
  right_inv := E.symm.cpS k A
  map_add' := (E.cP k A).map_add }
def OC.rO {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) {U' : Set X} (hU' : IsOpen U') (hsub : U' ⊆ U) : OC P Q U' (Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U'))) := let V' : Set Y := Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U'))
 have hU'open : IsOpen ((Subtype.val : ↥U → X) ⁻¹' U') := hU'.preimage csv
 have hV'open_sub : IsOpen (E.homeo '' ((Subtype.val : ↥U → X) ⁻¹' U')) := E.homeo.isOpenMap _ hU'open
 have hV' : IsOpen V' := E.hV.isOpenMap_subtype_val _ hV'open_sub
 have hVsub : V' ⊆ V := fun _ ⟨v, _, hv⟩ => hv ▸ v.2
 have hfwd_mem : ∀ u : ↥U', (E.homeo ⟨u.1, hsub u.2⟩).1 ∈ V' := fun u => ⟨E.homeo ⟨u.1, hsub u.2⟩, ⟨⟨u.1, hsub u.2⟩, u.2, rfl⟩, rfl⟩
 have hbwd_mem : ∀ v : ↥V', (E.homeo.symm ⟨v.1, hVsub v.2⟩).1 ∈ U' := fun v => by
  obtain ⟨v₀, ⟨u₀, hu₀, rfl⟩, hv₀⟩ := v.2
  have : (⟨v.1, hVsub v.2⟩ : ↥V) = E.homeo u₀ := Subtype.ext hv₀.symm
  rw [this, E.homeo.symm_apply_apply]; exact hu₀
 let incU : C(↥U', ↥U) := ⟨fun u => ⟨u.1, hsub u.2⟩, Continuous.subtype_mk csv _⟩
 let incV : C(↥V', ↥V) := ⟨fun v => ⟨v.1, hVsub v.2⟩, Continuous.subtype_mk csv _⟩
 let fBase : C(↥U', ↥V') := ⟨fun u => ⟨(E.homeo (incU u)).1, hfwd_mem u⟩, Continuous.subtype_mk (csv.comp (E.homeo.continuous.comp incU.continuous)) _⟩
 let gBase : C(↥V', ↥U') := ⟨fun v => ⟨(E.homeo.symm (incV v)).1, hbwd_mem v⟩, Continuous.subtype_mk (csv.comp (E.homeo.symm.continuous.comp incV.continuous)) _⟩
 {hU := hU'
  hV := hV'
  homeo :=
   {toFun := fBase
    invFun := gBase
    left_inv := fun u => Subtype.ext (congrArg (Subtype.val : ↥U → X) (E.homeo.symm_apply_apply (incU u)))
    right_inv := fun v => Subtype.ext (congrArg (Subtype.val : ↥V → Y) (E.homeo.apply_symm_apply (incV v)))
    continuous_toFun := fBase.continuous
    continuous_invFun := gBase.continuous }
  fwd :=
   {base := fBase
    total :=
     have hft : ∀ e : (dcR P U').Total, Q.proj (E.fwd.total ⟨e.1, hsub e.2⟩).1 ∈ V' := fun e => by
      have hp : Q.proj (E.fwd.total ⟨e.1, hsub e.2⟩).1 = (E.fwd.base ⟨P.proj e.1, hsub e.2⟩).1 := congrArg (Subtype.val : ↥V → Y) (E.fwd.proj_comp ⟨e.1, hsub e.2⟩)
      rw [hp, E.fwd_base]; exact hfwd_mem ⟨P.proj e.1, e.2⟩
     have hincP : Continuous (fun e : (dcR P U').Total =>
       (⟨e.1, hsub e.2⟩ : (dcR P U).Total)) :=
      Continuous.subtype_mk
       (csv (p := fun x : P.Total => P.proj x ∈ U'))
       fun e => hsub e.2
     ⟨fun e => ⟨(E.fwd.total ⟨e.1, hsub e.2⟩).1, hft e⟩, Continuous.subtype_mk (csv.comp (E.fwd.total.continuous.comp hincP)) hft⟩
    proj_comp := fun e => Subtype.ext <| by
     change Q.proj (E.fwd.total ⟨e.1, hsub e.2⟩).1 = (E.homeo ⟨P.proj e.1, hsub e.2⟩).1
     rw [← E.fwd_base]
     exact congrArg (Subtype.val : ↥V → Y) (E.fwd.proj_comp ⟨e.1, hsub e.2⟩)
    inv_comp := fun e => Subtype.ext (congrArg (Subtype.val : (dcR Q V).Total → Q.Total) (E.fwd.inv_comp ⟨e.1, hsub e.2⟩)) }
  bwd :=
   {base := gBase
    total :=
     have hbt : ∀ e : (dcR Q V').Total, P.proj (E.bwd.total ⟨e.1, hVsub e.2⟩).1 ∈ U' := fun e => by
      have hp : P.proj (E.bwd.total ⟨e.1, hVsub e.2⟩).1 = (E.bwd.base ⟨Q.proj e.1, hVsub e.2⟩).1 := congrArg (Subtype.val : ↥U → X) (E.bwd.proj_comp ⟨e.1, hVsub e.2⟩)
      rw [hp, E.bwd_base]; exact hbwd_mem ⟨Q.proj e.1, e.2⟩
     have hincQ : Continuous (fun e : (dcR Q V').Total =>
       (⟨e.1, hVsub e.2⟩ : (dcR Q V).Total)) :=
      Continuous.subtype_mk
       (csv (p := fun x : Q.Total => Q.proj x ∈ V'))
       fun e => hVsub e.2
     ⟨fun e => ⟨(E.bwd.total ⟨e.1, hVsub e.2⟩).1, hbt e⟩, Continuous.subtype_mk (csv.comp (E.bwd.total.continuous.comp hincQ)) hbt⟩
    proj_comp := fun e => Subtype.ext <| by
     change P.proj (E.bwd.total ⟨e.1, hVsub e.2⟩).1 = (E.homeo.symm ⟨Q.proj e.1, hVsub e.2⟩).1
     rw [← E.bwd_base]
     exact congrArg (Subtype.val : ↥U → X) (E.bwd.proj_comp ⟨e.1, hVsub e.2⟩)
    inv_comp := fun e => Subtype.ext (congrArg (Subtype.val : (dcR P U).Total → P.Total) (E.bwd.inv_comp ⟨e.1, hVsub e.2⟩)) }
  fwd_base := fun _ => rfl
  bwd_base := fun _ => rfl
  bwd_fwd := fun e => Subtype.ext (congrArg (Subtype.val : (dcR P U).Total → P.Total) (E.bwd_fwd ⟨e.1, hsub e.2⟩))
  fwd_bwd := fun e => Subtype.ext (congrArg (Subtype.val : (dcR Q V).Total → Q.Total) (E.fwd_bwd ⟨e.1, hVsub e.2⟩)) }
lemma OC.cpR {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) {U' : Set X} (hU' : IsOpen U') (hsub : U' ⊆ U) (k : ℕ) (A : Type) [AddCommGroup A] (y : CS Q (Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U'))) k A) :
  let hVsub : Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U')) ⊆ V := fun _ ⟨v, _, hv⟩ => hv ▸ v.2
  cP0 P hsub k A ((E.rO hU' hsub).cP k A y) = E.cP k A (cP0 Q hVsub k A y) :=
 Quotient.inductionOn y fun r => by
  intro hVsub
  let E' := E.rO hU' hsub
  let K' := E'.pC r.1
  let rV : CSS Y V := ⟨r.1.1, r.1.2.1, r.1.2.2.trans hVsub⟩
  let K := E.pC rV
  have hKeq : K'.1 = K.1 := by
   ext x; constructor
   ·rintro ⟨_, ⟨v', hv', rfl⟩, rfl⟩
    exact ⟨E.homeo.symm ⟨v'.1, hVsub v'.2⟩, ⟨⟨v'.1, hVsub v'.2⟩, hv', rfl⟩, rfl⟩
   ·rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : v.1 ∈ Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U')) := r.1.2.2 hv
    exact ⟨E'.homeo.symm ⟨v.1, hv'⟩, ⟨⟨v.1, hv'⟩, hv, rfl⟩, rfl⟩
  refine Quotient.sound ⟨K, hKeq.le, sRf, ?_⟩
  rw [rMs]
  let incU : CM (dcR P U') (dcR P U) :=
   {base := ⟨fun u => ⟨u.1, hsub u.2⟩, Continuous.subtype_mk csv _⟩
    total := ⟨fun e => ⟨e.1, hsub e.2⟩, Continuous.subtype_mk csv _⟩
    proj_comp := fun _ => rfl
    inv_comp := fun _ => rfl }
  apply (rE P E'.hU K.2.1.isClosed.isOpen_compl (sc (hKeq ▸ K'.2.2)) k A).injective
  have hc : ∀ γ : RC0 P K'.1ᶜ k A, rE P E'.hU K.2.1.isClosed.isOpen_compl (sc (hKeq ▸ K'.2.2)) k A (rM P (cSC hKeq.le) k A γ) = rP (cmI ↥U' (dcR P U'))
     (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' K'.1ᶜ)
     (fun _ hx => (cSC hKeq.le) hx) k A
     (rE P E'.hU K'.2.1.isClosed.isOpen_compl
      (sc K'.2.2) k A γ) := fun γ =>
   (rPc (cmI X P) (dcM P U') _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U') (cmI ↥U' (dcR P U')) _ _ k A γ).symm)
  have hfactor : ∀ γ : RC0 P K.1ᶜ k A, rE P E'.hU K.2.1.isClosed.isOpen_compl (sc (hKeq ▸ K'.2.2)) k A γ = rP incU (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' K.1ᶜ) (fun _ h => h) k A (rE P E.hU K.2.1.isClosed.isOpen_compl
      (sc K.2.2) k A γ) := fun γ =>
   (rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U) incU _ _ k A γ).symm
  let pL := rP E'.fwd (W₁ := Subtype.val ⁻¹' K'.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E'.mpC r.1 u).2 hfu)) k A (rE Q E'.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A r.2)
  let pR := rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' rV.1ᶜ) (fun u hu hfu => hu ((E.mpC rV u).2 hfu)) k A (rE Q E.hV rV.2.1.isClosed.isOpen_compl (sc rV.2.2) k A r.2)
  have hL1 := (hc ((rE P E'.hU K'.2.1.isClosed.isOpen_compl (sc K'.2.2) k A).symm pL)).trans (congrArg (rP (cmI ↥U' (dcR P U')) _ k A) (AddEquiv.apply_symm_apply _ pL))
  have hR1 := (hfactor ((rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A).symm pR)).trans (congrArg (rP incU _ k A) (AddEquiv.apply_symm_apply _ pR))
  refine hL1.trans (Eq.trans ?_ hR1.symm)
  refine (rPc E'.fwd (cmI ↥U' (dcR P U')) _ _ k A _).trans ?_
  refine (rPc (dcM Q _) (cmC E'.fwd (cmI ↥U' (dcR P U'))) _ _ k A r.2).trans ?_
  symm
  refine (rPc E.fwd incU
   (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' K.1ᶜ) (W₃ := Subtype.val ⁻¹' rV.1ᶜ)
   (fun _ h => h) (fun u hu hfu => hu ((E.mpC rV u).2 hfu)) k A _).trans ?_
  refine (rPc (dcM Q V) (cmC E.fwd incU)
   (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' rV.1ᶜ) (W₃ := rV.1ᶜ)
   (fun u hu hfu => hu ((E.mpC rV ⟨u.1, hsub u.2⟩).2 hfu))
   (fun _ h => h) k A r.2).trans ?_
  exact rP0 (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := r.1.1ᶜ) (fun _ => rfl) (fun u hu hfu => hu ((E.mpC rV ⟨u.1, hsub u.2⟩).2 hfu)) (fun u hu hfu => hu (hKeq ▸ (E'.mpC r.1 u).2 (by
     have he : (cmC (dcM Q V) (cmC E.fwd incU)).base u = (E'.fwd.base u).1 := congrArg Subtype.val (E.fwd_base ⟨u.1, hsub u.2⟩)
     exact he ▸ hfu))) k A r.2
lemma OC.cpC {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space X] [T2Space Y] [T2Space Z] {P : DC X} {Q : DC Y} {R : DC Z} {U : Set X} {V : Set Y} {W : Set Z} (E₁ : OC P Q U V) (E₂ : OC Q R V W) (k : ℕ) (A : Type) [AddCommGroup A] (z : CS R W k A) :
  let E₁₂ : OC P R U W :=
   {hU := E₁.hU
    hV := E₂.hV
    homeo := E₁.homeo.trans E₂.homeo
    fwd := cmC E₂.fwd E₁.fwd
    bwd := cmC E₁.bwd E₂.bwd
    fwd_base := fun u => (E₂.fwd_base _).trans (congrArg E₂.homeo (E₁.fwd_base u))
    bwd_base := fun w => (E₁.bwd_base _).trans (congrArg E₁.homeo.symm (E₂.bwd_base w))
    bwd_fwd := fun e => (congrArg E₁.bwd.total (E₂.bwd_fwd _)).trans (E₁.bwd_fwd e)
    fwd_bwd := fun e => (congrArg E₂.fwd.total (E₁.fwd_bwd _)).trans (E₂.fwd_bwd e) }
  E₁.cP k A (E₂.cP k A z) = E₁₂.cP k A z :=
 Quotient.inductionOn z fun r => by
  intro E₁₂
  let K₂ := E₂.pC r.1
  let K₁ := E₁.pC K₂
  let K₁₂ := E₁₂.pC r.1
  have hKeq : K₁.1 = K₁₂.1 := by
   ext x; constructor
   ·rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : (E₂.fwd.base v).1 ∈ r.1.1 := (E₂.mpC r.1 v).1 hv
    rw [E₂.fwd_base] at h1
    exact ⟨E₁.homeo.symm v, ⟨E₂.homeo v, h1, congrArg E₁.homeo.symm (E₂.homeo.symm_apply_apply v)⟩, rfl⟩
   ·rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨E₁.homeo.symm (E₂.homeo.symm w), ⟨E₂.homeo.symm w, (E₂.mpC r.1 _).2 ?_, rfl⟩, rfl⟩
    rw [E₂.fwd_base, E₂.homeo.apply_symm_apply]; exact hw
  refine Quotient.sound ⟨K₁₂, hKeq.le, sRf, ?_⟩
  rw [rMs]
  apply (rE P E₁.hU K₁₂.2.1.isClosed.isOpen_compl (sc K₁₂.2.2) k A).injective
  let gR := rE R E₂.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A r.2
  let p2 := rP E₂.fwd (W₁ := Subtype.val ⁻¹' K₂.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun v hv hfv => hv ((E₂.mpC r.1 v).2 hfv)) k A gR
  let s2 := (rE Q E₂.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A).symm p2
  let p1 := rP E₁.fwd (W₁ := Subtype.val ⁻¹' K₁.1ᶜ) (W₂ := Subtype.val ⁻¹' K₂.1ᶜ) (fun u hu hfu => hu ((E₁.mpC K₂ u).2 hfu)) k A (rE Q E₁.hV K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A s2)
  let p12 := rP E₁₂.fwd (W₁ := Subtype.val ⁻¹' K₁₂.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E₁₂.mpC r.1 u).2 hfu)) k A gR
  have hc : ∀ γ : RC0 P K₁.1ᶜ k A, rE P E₁.hU K₁₂.2.1.isClosed.isOpen_compl (sc K₁₂.2.2) k A (rM P (cSC hKeq.le) k A γ) = rP (cmI ↥U (dcR P U))
     (W₁ := Subtype.val ⁻¹' K₁₂.1ᶜ) (W₂ := Subtype.val ⁻¹' K₁.1ᶜ)
     (fun _ hx => (cSC hKeq.le) hx) k A
     (rE P E₁.hU K₁.2.1.isClosed.isOpen_compl
      (sc K₁.2.2) k A γ) := fun γ =>
   (rPc (cmI X P) (dcM P U) _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U) (cmI ↥U (dcR P U)) _ _ k A γ).symm)
  refine ((hc _).trans (congrArg (rP (cmI ↥U (dcR P U)) _ k A) ((AddEquiv.apply_symm_apply _ p1).trans (congrArg (rP E₁.fwd _ k A) (AddEquiv.apply_symm_apply _ p2))))).trans (Eq.trans ?_ (AddEquiv.apply_symm_apply _ p12).symm)
  refine (rPc E₁.fwd (cmI ↥U (dcR P U)) _ _ k A p2).trans ?_
  refine (rPc E₂.fwd (cmC E₁.fwd (cmI ↥U (dcR P U))) _ _ k A gR).trans ?_
  exact rP0 (fun _ => rfl) _ _ k A gR
lemma OC.cpG {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E₁ E₂ : OC P Q U V) (ht : ∀ e, E₁.fwd.total e = E₂.fwd.total e) (hb : ∀ v, E₁.homeo.symm v = E₂.homeo.symm v) (k : ℕ) (A : Type) [AddCommGroup A] (y : CS Q V k A) : E₁.cP k A y = E₂.cP k A y := Quotient.inductionOn y fun r => by
  let K₁ := E₁.pC r.1
  let K₂ := E₂.pC r.1
  have hKeq : K₁.1 = K₂.1 := by
   ext x; constructor
   ·rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨E₂.homeo.symm v, ⟨v, hv, rfl⟩, by rw [hb v]⟩
   ·rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨E₁.homeo.symm v, ⟨v, hv, rfl⟩, by rw [hb v]⟩
  refine Quotient.sound ⟨K₂, hKeq.le, sRf, ?_⟩
  rw [rMs]
  apply (rE P E₁.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A).injective
  have hc : ∀ γ : RC0 P K₁.1ᶜ k A, rE P E₁.hU K₂.2.1.isClosed.isOpen_compl (sc K₂.2.2) k A (rM P (cSC hKeq.le) k A γ) = rP (cmI ↥U (dcR P U))
     (W₁ := Subtype.val ⁻¹' K₂.1ᶜ) (W₂ := Subtype.val ⁻¹' K₁.1ᶜ)
     (fun _ hx => (cSC hKeq.le) hx) k A
     (rE P E₁.hU K₁.2.1.isClosed.isOpen_compl
      (sc K₁.2.2) k A γ) := fun γ =>
   (rPc (cmI X P) (dcM P U) _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U) (cmI ↥U (dcR P U)) _ _ k A γ).symm)
  rw [hc, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  refine (rPc E₁.fwd (cmI ↥U (dcR P U)) _ _ k A _).trans ?_
  exact rP0 (fun e => ht e) _ _ k A _
lemma OC.cpF {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (k : ℕ) (y : CS Q V k A) : cC P U φ k (E.cP k A y) = E.cP k B (cC Q V φ k y) := Quotient.inductionOn y fun r => Quotient.sound <| by
  let K := E.pC r.1
  refine ⟨K, sRf, sRf, ?_⟩
  apply (rMs P sRf k B _).trans
  refine Eq.trans ?_ (rMs P sRf k B _).symm
  apply (rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k B).injective
  let pA := rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E.mpC r.1 u).2 hfu)) k A (rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k A r.2)
  let pB := rP E.fwd (W₁ := Subtype.val ⁻¹' K.1ᶜ) (W₂ := Subtype.val ⁻¹' r.1.1ᶜ) (fun u hu hfu => hu ((E.mpC r.1 u).2 hfu)) k B (rE Q E.hV r.1.2.1.isClosed.isOpen_compl (sc r.1.2.2) k B (rCM Q r.1.1ᶜ φ k r.2))
  refine ((rP1 (dcM P U) (fun _ h => h) φ k _).symm.trans (congrArg (rCM _ _ φ k) (AddEquiv.apply_symm_apply (rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k A) pA))).trans (Eq.trans ?_ (AddEquiv.apply_symm_apply (rE P E.hU K.2.1.isClosed.isOpen_compl (sc K.2.2) k B) pB).symm)
  refine (rP1 E.fwd _ φ k _).trans (congrArg (rP E.fwd _ k B) ?_)
  exact rP1 (dcM Q V) (fun _ h => h) φ k r.2
structure LP (X : Type) [TopologicalSpace X] [T2Space X] (P : DC X) (d : ℕ) where
 hnbhd : HC X
 pt : ∀ (U : Set X), IsOpen U → ∀ p, p ∈ U → ∀ (A : Type) [AddCommGroup A], A →+ CS P U d A
 pt_push : ∀ {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h : U₁ ⊆ U₂) (p : X) (hp : p ∈ U₁) (A : Type) [AddCommGroup A] (a : A), cP0 P h d A (pt U₁ hU₁ p hp A a) = pt U₂ hU₂ p (h hp) A a
 pt_loc : ∀ (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U), ∃ (W : Set X), IsOpen W ∧ p ∈ W ∧ ∃ hWU : W ⊆ U, ∀ q (hq : q ∈ W) (A : Type) [AddCommGroup A] (a : A), pt U hU q (hWU hq) A a = pt U hU p hp A a
 pt_coeff : ∀ (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (a : A), cC P U φ d (pt U hU p hp A a) = pt U hU p hp B (φ a)
lemma LP.peC {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) {U : Set X} (hU : IsOpen U) {p q : X} (hp : p ∈ U) (hq : q ∈ U) (hcomp : connectedComponentIn U q = connectedComponentIn U p) (A : Type) [AddCommGroup A] (a : A) :
  D.pt U hU q hq A a = D.pt U hU p hp A a := by
 let C : Set X := connectedComponentIn U p
 have hCU : C ⊆ U := connectedComponentIn_subset U p
 have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
 have hpC : p ∈ C := mem_connectedComponentIn hp
 have hqC : q ∈ C := by
  change q ∈ connectedComponentIn U p; rw [← hcomp]; exact mem_connectedComponentIn hq
 let O₁ : Set X := { z | ∃ (W : Set X), IsOpen W ∧ z ∈ W ∧ ∃ hWU : W ⊆ U, ∀ w (hw : w ∈ W), D.pt U hU w (hWU hw) A a = D.pt U hU p hp A a }
 let O₂ : Set X := { z | ∃ (W : Set X), IsOpen W ∧ z ∈ W ∧ ∃ hWU : W ⊆ U, ∀ w (hw : w ∈ W), D.pt U hU w (hWU hw) A a ≠ D.pt U hU p hp A a }
 have hO₁ : IsOpen O₁ := isOpen_iff_mem_nhds.2 fun z ⟨W, hW, hzW, hWU, hWeq⟩ =>
  mem_of_superset (hW.mem_nhds hzW) fun z' hz' => ⟨W, hW, hz', hWU, hWeq⟩
 have hO₂ : IsOpen O₂ := isOpen_iff_mem_nhds.2 fun z ⟨W, hW, hzW, hWU, hWne⟩ =>
  mem_of_superset (hW.mem_nhds hzW) fun z' hz' => ⟨W, hW, hz', hWU, hWne⟩
 have hcov : C ⊆ O₁ ∪ O₂ := fun z hzC => by
  obtain ⟨W, hW, hzW, hWU, hWloc⟩ := D.pt_loc U hU z (hCU hzC)
  by_cases he : D.pt U hU z (hCU hzC) A a = D.pt U hU p hp A a
  ·exact Or.inl ⟨W, hW, hzW, hWU, fun w hw => (hWloc w hw A a).trans he⟩
  ·exact Or.inr ⟨W, hW, hzW, hWU, fun w hw h => he ((hWloc w hw A a).symm.trans h)⟩
 have hpO₁ : p ∈ C ∩ O₁ := ⟨hpC, by
  obtain ⟨W, hW, hpW, hWU, hWloc⟩ := D.pt_loc U hU p hp
  exact ⟨W, hW, hpW, hWU, fun w hw => hWloc w hw A a⟩⟩
 by_contra hne
 have hqO₂ : q ∈ C ∩ O₂ := ⟨hqC, by
  obtain ⟨W, hW, hqW, hWU, hWloc⟩ := D.pt_loc U hU q hq
  exact ⟨W, hW, hqW, hWU, fun w hw h => hne ((hWloc w hw A a).symm.trans h)⟩⟩
 obtain ⟨z, _, ⟨_, _, hz1, _, h1⟩, ⟨_, _, hz2, _, h2⟩⟩ := hCconn O₁ O₂ hO₁ hO₂ hcov ⟨p, hpO₁⟩ ⟨q, hqO₂⟩
 exact h2 z hz2 (h1 z hz1)
def CC (X : Type) [TopologicalSpace X] (U : Set X) : Type :=
 {C : Set X // ∃ p ∈ U, C = connectedComponentIn U p }
def ccOf {X : Type} [TopologicalSpace X] (U : Set X) {p : X} (hp : p ∈ U) : CC X U := ⟨connectedComponentIn U p, p, hp, rfl⟩
lemma cOe {X : Type} [TopologicalSpace X] {U : Set X} {C : CC X U}
  {p : X} (hp : p ∈ U) (hpC : p ∈ C.1) : ccOf U hp = C := by
 obtain ⟨q, _, hC⟩ := C.2
 have hpq : p ∈ connectedComponentIn U q := by rwa [← hC]
 exact Subtype.ext ((connectedComponentIn_eq hpq).symm.trans hC.symm)
def cM0 {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X} (h : U₁ ⊆ U₂) (C : CC X U₁) : CC X U₂ := ccOf U₂ (h C.2.choose_spec.1)
lemma cMc {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X} (h : U₁ ⊆ U₂)
  {p : X} (hp : p ∈ U₁) : cM0 h (ccOf U₁ hp) = ccOf U₂ (h hp) := by
 let C : CC X U₁ := ccOf U₁ hp
 have hqeq : connectedComponentIn U₁ p = connectedComponentIn U₁ C.2.choose := C.2.choose_spec.2
 have hq : C.2.choose ∈ connectedComponentIn U₁ p := hqeq.symm ▸ mem_connectedComponentIn C.2.choose_spec.1
 have hq2 : C.2.choose ∈ connectedComponentIn U₂ p := connectedComponentIn_mono p h hq
 exact Subtype.ext (connectedComponentIn_eq hq2).symm
lemma cM2 {X : Type} [TopologicalSpace X] {U₁ U₂ U₃ : Set X} (h₁ : U₁ ⊆ U₂) (h₂ : U₂ ⊆ U₃) (C : CC X U₁) :
  cM0 h₂ (cM0 h₁ C) = cM0 (h₁.trans h₂) C := by
 have hC : C = ccOf U₁ C.2.choose_spec.1 := Subtype.ext C.2.choose_spec.2
 conv_lhs => rw [hC, cMc, cMc]
 conv_rhs => rw [hC, cMc]
def LP.cEv {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) (U : Set X) (hU : IsOpen U) (A : Type) [AddCommGroup A] : (CC X U →₀ A) →+ CS P U d A := Finsupp.liftAddHom fun C => D.pt U hU C.2.choose C.2.choose_spec.1 A
lemma LP.ceS {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) (U : Set X) (hU : IsOpen U) {p : X} (hp : p ∈ U) (A : Type) [AddCommGroup A] (a : A) :
  D.cEv U hU A (Finsupp.single (ccOf U hp) a) = D.pt U hU p hp A a := by
 classical
 simp only [LP.cEv, Finsupp.liftAddHom_apply_single]
 exact D.peC hU _ _ (ccOf U hp).2.choose_spec.2.symm A a
lemma LP.ceP {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h : U₁ ⊆ U₂) (A : Type) [AddCommGroup A] (f : CC X U₁ →₀ A) : cP0 P h d A (D.cEv U₁ hU₁ A f) = D.cEv U₂ hU₂ A (f.mapDomain (cM0 h)) := by
 classical
 refine Finsupp.induction f (by rw [map_zero, map_zero, Finsupp.mapDomain_zero, map_zero])
  fun C a g _ _ ih => ?_
 rw [map_add, map_add, Finsupp.mapDomain_add, map_add, ih, Finsupp.mapDomain_single]
 have hC : C = ccOf U₁ C.2.choose_spec.1 := Subtype.ext C.2.choose_spec.2
 conv_lhs => rw [hC, D.ceS, D.pt_push hU₁ hU₂ h]
 conv_rhs => rw [hC, cMc, D.ceS]
lemma LP.ceF {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) (U : Set X) (hU : IsOpen U) {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (f : CC X U →₀ A) : cC P U φ d (D.cEv U hU A f) = D.cEv U hU B (f.mapRange φ φ.map_zero) := by
 classical
 refine Finsupp.induction f (by
   rw [map_zero, map_zero, show Finsupp.mapRange φ φ.map_zero (0 : CC X U →₀ A) = 0 from Finsupp.mapRange_zero, map_zero])
  fun C a g _ _ ih => ?_
 rw [map_add, map_add, Finsupp.mapRange_add φ.map_add, map_add, ih, Finsupp.mapRange_single]
 congr 1
 simp only [LP.cEv, Finsupp.liftAddHom_apply_single]
 exact D.pt_coeff U hU C.2.choose C.2.choose_spec.1 φ a
def LP.GO {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) (U : Set X) : Prop := ∃ hU : IsOpen U, (∀ k, d < k → ∀ (A : Type) [AddCommGroup A] (α : CS P U k A), α = 0) ∧ (∀ (A : Type) [AddCommGroup A], Function.Bijective (D.cEv U hU A))
lemma LP.go0 {X : Type} [TopologicalSpace X] [T2Space X]
  {P : DC X} {d : ℕ} (D : LP X P d) : D.GO ∅ := by
 refine ⟨isOpen_empty, fun k _ A _ α => ?_, fun A _ => ⟨fun f g _ => ?_, fun α => ?_⟩⟩
 ·obtain ⟨K, hK, hKU, a, rfl⟩ := ce P ∅ k A α
  have hKe : K = ∅ := Set.subset_empty_iff.1 hKU
  subst hKe
  have ha0 : rM P (by simp : (Set.univ : Set X) ⊆ (∅ : Set X)ᶜ) k A a = 0 :=
   rCu P k _
  have : a = 0 := by
   have h1 := congrArg (rM P (by simp : (∅ : Set X)ᶜ ⊆ Set.univ) k A) ha0
   rwa [map_zero, rMc, rMs] at h1
  rw [this, cMz]
 ·ext C; exact False.elim C.2.choose_spec.1
 ·refine ⟨0, (map_zero _).trans ?_⟩
  obtain ⟨K, hK, hKU, a, rfl⟩ := ce P ∅ d A α
  have hKe : K = ∅ := Set.subset_empty_iff.1 hKU
  subst hKe
  have ha0 : rM P (by simp : (Set.univ : Set X) ⊆ (∅ : Set X)ᶜ) d A a = 0 :=
   rCu P d _
  have : a = 0 := by
   have h1 := congrArg (rM P (by simp : (∅ : Set X)ᶜ ⊆ Set.univ) d A) ha0
   rwa [map_zero, rMc, rMs] at h1
  rw [this, cMz]
lemma LP.goU {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) {U₁ U₂ : Set X} (h₁ : D.GO U₁) (h₂ : D.GO U₂) (h₁₂ : D.GO (U₁ ∩ U₂)) :
  D.GO (U₁ ∪ U₂) := by
 classical
 obtain ⟨hU₁, hhi₁, hbij₁⟩ := h₁
 obtain ⟨hU₂, hhi₂, hbij₂⟩ := h₂
 obtain ⟨hU₁₂, hhi₁₂, hbij₁₂⟩ := h₁₂
 have hU : IsOpen (U₁ ∪ U₂) := hU₁.union hU₂
 refine ⟨hU, fun k hk A _ α => ?_, fun A _ => ⟨?_, ?_⟩⟩
 ·obtain ⟨⟨β₁, β₂⟩, rfl⟩ := cMs D.hnbhd P hU₁ hU₂ k (hhi₁₂ (k + 1) (by omega) A) α
  rw [hhi₁ k hk A β₁, hhi₂ k hk A β₂]
  exact map_zero (cMS P U₁ U₂ k A)
 ·suffices hker : ∀ g : CC X (U₁ ∪ U₂) →₀ A, D.cEv (U₁ ∪ U₂) hU A g = 0 → g = 0 by
   intro g₁ g₂ he
   exact sub_eq_zero.1 (hker (g₁ - g₂) (by rw [map_sub, he, sub_self]))
  intro g hg
  let j₁ := cM0 (Set.subset_union_left (s := U₁) (t := U₂))
  let j₂ := cM0 (Set.subset_union_right (s := U₁) (t := U₂))
  let i₁ := cM0 (Set.inter_subset_left (s := U₁) (t := U₂))
  let i₂ := cM0 (Set.inter_subset_right (s := U₁) (t := U₂))
  let f₁ : CC X U₁ →₀ A := g.sum fun C a =>
   if hp1 : C.2.choose ∈ U₁ then Finsupp.single (ccOf U₁ hp1) a else 0
  let f₂ : CC X U₂ →₀ A := g.sum fun C a =>
   if hp1 : C.2.choose ∈ U₁ then 0
   else Finsupp.single (ccOf U₂ (C.2.choose_spec.1.resolve_left hp1)) (-a)
  have hfg : f₁.mapDomain j₁ - f₂.mapDomain j₂ = g := by
   have hterm : ∀ (C : CC X (U₁ ∪ U₂)) (a : A), Finsupp.mapDomain j₁ (if hp1 : C.2.choose ∈ U₁ then Finsupp.single (ccOf U₁ hp1) a else 0) - Finsupp.mapDomain j₂ (if hp1 : C.2.choose ∈ U₁ then 0 else Finsupp.single (ccOf U₂ (C.2.choose_spec.1.resolve_left hp1)) (-a)) = Finsupp.single C a := fun C a => by
    have hC : C = ccOf (U₁ ∪ U₂) C.2.choose_spec.1 := Subtype.ext C.2.choose_spec.2
    by_cases hp1 : C.2.choose ∈ U₁
    ·rw [dif_pos hp1, dif_pos hp1, Finsupp.mapDomain_zero, sub_zero, Finsupp.mapDomain_single]
     dsimp only [j₁]; rw [cMc]; exact congrArg (fun z => Finsupp.single z a) hC.symm
    ·rw [dif_neg hp1, dif_neg hp1, Finsupp.mapDomain_zero, zero_sub, Finsupp.mapDomain_single, Finsupp.single_neg, neg_neg]
     dsimp only [j₂]; rw [cMc]; exact congrArg (fun z => Finsupp.single z a) hC.symm
   change (Finsupp.mapDomain.addMonoidHom j₁) (∑ C ∈ g.support, _) - (Finsupp.mapDomain.addMonoidHom j₂) (∑ C ∈ g.support, _) = g
   rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
   conv_rhs => rw [← Finsupp.sum_single g]
   exact Finset.sum_congr rfl fun C _ => hterm C (g C)
  have hmv0 : cMS P U₁ U₂ d A
    (D.cEv U₁ hU₁ A f₁, D.cEv U₂ hU₂ A f₂) = 0 := by
   change cP0 P sUL d A (D.cEv U₁ hU₁ A f₁) - cP0 P sUR d A (D.cEv U₂ hU₂ A f₂) = 0
   rw [D.ceP hU₁ hU sUL A f₁, D.ceP hU₂ hU sUR A f₂, ← map_sub, hfg, hg]
  obtain ⟨α, hα₁, hα₂⟩ := cM1 D.hnbhd P hU₁ hU₂ d _ _ hmv0
  obtain ⟨f₀, rfl⟩ := (hbij₁₂ A).2 α
  rw [D.ceP hU₁₂ hU₁] at hα₁
  rw [D.ceP hU₁₂ hU₂] at hα₂
  have hf₁ : f₁ = f₀.mapDomain i₁ := ((hbij₁ A).1 hα₁).symm
  have hf₂ : f₂ = f₀.mapDomain i₂ := ((hbij₂ A).1 hα₂).symm
  rw [← hfg, hf₁, hf₂, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have hji : j₁ ∘ i₁ = j₂ ∘ i₂ := funext fun C =>
   (cM2 sIL sUL C).trans (cM2 sIR sUR C).symm
  rw [hji, sub_self]
 ·intro z
  obtain ⟨⟨β₁, β₂⟩, rfl⟩ := cMs D.hnbhd P hU₁ hU₂ d (hhi₁₂ (d + 1) (by omega) A) z
  obtain ⟨f₁, rfl⟩ := (hbij₁ A).2 β₁
  obtain ⟨f₂, rfl⟩ := (hbij₂ A).2 β₂
  refine ⟨f₁.mapDomain (cM0 sUL) - f₂.mapDomain (cM0 sUR), ?_⟩
  rw [map_sub, ← D.ceP hU₁ hU sUL A f₁, ← D.ceP hU₂ hU sUR A f₂]; rfl
lemma LP.goI {X : Type} [TopologicalSpace X] [T2Space X] {P : DC X} {d : ℕ} (D : LP X P d) {U : ℕ → Set X} (hgood : ∀ n, D.GO (U n)) (hmono : Monotone U) :
  D.GO (⋃ n, U n) := by
 classical
 have hU : ∀ n, IsOpen (U n) := fun n => (hgood n).1
 have hUall : IsOpen (⋃ n, U n) := isOpen_iUnion hU
 refine ⟨hUall, fun k hk A _ α => ?_, fun A _ => ⟨?_, ?_⟩⟩
 ·obtain ⟨n, y, rfl⟩ := ci P hU hmono k A α
  rw [(hgood n).2.1 k hk A y, map_zero]
 ·suffices hker : ∀ g : CC X (⋃ n, U n) →₀ A, D.cEv (⋃ n, U n) hUall A g = 0 → g = 0 by
   intro g₁ g₂ he
   exact sub_eq_zero.1 (hker (g₁ - g₂) (by rw [map_sub, he, sub_self]))
  intro g hg
  have hidx : ∀ C : CC X (⋃ n, U n), ∃ n, C.2.choose ∈ U n := fun C => Set.mem_iUnion.1 C.2.choose_spec.1
  choose idx hidx_mem using hidx
  let n₀ : ℕ := g.support.sup idx
  have hmem₀ : ∀ C ∈ g.support, C.2.choose ∈ U n₀ := fun C hC =>
   hmono (Finset.le_sup hC) (hidx_mem C)
  let f : CC X (U n₀) →₀ A := g.support.attach.sum fun C => Finsupp.single (ccOf (U n₀) (hmem₀ C.1 C.2)) (g C.1)
  have hfg : f.mapDomain (cM0 (Set.subset_iUnion U n₀)) = g := by
   change (Finsupp.mapDomain.addMonoidHom (cM0 (Set.subset_iUnion U n₀))) (∑ C ∈ g.support.attach, Finsupp.single (ccOf (U n₀) (hmem₀ C.1 C.2)) (g C.1)) = g
   rw [map_sum]
   conv_rhs => rw [← Finsupp.sum_single g]
   dsimp [Finsupp.sum]
   rw [← Finset.sum_attach g.support]
   refine Finset.sum_congr rfl fun C _ => ?_
   change Finsupp.mapDomain _ _ = _
   rw [Finsupp.mapDomain_single, cMc]
   have hC : C.1 = ccOf (⋃ n, U n) C.1.2.choose_spec.1 := Subtype.ext C.1.2.choose_spec.2
   congr 1; exact hC.symm
  have hpush0 : cP0 P (Set.subset_iUnion U n₀) d A
    (D.cEv (U n₀) (hU n₀) A f) = 0 := by
   rw [D.ceP (hU n₀) hUall, hfg, hg]
  obtain ⟨N, hN, hN0⟩ := ciU P hU hmono d A n₀ _ hpush0
  rw [D.ceP (hU n₀) (hU N)] at hN0
  have hfN : f.mapDomain (cM0 (hmono hN)) = 0 := ((hgood N).2.2 A).1 (hN0.trans (map_zero _).symm)
  rw [← hfg]
  have hcc : cM0 (Set.subset_iUnion U n₀) = cM0 (Set.subset_iUnion U N) ∘ cM0 (hmono hN) := funext fun C => (cM2 _ _ C).symm
  rw [hcc, Finsupp.mapDomain_comp, hfN, Finsupp.mapDomain_zero]
 ·intro z
  obtain ⟨n, y, rfl⟩ := ci P hU hmono d A z
  obtain ⟨f, rfl⟩ := ((hgood n).2.2 A).2 y
  exact ⟨f.mapDomain (cM0 (Set.subset_iUnion U n)), (D.ceP (hU n) hUall _ A f).symm⟩
lemma LP.goE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {d : ℕ} (DX : LP X P d) (DY : LP Y Q d) {U : Set X} {V : Set Y} (E : OC P Q U V) (hpt : ∀ (u : ↥U) (A : Type) [AddCommGroup A] (a : A), E.cP d A (DY.pt V E.hV (E.homeo u).1 (E.homeo u).2 A a) = DX.pt U E.hU u.1 u.2 A a)
  (hgood : DY.GO V) : DX.GO U := by
 classical
 obtain ⟨_, hhi, hbij⟩ := hgood
 have hcomp_iff : ∀ u₁ u₂ : ↥U, connectedComponentIn U u₁.1 = connectedComponentIn U u₂.1 ↔ connectedComponentIn V (E.homeo u₁).1 = connectedComponentIn V (E.homeo u₂).1 := by
  have hsub : ∀ {Z : Type} [TopologicalSpace Z] (S : Set Z) (s₁ s₂ : ↥S), connectedComponentIn S s₁.1 = connectedComponentIn S s₂.1 ↔ connectedComponent s₁ = connectedComponent s₂ := by
   intro Z _ S s₁ s₂
   rw [connectedComponentIn_eq_image s₁.2, connectedComponentIn_eq_image s₂.2]
   exact ⟨fun h => Set.image_injective.2 Subtype.val_injective h, congrArg (Set.image Subtype.val)⟩
  intro u₁ u₂
  rw [hsub U u₁ u₂, hsub V (E.homeo u₁) (E.homeo u₂)]
  constructor
  ·intro h
   have h1 : E.homeo u₁ ∈ E.homeo '' connectedComponent u₂ := ⟨u₁, h ▸ mem_connectedComponent, rfl⟩
   exact (connectedComponent_eq ((isPreconnected_connectedComponent.image E.homeo E.homeo.continuous.continuousOn).subset_connectedComponent ⟨u₂, mem_connectedComponent, rfl⟩ h1)).symm
  ·intro h
   have h1 : E.homeo.symm (E.homeo u₁) ∈ E.homeo.symm '' connectedComponent (E.homeo u₂) := ⟨E.homeo u₁, h ▸ mem_connectedComponent, rfl⟩
   rw [E.homeo.symm_apply_apply] at h1
   exact (connectedComponent_eq ((isPreconnected_connectedComponent.image E.homeo.symm E.homeo.symm.continuous.continuousOn).subset_connectedComponent ⟨E.homeo u₂, mem_connectedComponent, E.homeo.symm_apply_apply u₂⟩ h1)).symm
 let eCC : CC X U ≃ CC Y V :=
  {toFun := fun C =>
    let u : ↥U := ⟨C.2.choose, C.2.choose_spec.1⟩
    ccOf V (E.homeo u).2
   invFun := fun D =>
    let v : ↥V := ⟨D.2.choose, D.2.choose_spec.1⟩
    ccOf U (E.homeo.symm v).2
   left_inv := fun C => Subtype.ext <| by
    let u : ↥U := ⟨C.2.choose, C.2.choose_spec.1⟩
    let D : CC Y V := ccOf V (E.homeo u).2
    let v : ↥V := ⟨D.2.choose, D.2.choose_spec.1⟩
    have hv : connectedComponentIn V (E.homeo (E.homeo.symm v)).1 = connectedComponentIn V (E.homeo u).1 := by
     rw [E.homeo.apply_symm_apply]; exact D.2.choose_spec.2.symm
    exact ((hcomp_iff (E.homeo.symm v) u).2 hv).trans C.2.choose_spec.2.symm
   right_inv := fun D => Subtype.ext <| by
    let v : ↥V := ⟨D.2.choose, D.2.choose_spec.1⟩
    let C : CC X U := ccOf U (E.homeo.symm v).2
    let u : ↥U := ⟨C.2.choose, C.2.choose_spec.1⟩
    have hu : connectedComponentIn U u.1 = connectedComponentIn U (E.homeo.symm v).1 := C.2.choose_spec.2.symm
    have hv := (hcomp_iff u (E.homeo.symm v)).1 hu
    rw [E.homeo.apply_symm_apply] at hv
    exact hv.trans D.2.choose_spec.2.symm }
 refine ⟨E.hU, fun k hk A _ α => ?_, fun A _ => ?_⟩
 ·have : (E.cE k A).symm α = 0 := hhi k hk A _
  exact (E.cE k A).symm.injective (this.trans (map_zero _).symm)
 ·let fEquiv : (CC X U →₀ A) ≃+ (CC Y V →₀ A) := (Finsupp.domLCongr (R := ℤ) eCC).toAddEquiv
  have hfactor : (DX.cEv U E.hU A : (CC X U →₀ A) → CS P U d A) = (E.cE d A) ∘ (DY.cEv V E.hV A) ∘ fEquiv := by
   ext f
   refine Finsupp.induction f (by
    change DX.cEv U E.hU A 0 = E.cE d A (DY.cEv V E.hV A (fEquiv 0))
    rw [map_zero, map_zero, map_zero, map_zero])
    fun C a g _ _ ih => ?_
   change DX.cEv U E.hU A (Finsupp.single C a + g) = E.cE d A (DY.cEv V E.hV A (fEquiv (Finsupp.single C a + g)))
   rw [map_add, map_add, map_add, map_add]
   exact congrArg₂ (· + ·) (by
    have hL : DX.cEv U E.hU A (Finsupp.single C a) = DX.pt U E.hU C.2.choose C.2.choose_spec.1 A a := by
     simp only [LP.cEv, Finsupp.liftAddHom_apply_single]
    have hfE : fEquiv (Finsupp.single C a) = Finsupp.single (eCC C) a := Finsupp.domLCongr_single (R := ℤ) (M := A) eCC C a
    have heC : eCC C = ccOf V (E.homeo ⟨C.2.choose, C.2.choose_spec.1⟩).2 := rfl
    rw [hL, hfE, heC, DY.ceS]
    exact (hpt ⟨C.2.choose, C.2.choose_spec.1⟩ A a).symm) ih
  rw [hfactor]
  exact (E.cE d A).bijective.comp ((hbij A).comp fEquiv.bijective)
lemma hC0 (d : ℕ) : HC (Euc d) := fun x V hV hx => by
 obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV x hx
 refine ⟨Metric.ball x (r / 2), Metric.closedBall x (r / 2), Metric.isOpen_ball, isCompact_closedBall x (r / 2), Metric.mem_ball_self (half_pos hr), Metric.ball_subset_closedBall, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
lemma ecC {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U) {p : Euc d} (hp : p ∈ U) :
  ∃ r > (0 : ℝ), eC d p r ⊆ U := by
 obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
 have h1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
 let r : ℝ := ε / (2 * ((d : ℝ) + 1))
 have hr : 0 < r := by positivity
 refine ⟨r, hr, fun x hx => hball ?_⟩
 rw [Metric.mem_ball, dist_eq_norm]
 have hcoord : ∀ i : Fin d, ‖(x - p).ofLp i‖ ≤ r := fun i => by
  have hxp : (x - p).ofLp i = x.ofLp i - p.ofLp i := rfl
  rw [Real.norm_eq_abs, hxp]
  exact abs_le.2 ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
 calc
  ‖x - p‖ ≤ ∑ i : Fin d, ‖(x - p).ofLp i‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsq : (∑ i : Fin d, ‖(x - p).ofLp i‖ ^ 2) ≤ (∑ i : Fin d, ‖(x - p).ofLp i‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, hsq⟩
  _ ≤ ∑ _i : Fin d, r := Finset.sum_le_sum fun i _ => hcoord i
  _ = (d : ℝ) * r := by simp
  _ < ε := by
   have : (d : ℝ) * r < 2 * ((d : ℝ) + 1) * r := by nlinarith
   have heq : 2 * ((d : ℝ) + 1) * r = ε := by
    dsimp [r]; field_simp
   linarith
lemma me (d : ℕ) (p : Euc d) {r : ℝ} (hr : 0 ≤ r) : p ∈ eC d p r := fun _ => ⟨by linarith, by linarith⟩
lemma ePm (m : ℕ) {U : Set (Euc (m + 1))} {p : Euc (m + 1)} {K₁ K₂ : Set (Euc (m + 1))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁U : K₁ ⊆ U) (hK₂U : K₂ ⊆ U) (hp₁ : p ∈ K₁) (hp₂ : p ∈ K₂) (A : Type) [AddCommGroup A] (a : A) : cM (tC (Euc (m + 1))) U (m + 1) A K₁ hK₁ hK₁U (rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 hp₁)) (m + 1) A (eGA m p A a)) = cM (tC (Euc (m + 1))) U (m + 1) A K₂ hK₂ hK₂U (rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 hp₂)) (m + 1) A (eGA m p A a)) := Quotient.sound ⟨⟨K₁ ∪ K₂, hK₁.union hK₂, uSb hK₁U hK₂U⟩, sUL, sUR, by rw [rMc, rMc]⟩
def ePC (m : ℕ) (U : Set (Euc (m + 1))) (hU : IsOpen U) (p : Euc (m + 1)) (hp : p ∈ U) (A : Type) [AddCommGroup A] : A →+ CS (tC (Euc (m + 1))) U (m + 1) A := let r := (ecC hU hp).choose
 have hr : 0 < r := (ecC hU hp).choose_spec.1
 have hrU : eC (m + 1) p r ⊆ U := (ecC hU hp).choose_spec.2
 have hK : IsCompact (eC (m + 1) p r) := iC _ _
 have hpK : p ∈ eC (m + 1) p r := me _ p hr.le
 {toFun := fun a => cM (tC (Euc (m + 1))) U (m + 1) A _ hK hrU (rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 hpK)) (m + 1) A (eGA m p A a))
  map_zero' := by simp [cMz]
  map_add' := fun a₁ a₂ => by rw [map_add, map_add, cMa] }
lemma eP1 (m : ℕ) {U : Set (Euc (m + 1))} (hU : IsOpen U) {p : Euc (m + 1)} (hp : p ∈ U) {K : Set (Euc (m + 1))} (hK : IsCompact K) (hKU : K ⊆ U) (hpK : p ∈ K) (A : Type) [AddCommGroup A] (a : A) : ePC m U hU p hp A a = cM (tC (Euc (m + 1))) U (m + 1) A K hK hKU (rM (tC (Euc (m + 1))) (cSC (Set.singleton_subset_iff.2 hpK)) (m + 1) A (eGA m p A a)) := ePm m (iC _ _) hK (ecC hU hp).choose_spec.2 hKU (me _ p (ecC hU hp).choose_spec.1.le) hpK A a
def ePD (m : ℕ) : LP (Euc (m + 1)) (tC (Euc (m + 1))) (m + 1) where
 hnbhd := hC0 (m + 1)
 pt := ePC m
 pt_push hU₁ hU₂ h p hp A _ a := by
  obtain ⟨r, hr, hrU⟩ := ecC hU₁ hp
  have hK := iC (fun i => p.ofLp i - r) (fun i => p.ofLp i + r)
  have hpK := me (m + 1) p hr.le
  rw [eP1 m hU₁ hp hK hrU hpK A a, cPm (tC (Euc (m + 1))) h (m + 1) A _ hK hrU, eP1 m hU₂ (h hp) hK (hrU.trans h) hpK A a]
 pt_loc U hU p hp := by
  obtain ⟨r, hr, hrU⟩ := ecC hU hp
  let W := eC1 (m + 1) p r
  have hW : IsOpen W := iOe _ _
  have hpW : p ∈ W := fun _ => ⟨by linarith, by linarith⟩
  have hWK : W ⊆ eC (m + 1) p r := fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hK : IsCompact (eC (m + 1) p r) := iC _ _
  refine ⟨W, hW, hpW, hWK.trans hrU, fun q hq A _ a => ?_⟩
  rw [eP1 m hU (hrU (hWK hq)) hK hrU (hWK hq) A a, eP1 m hU hp hK hrU (hWK hpW) A a, eG5 m p q (hWK hq) a]
 pt_coeff U hU p hp {A B} _ _ φ a := by
  obtain ⟨r, hr, hrU⟩ := ecC hU hp
  have hK : IsCompact (eC (m + 1) p r) := iC _ _
  have hpK := me (m + 1) p hr.le
  rw [eP1 m hU hp hK hrU hpK A a, eP1 m hU hp hK hrU hpK B (φ a)]
  refine congrArg (cM _ U (m + 1) B _ hK hrU) ?_
  exact (rM1 _ _ φ (m + 1) _).trans (congrArg (rM _ _ (m + 1) B) (eG7 m p φ a))
lemma ePe {X : Type} [TopologicalSpace X] {P : DC X} {U' V' K₀ K L qset pset : Set X} (hsub_pre : K₀ ⊆ K) (F : CM (dcR P U') (dcR P V')) (hF : ∀ x ∈ Subtype.val ⁻¹' K₀ᶜ, F.base x ∈ Subtype.val ⁻¹' Lᶜ) (hqL : ∀ y ∈ Lᶜ, y ∈ qset) (hpK : ∀ x ∈ Kᶜ, x ∈ pset) (G : CM (dcR P U') P) (hG : ∀ x ∈ Subtype.val ⁻¹' pset, G.base x ∈ qset) (hFG : ∀ e : (dcR P U').Total, (F.total e).1 = G.total e) (k : ℕ) (A : Type) [AddCommGroup A] (γ : RC0 P qset k A) : rP (cmI ↥U' (dcR P U'))
   (W₁ := Subtype.val ⁻¹' Kᶜ) (W₂ := Subtype.val ⁻¹' K₀ᶜ)
   (fun _ hx => (cSC hsub_pre) hx) k A
   (rP F (W₁ := Subtype.val ⁻¹' K₀ᶜ) (W₂ := Subtype.val ⁻¹' Lᶜ) hF k A
    (rP (dcM P V') (W₁ := Subtype.val ⁻¹' Lᶜ) (W₂ := Lᶜ) (fun _ h => h) k A
     (rP (cmI X P) (W₁ := Lᶜ) (W₂ := qset) hqL k A γ))) =
  rM (dcR P U') (W₁ := Subtype.val ⁻¹' pset) (W₂ := Subtype.val ⁻¹' Kᶜ) (fun _ hx => hpK _ hx) k A
   (rP G (W₁ := Subtype.val ⁻¹' pset) (W₂ := qset) hG k A γ) :=
 (rPc F (cmI ↥U' (dcR P U')) _ _ k A _).trans ((rPc (dcM P V') _ _ _ k A _).trans ((rPc (cmI X P) _ _ _ k A γ).trans ((rP0 (fun e => hFG e) _ _ k A γ).trans (rPc G (cmI ↥U' (dcR P U')) _ _ k A γ).symm)))
lemma ePp (m : ℕ) (U' : Set (Euc (m + 1))) (f : C(↥U', Euc (m + 1))) (p q : Euc (m + 1)) (hW : ∀ x ∈ ({x : ↥U' | x.1 ≠ p} : Set ↥U'), f x ∈ ({q} : Set (Euc (m + 1)))ᶜ) (fl : Bool) (A : Type) [AddCommGroup A] (γ : RC0 (tC (Euc (m + 1))) ({q} : Set (Euc (m + 1)))ᶜ (m + 1) A) : rP (rT U' f fl)
   (W₁ := {x : ↥U' | x.1 ≠ p}) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) hW (m + 1) A γ =
  (if fl then (-1 : ℤ) else 1) • rP (rT U' f false)
   (W₁ := {x : ↥U' | x.1 ≠ p}) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) hW (m + 1) A γ := by
 cases fl with
 | false => exact (one_zsmul _).symm
 | true =>
  let F1 := rT U' f true
  let F0 := rT U' f false
  let Fl := tM (ContinuousMap.id (Euc (m + 1))) true
  have h1 : rP F1 (W₁ := {x : ↥U' | x.1 ≠ p}) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) hW (m + 1) A γ = rP F0 (W₁ := {x : ↥U' | x.1 ≠ p}) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) hW (m + 1) A
     (rP Fl (W₁ := ({q} : Set (Euc (m + 1)))ᶜ) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) (fun _ h => h) (m + 1) A γ) :=
   (rP0 (F := F1) (G := cmC Fl F0) (fun e => Prod.ext rfl (by
     show xor true e.1.2 = xor true (xor false e.1.2); cases e.1.2 <;> rfl))
    hW hW (m + 1) A γ).trans
    (rPc Fl F0 hW (fun _ h => h) (m + 1) A γ).symm
  have h2 : rP Fl (W₁ := ({q} : Set (Euc (m + 1)))ᶜ) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ) (fun _ h => h) (m + 1) A γ = -γ := (rP4 (ContinuousMap.id (Euc (m + 1))) (fun _ h => h) (m + 1) A γ).trans (congrArg Neg.neg (rPt _ (m + 1) A γ))
  exact h1.trans ((congrArg _ h2).trans (((rP F0 hW (m + 1) A).map_neg γ).trans (neg_one_zsmul _).symm))
lemma cP1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {P : DC X} {Q : DC Y} {U : Set X} {V : Set Y} (E : OC P Q U V) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (L : CSS Y V) (hpre : (E.pC L).1 ⊆ K) (k : ℕ) (A : Type) [AddCommGroup A] (β : RC0 Q L.1ᶜ k A) (α : RC0 P Kᶜ k A) (heq : rP (cmI ↥U (dcR P U))
    (W₁ := Subtype.val ⁻¹' Kᶜ) (W₂ := Subtype.val ⁻¹' (E.pC L).1ᶜ)
    (fun _ hx => (cSC hpre) hx) k A
    (rP E.fwd (W₁ := Subtype.val ⁻¹' (E.pC L).1ᶜ)
     (W₂ := Subtype.val ⁻¹' L.1ᶜ)
     (fun x hx hfx => hx ((E.mpC L x).2 hfx)) k A
     (rE Q E.hV L.2.1.isClosed.isOpen_compl (sc L.2.2) k A β)) =
   rE P E.hU hK.isClosed.isOpen_compl (sc hKU) k A α) :
  E.cP k A (cM Q V k A L.1 L.2.1 L.2.2 β) = cM P U k A K hK hKU α :=
 Quotient.sound ⟨⟨K, hK, hKU⟩, hpre, sRf, by
  refine Eq.trans ?_ (rMs P sRf k A α).symm
  apply (rE P E.hU hK.isClosed.isOpen_compl (sc hKU) k A).injective
  let K0 := E.pC L
  let pE := rP E.fwd (W₁ := Subtype.val ⁻¹' K0.1ᶜ) (W₂ := Subtype.val ⁻¹' L.1ᶜ) (fun x hx hfx => hx ((E.mpC L x).2 hfx)) k A (rE Q E.hV L.2.1.isClosed.isOpen_compl (sc L.2.2) k A β)
  have hcP : ∀ γ : RC0 P K0.1ᶜ k A, rE P E.hU hK.isClosed.isOpen_compl (sc hKU) k A (rM P (cSC hpre) k A γ) = rP (cmI ↥U (dcR P U))
     (W₁ := Subtype.val ⁻¹' Kᶜ) (W₂ := Subtype.val ⁻¹' K0.1ᶜ)
     (fun _ hx => (cSC hpre) hx) k A
     (rE P E.hU K0.2.1.isClosed.isOpen_compl
      (sc K0.2.2) k A γ) := fun γ =>
   (rPc (cmI X P) (dcM P U) _ _ k A γ).trans ((rP0 (fun _ => rfl) _ _ k A γ).trans (rPc (dcM P U) (cmI ↥U (dcR P U)) _ _ k A γ).symm)
  exact ((hcP _).trans (congrArg (rP (cmI ↥U (dcR P U)) _ k A) (AddEquiv.apply_symm_apply (rE P E.hU K0.2.1.isClosed.isOpen_compl (sc K0.2.2) k A) pE))).trans heq⟩
lemma eP3 (m : ℕ) {U V : Set (Euc (m + 1))} (E : OC (tC (Euc (m + 1))) (tC (Euc (m + 1))) U V) (u : ↥U) (φ : Euc (m + 1) → Euc (m + 1)) (L : Euc (m + 1) ≃L[ℝ] Euc (m + 1)) (hφ : HasFDerivAt φ L.toContinuousLinearMap u.1) (fl : Bool) (hsign : fl = false ↔ 0 < LinearMap.det L.toLinearMap) (W : Set (Euc (m + 1))) (hW : IsOpen W) (huW : u.1 ∈ W) (hWU : W ⊆ U) (hφW : ∀ u' : ↥U, u'.1 ∈ W → (E.homeo u').1 = φ u'.1) (hflW : ∀ e : (dcR (tC (Euc (m + 1))) U).Total, e.1.1 ∈ W → (E.fwd.total e).1.2 = xor fl e.1.2) (A : Type) [AddCommGroup A] (a : A) : E.cP (m + 1) A (ePC m V E.hV (E.homeo u).1 (E.homeo u).2 A a) = ePC m U E.hU u.1 u.2 A a := by
 let P := tC (Euc (m + 1))
 obtain ⟨δ, hδ, hc1⟩ := c1l m φ u.1 L hφ
 let U' : Set (Euc (m + 1)) := W ∩ Metric.ball u.1 δ
 have hU' : IsOpen U' := hW.inter Metric.isOpen_ball
 have hu' : u.1 ∈ U' := ⟨huW, Metric.mem_ball_self hδ⟩
 have hsub : U' ⊆ U := sIL.trans hWU
 let E' := E.rO hU' hsub
 let V' : Set (Euc (m + 1)) := Subtype.val '' (E.homeo '' (Subtype.val ⁻¹' U'))
 have hVsub : V' ⊆ V := fun _ ⟨v, _, hv⟩ => hv ▸ v.2
 have hv' : (E.homeo u).1 ∈ V' := ⟨E.homeo u, ⟨u, hu', rfl⟩, rfl⟩
 have hq : φ u.1 = (E.homeo u).1 := (hφW u huW).symm
 suffices hloc : E'.cP (m + 1) A (ePC m V' E'.hV (E.homeo u).1 hv' A a) = ePC m U' hU' u.1 hu' A a by
  have := congrArg (cP0 P hsub (m + 1) A) hloc
  rw [E.cpR hU' hsub] at this
  have hvp : cP0 P hVsub (m + 1) A (ePC m V' E'.hV (E.homeo u).1 hv' A a) = ePC m V E.hV (E.homeo u).1 (E.homeo u).2 A a := (ePD m).pt_push E'.hV E.hV hVsub (E.homeo u).1 hv' A a
  have hup : cP0 P hsub (m + 1) A (ePC m U' hU' u.1 hu' A a) = ePC m U E.hU u.1 u.2 A a := (ePD m).pt_push hU' E.hU hsub u.1 hu' A a
  exact (congrArg (E.cP (m + 1) A) hvp.symm).trans (this.trans hup)
 let f : C(↥U', Euc (m + 1)) := ⟨fun x => (E'.fwd.base x).1, csv.comp E'.fwd.base.continuous⟩
 have hf : ∀ x : ↥U', f x = φ x.1 := fun x => hφW ⟨x.1, hsub x.2⟩ x.2.1
 obtain ⟨hne, hsign_eq⟩ := hc1 U' sIR f hf
 obtain ⟨r, hr, hrU'⟩ := ecC hU' hu'
 let K : Set (Euc (m + 1)) := eC (m + 1) u.1 r
 have hK : IsCompact K := iC _ _
 have huK : u.1 ∈ K := me _ u.1 hr.le
 let K' : Set ↥U' := Subtype.val ⁻¹' K
 have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rw [Subtype.range_coe]; exact hrU')
 let Lset : Set (Euc (m + 1)) := Subtype.val '' (E'.homeo '' K')
 have hL : IsCompact Lset := (hK'.image E'.homeo.continuous).image csv
 have hLV' : Lset ⊆ V' := fun _ ⟨v, _, hv⟩ => hv ▸ v.2
 have hvL : (E.homeo u).1 ∈ Lset := ⟨E'.homeo ⟨u.1, hu'⟩, ⟨⟨u.1, hu'⟩, huK, rfl⟩, congrArg (fun z : ↥U => (E.homeo z).1) (show (⟨u.1, hsub hu'⟩ : ↥U) = u from Subtype.ext rfl)⟩
 let Lsub : CSS (Euc (m + 1)) V' := ⟨Lset, hL, hLV'⟩
 have hpre : (E'.pC Lsub).1 = K := by
  ext x; constructor
  ·rintro ⟨_, ⟨v, ⟨_, ⟨x₀, hx₀, rfl⟩, hve⟩, rfl⟩, rfl⟩
   have hv : v = E'.homeo x₀ := Subtype.ext hve.symm
   rw [hv, E'.homeo.symm_apply_apply]; exact hx₀
  ·intro hxK
   let x' : ↥U' := ⟨x, hrU' hxK⟩
   exact ⟨x', ⟨E'.homeo x', ⟨E'.homeo x', ⟨x', hxK, rfl⟩, rfl⟩, E'.homeo.symm_apply_apply x'⟩, rfl⟩
 rw [eP1 m E'.hV hv' hL hLV' hvL A a, eP1 m hU' hu' hK hrU' huK A a]
 refine cP1 E' hK hrU' Lsub hpre.le (m + 1) A _ _ ?_
 have h1 := ePe (P := P) (U' := U') (V' := V')
  (K₀ := (E'.pC Lsub).1) (K := K) (L := Lsub.1)
  (qset := ({(E.homeo u).1} : Set (Euc (m + 1)))ᶜ)
  (pset := ({u.1} : Set (Euc (m + 1)))ᶜ) hpre.le E'.fwd
  (fun x hx hfx => hx ((E'.mpC Lsub x).2 hfx))
  (fun _ hx => (cSC (Set.singleton_subset_iff.2 hvL)) hx)
  (fun _ hx (hxu : _ = u.1) => hx (hxu.symm ▸ huK))
  (rT U' f fl) (fun x hx => hq ▸ hne x hx)
  (fun e => Prod.ext (congrArg Subtype.val (E'.fwd.proj_comp e)) (hflW ⟨e.1, hsub e.2⟩ e.2.1))
  (m + 1) A (eGA m (E.homeo u).1 A a)
 have h2 : rE P hU' hK.isClosed.isOpen_compl (sc hrU') (m + 1) A (rM P (cSC (Set.singleton_subset_iff.2 huK)) (m + 1) A (eGA m u.1 A a)) = rM (dcR P U')
    (W₁ := Subtype.val ⁻¹' ({u.1} : Set (Euc (m + 1)))ᶜ) (W₂ := Subtype.val ⁻¹' Kᶜ)
    (fun _ hx (hxu : _ = u.1) => hx (hxu.symm ▸ huK)) (m + 1) A
    (rP (dcM P U')
     (W₁ := Subtype.val ⁻¹' ({u.1} : Set (Euc (m + 1)))ᶜ)
     (W₂ := ({u.1} : Set (Euc (m + 1)))ᶜ)
     (fun _ h => h) (m + 1) A (eGA m u.1 A a)) :=
  (rPc (cmI _ P) (dcM P U') _ _ (m + 1) A _).trans ((rP0 (fun _ => rfl) _ _ (m + 1) A _).trans (rPc (dcM P U') (cmI ↥U' (dcR P U')) _ _ (m + 1) A _).symm)
 refine h1.trans (Eq.trans (congrArg (rM (dcR P U') _ (m + 1) A) ?_) h2.symm)
 refine (ePp m U' f u.1 (E.homeo u).1 _ fl A _).trans ?_
 have hsign_eq' : rP (rT U' f false)
   (W₁ := {x : ↥U' | x.1 ≠ u.1}) (W₂ := ({(E.homeo u).1} : Set (Euc (m + 1)))ᶜ)
   (fun x hx => hq ▸ hne x hx) (m + 1) A (eGA m (E.homeo u).1 A a) =
   (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) • rP (dcM P U')
     (W₁ := {x : ↥U' | x.1 ≠ u.1}) (W₂ := ({u.1} : Set (Euc (m + 1)))ᶜ)
     (fun _ h => h) (m + 1) A (eGA m u.1 A a) := by
  have htr : ∀ (q : Euc (m + 1)), q = φ u.1 → ∀ (hW : ∀ x ∈ ({x : ↥U' | x.1 ≠ u.1} : Set ↥U'), f x ∈ ({q} : Set (Euc (m + 1)))ᶜ), rP (rT U' f false)
     (W₁ := {x : ↥U' | x.1 ≠ u.1}) (W₂ := ({q} : Set (Euc (m + 1)))ᶜ)
     hW (m + 1) A (eGA m q A a) =
    (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) • rP (dcM P U')
      (W₁ := {x : ↥U' | x.1 ≠ u.1}) (W₂ := ({u.1} : Set (Euc (m + 1)))ᶜ)
      (fun _ h => h) (m + 1) A (eGA m u.1 A a) := by
   rintro _ rfl _; exact hsign_eq A a
  exact htr (E.homeo u).1 hq.symm _
 rw [hsign_eq', smul_smul]
 have hone : (if fl then (-1 : ℤ) else 1) * (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) = 1 := by
  by_cases hp : 0 < LinearMap.det L.toLinearMap
  ·rw [hsign.2 hp, if_pos hp]; rfl
  ·cases hfb : fl with
   | false => exact False.elim (hp (hsign.1 hfb))
   | true => rw [if_neg hp]; rfl
 rw [hone, one_zsmul]; rfl
lemma cs (m : ℕ) {K : Set (Euc (m + 1))} (hK : IsCompact K) (hKU : K ⊆ eC1 (m + 1) 0 1) :
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ K ⊆ eC (m + 1) 0 s := by
 rcases K.eq_empty_or_nonempty with rfl | hKne
 ·exact ⟨1 / 2, by norm_num, by norm_num, eSb _⟩
 ·let g : Euc (m + 1) → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty fun i => |x.ofLp i|
  have hg_cont : Continuous g := Continuous.finset_sup'_apply _ fun i _ =>
   continuous_abs.comp (EuclideanSpace.proj i).continuous
  obtain ⟨x₀, hx₀K, hmax⟩ := hK.exists_isMaxOn hKne hg_cont.continuousOn
  have hg_lt : g x₀ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ =>
   abs_lt.2 ⟨by simpa using (hKU hx₀K i).1, by simpa using (hKU hx₀K i).2⟩
  have hg_nn : 0 ≤ g x₀ := le_trans (abs_nonneg (x₀.ofLp 0)) (Finset.le_sup' (fun i : Fin (m + 1) => |x₀.ofLp i|) (Finset.mem_univ 0))
  let s : ℝ := (g x₀ + 1) / 2
  refine ⟨s, by dsimp [s]; linarith, by dsimp [s]; linarith, fun x hx i => ?_⟩
  have hxi : |x.ofLp i| ≤ s := calc
   |x.ofLp i| ≤ g x := Finset.le_sup' (fun j : Fin (m + 1) => |x.ofLp j|) (Finset.mem_univ i)
   _ ≤ g x₀ := hmax hx
   _ ≤ s := by dsimp [s]; linarith
  have := abs_le.1 hxi
  have h0i : (0 : Euc (m + 1)).ofLp i = 0 := rfl
  exact ⟨by linarith, by linarith⟩
lemma gOe (m : ℕ) :
  (ePD m).GO (eC1 (m + 1) 0 1) := by
 classical
 let P := tC (Euc (m + 1))
 let U := eC1 (m + 1) 0 1
 have h0i : ∀ i : Fin (m + 1), (0 : Euc (m + 1)).ofLp i = 0 := fun _ => rfl
 have hU : IsOpen U := iOe _ _
 have h0U : (0 : Euc (m + 1)) ∈ U := fun i => ⟨by linarith [h0i i], by linarith [h0i i]⟩
 have hUconv : Convex ℝ U := fun x hx y hy a b ha hb hab i => by
  have hxy : (a • x + b • y).ofLp i = a * x.ofLp i + b * y.ofLp i := rfl
  have hx1 : -1 < x.ofLp i := by linarith [(hx i).1, h0i i]
  have hx2 : x.ofLp i < 1 := by linarith [(hx i).2, h0i i]
  have hy1 : -1 < y.ofLp i := by linarith [(hy i).1, h0i i]
  have hy2 : y.ofLp i < 1 := by linarith [(hy i).2, h0i i]
  have hlo : -1 < a * x.ofLp i + b * y.ofLp i := by
   by_cases ha0 : a = 0
   ·subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; linarith
   ·have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith [mul_lt_mul_of_pos_left hx1 ha', mul_le_mul_of_nonneg_left hy1.le hb]
  have hhi : a * x.ofLp i + b * y.ofLp i < 1 := by
   by_cases ha0 : a = 0
   ·subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; linarith
   ·have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith [mul_lt_mul_of_pos_left hx2 ha', mul_le_mul_of_nonneg_left hy2.le hb]
  exact ⟨by linarith [hxy, h0i i], by linarith [hxy, h0i i]⟩
 have hcc_eq : ∀ C : CC (Euc (m + 1)) U, C = ccOf U h0U := fun C => by
  have h1 : C = ccOf U C.2.choose_spec.1 := Subtype.ext C.2.choose_spec.2
  have hmem : (0 : Euc (m + 1)) ∈ connectedComponentIn U C.2.choose := hUconv.isPreconnected.subset_connectedComponentIn C.2.choose_spec.1 sRf h0U
  exact h1.trans (cOe (C := ccOf U C.2.choose_spec.1) h0U hmem).symm
 have hbox_bij : ∀ (s : ℝ) (hs : 0 < s) (k : ℕ) (A : Type) [AddCommGroup A], Function.Bijective (rM P (cSC (Set.singleton_subset_iff.2 (me (m + 1) 0 hs.le))) k A) := fun s hs k A => eC0 0 hs k A
 refine ⟨hU, fun k hk A _ α => ?_, fun A _ => ⟨?_, ?_⟩⟩
 ·obtain ⟨K, hK, hKU, c, rfl⟩ := ce P U k A α
  obtain ⟨s, hs0, hs1, hKs⟩ := cs m hK hKU
  have hsU : eC (m + 1) 0 s ⊆ U := fun x hx i =>
   ⟨by linarith [(hx i).1, h0i i], by linarith [(hx i).2, h0i i]⟩
  rw [cMm P U k A hK (iC _ _) hsU hKs]
  obtain ⟨c₀, hc₀⟩ := (hbox_bij s hs0 k A).2 (rM P (cSC hKs) k A c)
  have hc₀0 : c₀ = 0 := ePz m k (by omega) c₀
  have hrc0 : rM P (cSC hKs) k A c = 0 := by
   rw [← hc₀, hc₀0, map_zero]
  exact (congrArg (cM P U k A _ (iC _ _) hsU) hrc0).trans (cMz P U k A _ (iC _ _) hsU)
 ·intro f₁ f₂ he
  have hf : ∀ f : CC (Euc (m + 1)) U →₀ A, f = Finsupp.single (ccOf U h0U) (f (ccOf U h0U)) := fun f => by ext C; rw [hcc_eq C, Finsupp.single_eq_same]
  rw [hf f₁, hf f₂] at he ⊢
  rw [(ePD m).ceS, (ePD m).ceS] at he
  change ePC m U hU 0 h0U A _ = ePC m U hU 0 h0U A _ at he
  have hKhalf : IsCompact (eC (m + 1) 0 (1 / 2)) := iC _ _
  have hhalfU : eC (m + 1) 0 (1 / 2) ⊆ U := fun x hx i =>
   ⟨by linarith [(hx i).1, h0i i], by linarith [(hx i).2, h0i i]⟩
  have h0half := me (m + 1) 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [eP1 m hU h0U hKhalf hhalfU h0half A _, eP1 m hU h0U hKhalf hhalfU h0half A _] at he
  obtain ⟨L, h1, h2, hLe⟩ := Quotient.exact he
  obtain ⟨s, hs0, _, hLs⟩ := cs m L.2.1 L.2.2
  have hse := congrArg (rM P (cSC hLs) (m + 1) A) hLe
  dsimp only [P] at hse
  rw [rMc, rMc, rMc, rMc] at hse
  have hge := (hbox_bij s hs0 (m + 1) A).1 hse
  have hae := (eG1 m 0 A).1 hge
  rw [hae]
 ·intro z
  obtain ⟨K, hK, hKU, c, rfl⟩ := ce P U (m + 1) A z
  obtain ⟨s, hs0, hs1, hKs⟩ := cs m hK hKU
  have hKsC : IsCompact (eC (m + 1) 0 s) := iC _ _
  have hsU : eC (m + 1) 0 s ⊆ U := fun x hx i =>
   ⟨by linarith [(hx i).1, h0i i], by linarith [(hx i).2, h0i i]⟩
  obtain ⟨c₀, hc₀⟩ := (hbox_bij s hs0 (m + 1) A).2 (rM P (cSC hKs) (m + 1) A c)
  obtain ⟨a, ha⟩ := (eG1 m 0 A).2 c₀
  refine ⟨Finsupp.single (ccOf U h0U) a, ?_⟩
  rw [(ePD m).ceS]
  change ePC m U hU 0 h0U A a = _
  rw [eP1 m hU h0U hKsC hsU (me _ 0 hs0.le) A a, ha, hc₀, ← cMm P U (m + 1) A hK hKsC hsU hKs]
lemma gO1 (m : ℕ) (lo hi : Fin (m + 1) → ℝ) :
  (ePD m).GO (eB lo hi) := by
 by_cases hlt : ∀ i, lo i < hi i
 ·let P := tC (Euc (m + 1))
  let U := eB lo hi
  let V := eC1 (m + 1) 0 1
  let c : Euc (m + 1) := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i => (lo i + hi i) / 2
  let r : Fin (m + 1) → ℝ := fun i => (hi i - lo i) / 2
  have hr : ∀ i, 0 < r i := fun i => half_pos (sub_pos.2 (hlt i))
  let φ : Euc (m + 1) → Euc (m + 1) := fun x =>
   (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i => (x.ofLp i - c.ofLp i) / r i
  let ψ : Euc (m + 1) → Euc (m + 1) := fun y =>
   (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i => c.ofLp i + r i * y.ofLp i
  have hφ_cont : Continuous φ := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).symm.continuous.comp (continuous_pi fun i =>
     ((EuclideanSpace.proj i).continuous.sub cCt).div_const (r i))
  have hψ_cont : Continuous ψ := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).symm.continuous.comp (continuous_pi fun i =>
     cCt.add (cCt.mul (EuclideanSpace.proj i).continuous))
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
   ext i; change (c.ofLp i + r i * y.ofLp i - c.ofLp i) / r i = y.ofLp i
   field_simp [(hr i).ne']; ring
  have hψφ : ∀ x, ψ (φ x) = x := fun x => by
   ext i; change c.ofLp i + r i * ((x.ofLp i - c.ofLp i) / r i) = x.ofLp i
   field_simp [(hr i).ne']; ring
  have hφU : ∀ x ∈ U, φ x ∈ V := fun x hx i => by
   have hri := hr i
   have hci : c.ofLp i = (lo i + hi i) / 2 := rfl
   change (0 : ℝ) - 1 < (x.ofLp i - c.ofLp i) / r i ∧ (x.ofLp i - c.ofLp i) / r i < 0 + 1
   rw [zero_sub, zero_add, lt_div_iff₀ hri, div_lt_iff₀ hri, hci]
   have hrdef : r i = (hi i - lo i) / 2 := rfl
   have hx1 : lo i < x.ofLp i := (hx i).1
   have hx2 : x.ofLp i < hi i := (hx i).2
   exact ⟨by nlinarith, by nlinarith⟩
  have hψV : ∀ y ∈ V, ψ y ∈ U := fun y hy i => by
   have hri := hr i
   have hci : c.ofLp i = (lo i + hi i) / 2 := rfl
   have h0i : (0 : Euc (m + 1)).ofLp i = 0 := rfl
   have hy1 : -1 < y.ofLp i := by linarith [(hy i).1, h0i]
   have hy2 : y.ofLp i < 1 := by linarith [(hy i).2, h0i]
   have hrdef : r i = (hi i - lo i) / 2 := rfl
   change lo i < c.ofLp i + r i * y.ofLp i ∧ c.ofLp i + r i * y.ofLp i < hi i
   exact ⟨by rw [hci, hrdef]; nlinarith, by rw [hci, hrdef]; nlinarith⟩
  let fBase : C(↥U, ↥V) := ⟨fun u => ⟨φ u.1, hφU u.1 u.2⟩, Continuous.subtype_mk (hφ_cont.comp csv) _⟩
  let gBase : C(↥V, ↥U) := ⟨fun v => ⟨ψ v.1, hψV v.1 v.2⟩, Continuous.subtype_mk (hψ_cont.comp csv) _⟩
  let E : OC P P U V :=
   {hU := iOe lo hi
    hV := iOe _ _
    homeo :=
     {toFun := fBase
      invFun := gBase
      left_inv := fun u => Subtype.ext (hψφ u.1)
      right_inv := fun v => Subtype.ext (hφψ v.1)
      continuous_toFun := fBase.continuous
      continuous_invFun := gBase.continuous }
    fwd :=
     {base := fBase
      total := ⟨fun e => ⟨(φ e.1.1, e.1.2), hφU e.1.1 e.2⟩, Continuous.subtype_mk ((hφ_cont.comp (cF1.comp csv)).prodMk (cS2.comp csv)) _⟩
      proj_comp := fun _ => rfl
      inv_comp := fun _ => rfl }
    bwd :=
     {base := gBase
      total := ⟨fun e => ⟨(ψ e.1.1, e.1.2), hψV e.1.1 e.2⟩, Continuous.subtype_mk ((hψ_cont.comp (cF1.comp csv)).prodMk (cS2.comp csv)) _⟩
      proj_comp := fun _ => rfl
      inv_comp := fun _ => rfl }
    fwd_base := fun _ => rfl
    bwd_base := fun _ => rfl
    bwd_fwd := fun e => Subtype.ext (Prod.ext (hψφ e.1.1) rfl)
    fwd_bwd := fun e => Subtype.ext (Prod.ext (hφψ e.1.1) rfl) }
  let Llin : Euc (m + 1) ≃ₗ[ℝ] Euc (m + 1) :=
   {toFun := fun v => (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i => v.ofLp i / r i
    map_add' := fun v w => by ext i; exact add_div _ _ _
    map_smul' := fun s v => by ext i; exact mul_div_assoc s _ _
    invFun := fun v => (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i => r i * v.ofLp i
    left_inv := fun v => by ext i; change r i * (v.ofLp i / r i) = v.ofLp i; field_simp [(hr i).ne']
    right_inv := fun v => by ext i; change r i * v.ofLp i / r i = v.ofLp i; field_simp [(hr i).ne'] }
  let L : Euc (m + 1) ≃L[ℝ] Euc (m + 1) := Llin.toContinuousLinearEquiv
  have hdet_pos : 0 < LinearMap.det L.toLinearMap := by
   let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
   rw [← LinearMap.det_toMatrix b]
   have hdiag : LinearMap.toMatrix b b L.toLinearMap = Matrix.diagonal fun i => (r i)⁻¹ := by
    ext i j
    rw [LinearMap.toMatrix_apply, show b j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ j]
    change (EuclideanSpace.single j (1 : ℝ)).ofLp i / r i = Matrix.diagonal (fun k => (r k)⁻¹) i j
    by_cases hij : i = j
    ·subst hij; simp [div_eq_mul_inv]
    ·simp [hij]
   rw [hdiag, Matrix.det_diagonal]
   exact Finset.prod_pos fun i _ => inv_pos.2 (hr i)
  have hφ_eq : ∀ x, φ x = L (x - c) := fun x => by ext i; rfl
  refine (ePD m).goE (ePD m) E (fun u A _ a => ?_) (gOe m)
  have hfderiv : HasFDerivAt φ L.toContinuousLinearMap u.1 := by
   have : φ = fun x => L x - L c := funext fun x => by rw [hφ_eq x, map_sub]
   rw [this]; exact L.toContinuousLinearMap.hasFDerivAt.sub_const (L c)
  exact eP3 m E u φ L hfderiv false ⟨fun _ => hdet_pos, fun _ => rfl⟩ U E.hU u.2 sRf (fun _ _ => rfl) (fun e _ => (Bool.false_xor e.1.2).symm) A a
 ·push Not at hlt
  obtain ⟨i, hle⟩ := hlt
  have hempty : eB lo hi = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
   not_lt.2 hle ((hx i).1.trans (hx i).2)
  rw [hempty]; exact (ePD m).go0
def lB (m : ℕ) (L : List ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))) : Set (Euc (m + 1)) := L.foldr (fun b acc => eB b.1 b.2 ∪ acc) ∅
lemma gOl (m : ℕ) : ∀ (n : ℕ) (L : List ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))), L.length = n → (ePD m).GO (lB m L)
 | 0, L, hlen => by
  cases L with
  | nil => exact (ePD m).go0
  | cons _ _ => simp at hlen
 | n + 1, L, hlen => by
  cases L with
  | nil => simp at hlen
  | cons b bs =>
   have hbs : bs.length = n := Nat.succ.inj hlen
   let interL := bs.map fun b' =>
    ((fun i => max (b.1 i) (b'.1 i)), (fun i => min (b.2 i) (b'.2 i)))
   have hinter_eq : eB b.1 b.2 ∩ lB m bs = lB m interL := by
    clear hbs hlen
    induction bs with
    | nil => simp [lB, interL]
    | cons b' tl ih =>
     change eB b.1 b.2 ∩ (eB b'.1 b'.2 ∪ lB m tl) = eB _ _ ∪ lB m _
     rw [Set.inter_union_distrib_left, eBi, ih]
   refine (ePD m).goU (gO1 m b.1 b.2) (gOl m n bs hbs) ?_
   change (ePD m).GO (eB b.1 b.2 ∩ lB m bs)
   rw [hinter_eq]
   exact gOl m n interL (by simp [interL, hbs])
lemma gO0 (m : ℕ) (V : Set (Euc (m + 1))) (hV : IsOpen V) :
  (ePD m).GO V := by
 classical
 obtain ⟨enum, henum⟩ := exists_surjective_nat (Fin (m + 1) → ℚ × ℚ)
 let rbox (q : Fin (m + 1) → ℚ × ℚ) : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := ((fun i => ((q i).1 : ℝ)), (fun i => ((q i).2 : ℝ)))
 let Lseq : ℕ → List ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) := Nat.rec [] fun k acc =>
   let b := rbox (enum k)
   if eB b.1 b.2 ⊆ V then b :: acc else acc
 let Useq : ℕ → Set (Euc (m + 1)) := fun k => lB m (Lseq k)
 have hstep : ∀ k, Useq k ⊆ Useq (k + 1) := fun k => by
  change lB m (Lseq k) ⊆ lB m _
  dsimp [Lseq]; split_ifs
  ·exact sUR
  ·exact sRf
 have hmono : Monotone Useq := monotone_nat_of_le_succ hstep
 have hsubV : ∀ k, Useq k ⊆ V := by
  intro k; induction k with
  | zero => exact eSb V
  | succ k ih =>
   change lB m _ ⊆ V
   dsimp [Lseq]; split_ifs with h
   ·exact uSb h ih
   ·exact ih
 have hUnion : (⋃ k, Useq k) = V := Set.Subset.antisymm (Set.iUnion_subset hsubV) fun x hx => by
   obtain ⟨r, hr, hrV⟩ := ecC hV hx
   have hq : ∀ i : Fin (m + 1), ∃ q₁ q₂ : ℚ, x.ofLp i - r < (q₁ : ℝ) ∧ (q₁ : ℝ) < x.ofLp i ∧ x.ofLp i < (q₂ : ℝ) ∧ (q₂ : ℝ) < x.ofLp i + r := fun i => by
    obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (sub_lt_self (x.ofLp i) hr)
    obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn (lt_add_of_pos_right (x.ofLp i) hr)
    exact ⟨q₁, q₂, h1, h2, h3, h4⟩
   choose q₁ q₂ h1 h2 h3 h4 using hq
   obtain ⟨k, hk⟩ := henum fun i => (q₁ i, q₂ i)
   refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
   have hboxV : eB (rbox (enum k)).1 (rbox (enum k)).2 ⊆ V := fun y hy => hrV fun i => by
    have hyi := hy i; simp only [rbox, hk] at hyi
    exact ⟨by linarith [h1 i, hyi.1], by linarith [h4 i, hyi.2]⟩
   have hxbox : x ∈ eB (rbox (enum k)).1 (rbox (enum k)).2 := fun i => by
    simp only [rbox, hk]; exact ⟨h2 i, h3 i⟩
   change x ∈ lB m _
   dsimp [Lseq]; rw [if_pos hboxV]; exact Or.inl hxbox
 rw [← hUnion]
 exact (ePD m).goI (fun k => gOl m (Lseq k).length (Lseq k) rfl) hmono
lemma hCN (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Euc d) M] : HC M := fun x V hV hx => by
 let c := chartAt (Euc d) x
 have hxS : x ∈ c.source := mem_chart_source (Euc d) x
 let T : Set (Euc d) := c.target ∩ c.symm ⁻¹' (c.source ∩ V)
 have hT : IsOpen T := c.continuousOn_invFun.isOpen_inter_preimage c.open_target (c.open_source.inter hV)
 have hcxT : c x ∈ T := ⟨c.map_source hxS, by
  change c.symm (c x) ∈ c.source ∩ V; rw [c.left_inv hxS]; exact ⟨hxS, hx⟩⟩
 obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT (c x) hcxT
 have hcb : Metric.closedBall (c x) (r / 2) ⊆ T := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
 let W : Set M := c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2)
 let K : Set M := c.symm '' Metric.closedBall (c x) (r / 2)
 refine ⟨W, K, c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball, (isCompact_closedBall (c x) (r / 2)).image_of_continuousOn (c.continuousOn_invFun.mono fun y hy => (hcb hy).1), ⟨hxS, Metric.mem_ball_self (half_pos hr)⟩, fun z hz => ⟨c z, Metric.ball_subset_closedBall hz.2, c.left_inv hz.1⟩, fun z ⟨y, hy, hzy⟩ => hzy ▸ (hcb hy).2.2⟩
def cOC (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ : M) {U : Set M} (hU : IsOpen U) (hUsub : U ⊆ (chartAt (Euc (m + 1)) x₀).source) : OC (tO (Nat.succ_pos m) M) (tC (Euc (m + 1))) U ((chartAt (Euc (m + 1)) x₀).target ∩ (chartAt (Euc (m + 1)) x₀).symm ⁻¹' U) := let hd : 1 ≤ m + 1 := Nat.succ_pos m
 let P := tO hd M
 let Q := tC (Euc (m + 1))
 let c := chartAt (Euc (m + 1)) x₀
 let bset := (trivializationAt (Euc (m + 1)) (TangentSpace (𝓡 (m + 1))) x₀).baseSet
 have hbset : ∀ x ∈ U, x ∈ bset := fun x hx => by
  change x ∈ (trivializationAt (Euc (m + 1)) (TangentSpace (𝓡 (m + 1))) x₀).baseSet
  rw [TangentBundle.trivializationAt_baseSet]; exact hUsub hx
 let V : Set (Euc (m + 1)) := c.target ∩ c.symm ⁻¹' U
 have hV : IsOpen V := c.continuousOn_invFun.isOpen_inter_preimage c.open_target hU
 let fBase : C(↥U, ↥V) := ⟨fun u => ⟨c u.1, c.map_source (hUsub u.2), by
    change c.symm (c u.1) ∈ U; rw [c.left_inv (hUsub u.2)]; exact u.2⟩,
   Continuous.subtype_mk (c.continuousOn_toFun.comp_continuous csv fun u => hUsub u.2) _⟩
 let gBase : C(↥V, ↥U) := ⟨fun v => ⟨c.symm v.1, v.2.2⟩, Continuous.subtype_mk (c.continuousOn_invFun.comp_continuous csv fun v => v.2.1) _⟩
 let homeo : ↥U ≃ₜ ↥V :=
  {toFun := fBase
   invFun := gBase
   left_inv := fun u => Subtype.ext (c.left_inv (hUsub u.2))
   right_inv := fun v => Subtype.ext (c.right_inv v.2.1)
   continuous_toFun := fBase.continuous
   continuous_invFun := gBase.continuous }
 let sec0 : ↥U → P.Total := fun u => ⟨u.1, cO (m + 1) M x₀ u.1 (hbset u.1 u.2)⟩
 have hsec0_cont : Continuous sec0 := (tOC hd M x₀).comp (Continuous.subtype_mk csv fun u => hbset u.1 u.2)
 let flFun : (dcR P U).Total → Bool := fun e =>
  @ite Bool (e.1.2 = cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)) (Classical.propDecidable _) false true
 have hfl_cont : Continuous flFun := by
  classical
  rw [continuous_def]
  intro S _
  have hopen_b : ∀ b : Bool, IsOpen (flFun ⁻¹' {b}) := fun b => by
   have hO := tO0 hd M x₀ b Set.univ isOpen_univ
   refine isOpen_induced_iff.2 ⟨_, hO, ?_⟩
   ext e
   simp only [Set.mem_preimage, Set.mem_singleton_iff]
   have hfv : flFun e = if e.1.2 = cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)
     then false else true := by dsimp [flFun]
   rw [hfv]
   have hdich := tOd hd e.1.1 (cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)) e.1.2
   have hne := tOF hd e.1.1 (cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2))
   cases b with
   | false =>
    exact ⟨fun ⟨_, _, he⟩ => if_pos he, fun h => ⟨hbset e.1.1 e.2, trivial, by
      by_cases he : e.1.2 = cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)
      ·exact he
      ·rw [if_neg he] at h; cases h⟩⟩
   | true =>
    constructor
    ·rintro ⟨_, _, he⟩
     exact if_neg (by rw [if_pos rfl] at he; rw [he]; exact hne)
    ·intro h
     by_cases he : e.1.2 = cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)
     ·rw [if_pos he] at h; cases h
     ·exact ⟨hbset e.1.1 e.2, trivial, by rw [if_pos rfl]; exact hdich.resolve_left he⟩
  have hS : flFun ⁻¹' S = (if false ∈ S then flFun ⁻¹' {false} else ∅) ∪
    (if true ∈ S then flFun ⁻¹' {true} else ∅) := by
   ext e; cases h : flFun e <;> simp [h]
  rw [hS]
  have hOf : IsOpen (if false ∈ S then flFun ⁻¹' {false} else ∅) := by
   split_ifs <;> [exact hopen_b false; exact isOpen_empty]
  have hOt : IsOpen (if true ∈ S then flFun ⁻¹' {true} else ∅) := by
   split_ifs <;> [exact hopen_b true; exact isOpen_empty]
  exact hOf.union hOt
 let fwdTot : C((dcR P U).Total, (dcR Q V).Total) :=
  have hpu : Continuous (fun e : (dcR P U).Total => (⟨e.1.1, e.2⟩ : ↥U)) := Continuous.subtype_mk
    (P.proj.continuous.comp (csv (p := fun x : P.Total => P.proj x ∈ U)))
    fun e => e.2
  ⟨fun e => ⟨((fBase ⟨e.1.1, e.2⟩).1, flFun e), (fBase ⟨e.1.1, e.2⟩).2⟩, Continuous.subtype_mk ((csv.comp (fBase.continuous.comp hpu)).prodMk hfl_cont) fun e => (fBase ⟨e.1.1, e.2⟩).2⟩
 have hsec_b : Continuous (fun p : ↥V × Bool =>
   if p.2 then P.inv (sec0 (gBase p.1)) else sec0 (gBase p.1)) := by
  rw [continuous_def]; intro W hW
  have h1 : IsOpen ((fun v : ↥V => P.inv (sec0 (gBase v))) ⁻¹' W) := hW.preimage (P.inv.continuous.comp (hsec0_cont.comp gBase.continuous))
  have h0 : IsOpen ((fun v : ↥V => sec0 (gBase v)) ⁻¹' W) := hW.preimage (hsec0_cont.comp gBase.continuous)
  have heq : (fun p : ↥V × Bool =>
    if p.2 then P.inv (sec0 (gBase p.1)) else sec0 (gBase p.1)) ⁻¹' W =
    ((fun v : ↥V => P.inv (sec0 (gBase v))) ⁻¹' W) ×ˢ {true} ∪
    ((fun v : ↥V => sec0 (gBase v)) ⁻¹' W) ×ˢ {false} := by
   ext ⟨v, b⟩; cases b <;> simp
  rw [heq]
  exact (h1.prod (isOpen_discrete _)).union (h0.prod (isOpen_discrete _))
 let bwdTot : C((dcR Q V).Total, (dcR P U).Total) :=
  have hqv : Continuous (fun e : (dcR Q V).Total => (⟨e.1.1, e.2⟩ : ↥V)) := Continuous.subtype_mk
    (cF1.comp (csv (p := fun x : Q.Total => Q.proj x ∈ V)))
    fun e => e.2
  have hqb : Continuous (fun e : (dcR Q V).Total => e.1.2) := cS2.comp (csv (p := fun x : Q.Total => Q.proj x ∈ V))
  ⟨fun e => ⟨if e.1.2 then P.inv (sec0 (gBase ⟨e.1.1, e.2⟩)) else sec0 (gBase ⟨e.1.1, e.2⟩),
    by cases e.1.2 <;> exact (gBase ⟨e.1.1, e.2⟩).2⟩,
   Continuous.subtype_mk (hsec_b.comp (hqv.prodMk hqb)) fun e => by
     show P.proj (if e.1.2 then P.inv (sec0 (gBase ⟨e.1.1, e.2⟩)) else sec0 (gBase ⟨e.1.1, e.2⟩)) ∈ U
     cases e.1.2 <;> exact (gBase ⟨e.1.1, e.2⟩).2⟩
 {hU := hU
  hV := hV
  homeo := homeo
  fwd :=
   {base := fBase
    total := fwdTot
    proj_comp := fun _ => rfl
    inv_comp := fun e => Subtype.ext <| Prod.ext rfl <| by
     let co := cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)
     have hdich := tOd hd e.1.1 co e.1.2
     have hne := tOF hd e.1.1 co
     show @ite Bool (tF hd e.1.1 e.1.2 = co) (Classical.propDecidable _) false true = !(@ite Bool (e.1.2 = co) (Classical.propDecidable _) false true)
     rcases hdich with he | he
     ·rw [he, if_pos rfl, if_neg hne]; rfl
     ·have hfinv : tF hd e.1.1 (tF hd e.1.1 co) = co := eq_of_heq (Sigma.mk.inj (P.inv_inv ⟨e.1.1, co⟩)).2
      rw [he, hfinv, if_pos rfl, if_neg hne]; rfl }
  bwd :=
   {base := gBase
    total := bwdTot
    proj_comp := fun e => Subtype.ext <| by
     let s := sec0 (gBase ⟨e.1.1, e.2⟩)
     show P.proj (if e.1.2 then P.inv s else s) = c.symm e.1.1
     cases e.1.2 <;> rfl
    inv_comp := fun e => Subtype.ext <| by
     let s := sec0 (gBase ⟨e.1.1, e.2⟩)
     show (if (!e.1.2) then P.inv s else s) = P.inv (if e.1.2 then P.inv s else s)
     cases e.1.2
     ·rfl
     ·exact (P.inv_inv s).symm }
  fwd_base := fun _ => rfl
  bwd_base := fun _ => rfl
  bwd_fwd := fun e => Subtype.ext <| by
   have hli : c.symm (c e.1.1) = e.1.1 := c.left_inv (hUsub e.2)
   let co := cO (m + 1) M x₀ e.1.1 (hbset e.1.1 e.2)
   have hdich := tOd hd e.1.1 co e.1.2
   have hgf : gBase (fBase ⟨e.1.1, e.2⟩) = ⟨e.1.1, e.2⟩ := Subtype.ext hli
   show (if flFun e then P.inv (sec0 (gBase (fBase ⟨e.1.1, e.2⟩))) else sec0 (gBase (fBase ⟨e.1.1, e.2⟩))) = e.1
   rw [hgf]
   by_cases he : e.1.2 = co
   ·have hf0 : flFun e = false := if_pos he
    rw [hf0]; exact Sigma.ext rfl (heq_of_eq he.symm)
   ·have hf1 : flFun e = true := if_neg he
    rw [hf1]; exact Sigma.ext rfl (heq_of_eq (hdich.resolve_left he).symm)
  fwd_bwd := fun e => by
   let u := gBase ⟨e.1.1, e.2⟩
   let co := cO (m + 1) M x₀ u.1 (hbset u.1 u.2)
   rcases e with ⟨⟨ev, eb⟩, heV⟩
   cases eb
   ·refine Subtype.ext (Prod.ext (c.right_inv heV.1) ?_)
    show @ite Bool (co = co) (Classical.propDecidable _) false true = false
    exact if_pos rfl
   ·refine Subtype.ext (Prod.ext (c.right_inv heV.1) ?_)
    show @ite Bool (tF hd u.1 co = co) (Classical.propDecidable _) false true = true
    exact if_neg (tOF hd u.1 co) }
def mP (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ : M) (U : Set M) (hU : IsOpen U) (hUsub : U ⊆ (chartAt (Euc (m + 1)) x₀).source) (p : M) (hp : p ∈ U) (A : Type) [AddCommGroup A] : A →+ CS (tO (Nat.succ_pos m) M) U (m + 1) A := let E := cOC m M x₀ hU hUsub; (E.cP (m + 1) A).comp (ePC m _ E.hV (E.homeo ⟨p, hp⟩).1 (E.homeo ⟨p, hp⟩).2 A)
lemma mP1 (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ : M) {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h : U₁ ⊆ U₂) (hU₂sub : U₂ ⊆ (chartAt (Euc (m + 1)) x₀).source) (p : M) (hp : p ∈ U₁) (A : Type) [AddCommGroup A] (a : A) : cP0 (tO (Nat.succ_pos m) M) h (m + 1) A (mP m M x₀ U₁ hU₁ (h.trans hU₂sub) p hp A a) = mP m M x₀ U₂ hU₂ hU₂sub p (h hp) A a := by
 let E₂ := cOC m M x₀ hU₂ hU₂sub
 let E₁ := cOC m M x₀ hU₁ (h.trans hU₂sub)
 let E₂' := E₂.rO hU₁ h
 let c := chartAt (Euc (m + 1)) x₀
 let V₁ : Set (Euc (m + 1)) := c.target ∩ c.symm ⁻¹' U₁
 let V₁' : Set (Euc (m + 1)) := Subtype.val '' (E₂.homeo '' (Subtype.val ⁻¹' U₁))
 have hVeq : V₁ = V₁' := by
  ext y; constructor
  ·rintro ⟨hyt, hyu⟩
   let u₂ : ↥U₂ := ⟨c.symm y, h hyu⟩
   exact ⟨E₂.homeo u₂, ⟨u₂, hyu, rfl⟩, c.right_inv hyt⟩
  ·rintro ⟨_, ⟨u₂, hu₁, rfl⟩, rfl⟩
   exact ⟨c.map_source (hU₂sub u₂.2), by
    change c.symm (c u₂.1) ∈ U₁; rw [c.left_inv (hU₂sub u₂.2)]; exact hu₁⟩
 let IdV : OC (tC (Euc (m + 1))) (tC (Euc (m + 1))) V₁ V₁' :=
  {hU := E₁.hV
   hV := E₂'.hV
   homeo :=
    {toFun := fun v => ⟨v.1, hVeq ▸ v.2⟩
     invFun := fun v => ⟨v.1, hVeq.symm ▸ v.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := Continuous.subtype_mk csv _
     continuous_invFun := Continuous.subtype_mk csv _ }
   fwd :=
    {base := ⟨fun v => ⟨v.1, hVeq ▸ v.2⟩, Continuous.subtype_mk csv _⟩
     total := ⟨fun e => ⟨e.1, hVeq ▸ e.2⟩, Continuous.subtype_mk csv _⟩
     proj_comp := fun _ => rfl
     inv_comp := fun _ => rfl }
   bwd :=
    {base := ⟨fun v => ⟨v.1, hVeq.symm ▸ v.2⟩, Continuous.subtype_mk csv _⟩
     total := ⟨fun e => ⟨e.1, hVeq.symm ▸ e.2⟩, Continuous.subtype_mk csv _⟩
     proj_comp := fun _ => rfl
     inv_comp := fun _ => rfl }
   fwd_base := fun _ => rfl
   bwd_base := fun _ => rfl
   bwd_fwd := fun _ => rfl
   fwd_bwd := fun _ => rfl }
 have hcpV₁ : c p ∈ V₁ := (E₁.homeo ⟨p, hp⟩).2
 have hcpV₁' : c p ∈ V₁' := by rwa [← hVeq]
 have hsame : mP m M x₀ U₁ hU₁ (h.trans hU₂sub) p hp A a = E₂'.cP (m + 1) A
    (ePC m V₁' E₂'.hV (c p) hcpV₁' A a) := by
  have hId : IdV.cP (m + 1) A (ePC m V₁' E₂'.hV (c p) hcpV₁' A a) = ePC m V₁ E₁.hV (c p) hcpV₁ A a := eP3 m IdV ⟨c p, hcpV₁⟩ id (ContinuousLinearEquiv.refl ℝ (Euc (m + 1))) (hasFDerivAt_id _) false ⟨fun _ => by change 0 < LinearMap.det LinearMap.id; simp, fun _ => rfl⟩
    V₁ E₁.hV hcpV₁ sRf
    (fun _ _ => rfl) (fun e _ => (Bool.false_xor e.1.2).symm) A a
  dsimp only [mP, AddMonoidHom.comp_apply]
  change E₁.cP (m + 1) A (ePC m V₁ E₁.hV (c p) hcpV₁ A a) = _
  rw [← hId, OC.cpC]
  exact OC.cpG _ E₂' (fun _ => rfl) (fun _ => rfl) (m + 1) A _
 rw [hsame, E₂.cpR hU₁ h]
 exact congrArg (E₂.cP (m + 1) A) ((ePD m).pt_push E₂'.hV E₂.hV (fun _ ⟨v, _, hv⟩ => hv ▸ v.2) (c p) hcpV₁' A a)
lemma mP2 (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ x₁ : M) {U : Set M} (hU : IsOpen U) (hsub₀ : U ⊆ (chartAt (Euc (m + 1)) x₀).source) (hsub₁ : U ⊆ (chartAt (Euc (m + 1)) x₁).source) (p : M) (hp : p ∈ U) (A : Type) [AddCommGroup A] (a : A) :
  mP m M x₀ U hU hsub₀ p hp A a = mP m M x₁ U hU hsub₁ p hp A a := by
 classical
 let hd : 1 ≤ m + 1 := Nat.succ_pos m
 let Euc' := Euc (m + 1)
 let c₀ := chartAt Euc' x₀
 let c₁ := chartAt Euc' x₁
 let tr₀ := trivializationAt Euc' (TangentSpace (𝓡 (m + 1))) x₀
 let tr₁ := trivializationAt Euc' (TangentSpace (𝓡 (m + 1))) x₁
 have hp₀ : p ∈ c₀.source := hsub₀ hp
 have hp₁ : p ∈ c₁.source := hsub₁ hp
 have hpb₀ : p ∈ tr₀.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact hp₀
 have hpb₁ : p ∈ tr₁.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact hp₁
 let E₀ := cOC m M x₀ hU hsub₀
 let E₁ := cOC m M x₁ hU hsub₁
 let H : OC (tC Euc') (tC Euc') (c₀.target ∩ c₀.symm ⁻¹' U) (c₁.target ∩ c₁.symm ⁻¹' U) :=
  {hU := E₀.hV
   hV := E₁.hV
   homeo := E₀.homeo.symm.trans E₁.homeo
   fwd := cmC E₁.fwd E₀.bwd
   bwd := cmC E₀.fwd E₁.bwd
   fwd_base := fun v => (E₁.fwd_base _).trans (congrArg E₁.homeo (E₀.bwd_base v))
   bwd_base := fun v => (E₀.fwd_base _).trans (congrArg E₀.homeo (E₁.bwd_base v))
   bwd_fwd := fun e => (congrArg E₀.fwd.total (E₁.bwd_fwd _)).trans (E₀.fwd_bwd e)
   fwd_bwd := fun e => (congrArg E₁.fwd.total (E₀.bwd_fwd _)).trans (E₁.fwd_bwd e) }
 let φ : Euc' → Euc' := c₁ ∘ c₀.symm
 let L : Euc' ≃L[ℝ] Euc' := (tr₀.continuousLinearEquivAt ℝ p hpb₀).symm.trans (tr₁.continuousLinearEquivAt ℝ p hpb₁)
 have hL_eq : L.toContinuousLinearMap = fderiv ℝ φ (c₀ p) := by
  have hclm : L.toContinuousLinearMap = (tr₁.continuousLinearMapAt ℝ p).comp (tr₀.symmL ℝ p) := ContinuousLinearMap.ext fun v => by
    show tr₁.continuousLinearEquivAt ℝ p hpb₁ (tr₀.symm p v) = (tr₁.continuousLinearMapAt ℝ p) ((tr₀.symmL ℝ p) v)
    rw [tr₀.symmL_apply (R := ℝ) hpb₀, tr₁.continuousLinearMapAt_apply ℝ]
    exact (congrFun (tr₁.coe_linearMapAt_of_mem (R := ℝ) hpb₁) (tr₀.symm p v)).symm
  rw [hclm, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hp₁, TangentBundle.symmL_trivializationAt_eq_core hp₀]
  refine ContinuousLinearMap.ext fun v => ?_
  change (tangentBundleCore (𝓡 (m + 1)) M).coordChange (achart Euc' p) (achart Euc' x₁) p ((tangentBundleCore (𝓡 (m + 1)) M).coordChange (achart Euc' x₀) (achart Euc' p) p v) = fderiv ℝ φ (c₀ p) v
  have hcc := (tangentBundleCore (𝓡 (m + 1)) M).coordChange_comp (achart Euc' x₀) (achart Euc' p) (achart Euc' x₁) p ⟨⟨hp₀, mem_chart_source Euc' p⟩, hp₁⟩ v
  rw [hcc, tangentBundleCore_coordChange_achart]
  simp [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt, φ, c₀, c₁]
 have hcompat : ContDiffOn ℝ ∞ φ (c₀.symm.trans c₁).source := by
  have hmem := (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 (m + 1))) (chart_mem_atlas Euc' x₀) (chart_mem_atlas Euc' x₁)).1
  simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, φ, c₀, c₁] using hmem
 have hsrc_open : IsOpen (c₀.symm.trans c₁).source := (c₀.symm.trans c₁).open_source
 have hq_src : c₀ p ∈ (c₀.symm.trans c₁).source := ⟨c₀.map_source hp₀, by change c₀.symm (c₀ p) ∈ c₁.source; rw [c₀.left_inv hp₀]; exact hp₁⟩
 have hdiff : DifferentiableAt ℝ φ (c₀ p) := (hcompat.differentiableOn (by simp)).differentiableAt (hsrc_open.mem_nhds hq_src)
 have hfderiv : HasFDerivAt φ L.toContinuousLinearMap (c₀ p) := by
  rw [hL_eq]; exact hdiff.hasFDerivAt
 obtain ⟨hposO, hnegO⟩ := tOc hd M x₁ x₀
 let fl : Bool := if cO (m + 1) M x₀ p hpb₀ = cO (m + 1) M x₁ p hpb₁ then false else true
 have hdet_conj : LinearMap.det ((tr₁.continuousLinearEquivAt ℝ p hpb₁).symm.toLinearEquiv.symm.trans (tr₀.continuousLinearEquivAt ℝ p hpb₀).symm.toLinearEquiv).toLinearMap = LinearMap.det L.toLinearMap := by
  let e0 : Euc' ≃ₗ[ℝ] TangentSpace (𝓡 (m + 1)) p := (tr₀.continuousLinearEquivAt ℝ p hpb₀).symm.toLinearEquiv
  have heq : ((tr₁.continuousLinearEquivAt ℝ p hpb₁).symm.toLinearEquiv.symm.trans e0).toLinearMap = e0.toLinearMap.comp (L.toLinearMap.comp e0.symm.toLinearMap) := LinearMap.ext fun v => congrArg e0 (congrArg (tr₁.continuousLinearEquivAt ℝ p hpb₁) (e0.apply_symm_apply v).symm)
  exact (congrArg LinearMap.det heq).trans (LinearMap.det_conj L.toLinearMap e0)
 have hsign : fl = false ↔ 0 < LinearMap.det L.toLinearMap := by
  dsimp [fl]
  split_ifs with he
  ·refine ⟨fun _ => ?_, fun _ => rfl⟩
   have hr : (tS (m + 1) M p).r _ _ := Quotient.exact he.symm
   exact hdet_conj ▸ hr
  ·refine ⟨fun h => by simp at h, fun hpos => False.elim (he ?_)⟩
   have hr : (tS (m + 1) M p).r (tr₁.continuousLinearEquivAt ℝ p hpb₁).symm.toLinearEquiv
     (tr₀.continuousLinearEquivAt ℝ p hpb₀).symm.toLinearEquiv := by
    show 0 < LinearMap.det _; rwa [hdet_conj]
   exact (Quotient.sound hr).symm
 let OM : Set M := if cO (m + 1) M x₀ p hpb₀ = cO (m + 1) M x₁ p hpb₁ then
   {x : M | ∃ (h1 : x ∈ tr₁.baseSet) (h0 : x ∈ tr₀.baseSet), cO (m + 1) M x₁ x h1 = cO (m + 1) M x₀ x h0 }
  else
   {x : M | ∃ (h1 : x ∈ tr₁.baseSet) (h0 : x ∈ tr₀.baseSet), cO (m + 1) M x₁ x h1 = tF hd x (cO (m + 1) M x₀ x h0) }
 have hOM_open : IsOpen OM := by dsimp [OM]; split_ifs <;> [exact hposO; exact hnegO]
 have hpOM : p ∈ OM := by
  dsimp [OM]; split_ifs with he
  ·exact ⟨hpb₁, hpb₀, he.symm⟩
  ·refine ⟨hpb₁, hpb₀, ?_⟩
   have hdich := tOd hd p (cO (m + 1) M x₀ p hpb₀) (cO (m + 1) M x₁ p hpb₁)
   exact hdich.resolve_left fun h10 => he h10.symm
 let W : Set Euc' := c₀.target ∩ c₀.symm ⁻¹' (U ∩ OM)
 have hW : IsOpen W := c₀.continuousOn_invFun.isOpen_inter_preimage c₀.open_target (hU.inter hOM_open)
 let u₀ : ↥(c₀.target ∩ c₀.symm ⁻¹' U) := E₀.homeo ⟨p, hp⟩
 have huW : u₀.1 ∈ W := ⟨c₀.map_source hp₀, by
  change c₀.symm (c₀ p) ∈ U ∩ OM; rw [c₀.left_inv hp₀]; exact ⟨hp, hpOM⟩⟩
 have hWU : W ⊆ c₀.target ∩ c₀.symm ⁻¹' U := fun _ hy => ⟨hy.1, hy.2.1⟩
 have hflW : ∀ e : (dcR (tC Euc') (c₀.target ∩ c₀.symm ⁻¹' U)).Total, e.1.1 ∈ W → (H.fwd.total e).1.2 = xor fl e.1.2 := fun e heW => by
  have hxOM : c₀.symm e.1.1 ∈ OM := heW.2.2
  have hfinv : ∀ (x : M) (o : TO (m + 1) M x), tF hd x (tF hd x o) = o := fun x o =>
   eq_of_heq (Sigma.mk.inj ((tO hd M).inv_inv ⟨x, o⟩)).2
  have h0case : (H.fwd.total ⟨(e.1.1, false), e.2⟩).1.2 = fl := by
   have hsub1 : c₀.symm e.1.1 ∈ (tr₁.baseSet) := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hsub₁ e.2.2
   have hsub0 : c₀.symm e.1.1 ∈ (tr₀.baseSet) := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hsub₀ e.2.2
   show @ite Bool (cO (m + 1) M x₀ (c₀.symm e.1.1) hsub0 = cO (m + 1) M x₁ (c₀.symm e.1.1) hsub1) (Classical.propDecidable _) false true = fl
   dsimp [OM, fl] at hxOM ⊢
   split_ifs at hxOM with he
   ·rw [if_pos he]; obtain ⟨_, _, h10⟩ := hxOM; exact if_pos h10.symm
   ·rw [if_neg he]; obtain ⟨_, _, h10⟩ := hxOM
    exact if_neg fun hc => tOF hd _ _ (hc ▸ h10).symm
  cases hb : e.1.2 with
  | false =>
   have : e = ⟨(e.1.1, false), e.2⟩ := Subtype.ext (Prod.ext rfl hb)
   rw [this, h0case]; cases fl <;> rfl
  | true =>
   have heinv : H.fwd.total ((dcR (tC Euc') _).inv ⟨(e.1.1, false), e.2⟩) = (dcR (tC Euc') _).inv (H.fwd.total ⟨(e.1.1, false), e.2⟩) := H.fwd.inv_comp ⟨(e.1.1, false), e.2⟩
   have : e = (dcR (tC Euc') _).inv ⟨(e.1.1, false), e.2⟩ := Subtype.ext (Prod.ext rfl hb)
   rw [this, heinv]
   show (!(H.fwd.total ⟨(e.1.1, false), e.2⟩).1.2) = xor fl true
   rw [h0case]; cases fl <;> rfl
 have hHu : (H.homeo u₀).1 = (E₁.homeo ⟨p, hp⟩).1 := by
  change c₁ (c₀.symm (c₀ p)) = c₁ p; rw [c₀.left_inv hp₀]
 have hHpt : H.cP (m + 1) A (ePC m _ E₁.hV (H.homeo u₀).1 (H.homeo u₀).2 A a) = ePC m _ E₀.hV u₀.1 u₀.2 A a := eP3 m H u₀ φ L hfderiv fl hsign W hW huW hWU (fun _ _ => rfl) hflW A a
 have hcomp : E₀.cP (m + 1) A (H.cP (m + 1) A (ePC m _ E₁.hV (H.homeo u₀).1 (H.homeo u₀).2 A a)) = E₁.cP (m + 1) A (ePC m _ E₁.hV (E₁.homeo ⟨p, hp⟩).1 (E₁.homeo ⟨p, hp⟩).2 A a) := by
  have hpteq : ePC m _ E₁.hV (H.homeo u₀).1 (H.homeo u₀).2 A a = ePC m _ E₁.hV (E₁.homeo ⟨p, hp⟩).1 (E₁.homeo ⟨p, hp⟩).2 A a := by
   congr 2
  let E₀H : OC (tO hd M) (tC Euc') U (c₁.target ∩ c₁.symm ⁻¹' U) :=
   {hU := E₀.hU
    hV := H.hV
    homeo := E₀.homeo.trans H.homeo
    fwd := cmC H.fwd E₀.fwd
    bwd := cmC E₀.bwd H.bwd
    fwd_base := fun u => (H.fwd_base _).trans (congrArg H.homeo (E₀.fwd_base u))
    bwd_base := fun w => (E₀.bwd_base _).trans (congrArg E₀.homeo.symm (H.bwd_base w))
    bwd_fwd := fun e => (congrArg E₀.bwd.total (H.bwd_fwd _)).trans (E₀.bwd_fwd e)
    fwd_bwd := fun e => (congrArg H.fwd.total (E₀.fwd_bwd _)).trans (H.fwd_bwd e) }
  have hc1 : E₀.cP (m + 1) A (H.cP (m + 1) A (ePC m _ E₁.hV (H.homeo u₀).1 (H.homeo u₀).2 A a)) = E₀H.cP (m + 1) A (ePC m _ E₁.hV (H.homeo u₀).1 (H.homeo u₀).2 A a) := E₀.cpC H (m + 1) A _
  rw [hc1, hpteq]
  exact OC.cpG E₀H E₁ (fun e => congrArg E₁.fwd.total (E₀.bwd_fwd e)) (fun v => E₀.homeo.symm_apply_apply (E₁.homeo.symm v)) (m + 1) A _
 dsimp only [mP, AddMonoidHom.comp_apply]
 exact (congrArg (E₀.cP (m + 1) A) hHpt).symm.trans hcomp
def mPC (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (U : Set M) (hU : IsOpen U) (p : M) (hp : p ∈ U) (A : Type) [AddCommGroup A] : A →+ CS (tO (Nat.succ_pos m) M) U (m + 1) A := let U₀ : Set M := U ∩ (chartAt (Euc (m + 1)) p).source
 have hU₀ : IsOpen U₀ := hU.inter (chartAt (Euc (m + 1)) p).open_source
 (cP0 (tO (Nat.succ_pos m) M) Set.inter_subset_left (m + 1) A).comp (mP m M p U₀ hU₀ sIR p ⟨hp, mem_chart_source _ p⟩ A)
lemma mP0 (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ : M) {U : Set M} (hU : IsOpen U) (hUsub : U ⊆ (chartAt (Euc (m + 1)) x₀).source) (p : M) (hp : p ∈ U) (A : Type) [AddCommGroup A] (a : A) :
  mPC m M U hU p hp A a = mP m M x₀ U hU hUsub p hp A a := by
 let U₀ : Set M := U ∩ (chartAt (Euc (m + 1)) p).source
 have hU₀ : IsOpen U₀ := hU.inter (chartAt (Euc (m + 1)) p).open_source
 have hp₀ : p ∈ U₀ := ⟨hp, mem_chart_source _ p⟩
 change cP0 _ Set.inter_subset_left (m + 1) A (mP m M p U₀ hU₀ sIR p hp₀ A a) = _
 rw [mP2 m M p x₀ hU₀ Set.inter_subset_right (sIL.trans hUsub) p hp₀ A a, mP1 m M x₀ hU₀ hU sIL hUsub p hp₀ A a]
def mPD (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] : LP M (tO (Nat.succ_pos m) M) (m + 1) where
 hnbhd := hCN (m + 1) M
 pt := mPC m M
 pt_push {U₁ U₂} hU₁ hU₂ h p hp A _ a := by
  dsimp only [mPC, AddMonoidHom.comp_apply]
  rw [cPc, ← mP1 m M p (hU₁.inter (chartAt _ p).open_source) (hU₂.inter (chartAt _ p).open_source) (Set.inter_subset_inter_left _ h) sIR p ⟨hp, mem_chart_source _ p⟩ A a, cPc]
 pt_loc U hU p hp := by
  let W : Set M := U ∩ (chartAt (Euc (m + 1)) p).source
  have hW : IsOpen W := hU.inter (chartAt (Euc (m + 1)) p).open_source
  have hpW : p ∈ W := ⟨hp, mem_chart_source _ p⟩
  let E := cOC m M p hW sIR
  obtain ⟨V', hV', hpV', hV'sub, hV'loc⟩ := (ePD m).pt_loc _ E.hV (E.homeo ⟨p, hpW⟩).1 (E.homeo ⟨p, hpW⟩).2
  let W' : Set M := Subtype.val '' (E.homeo ⁻¹' (Subtype.val ⁻¹' V'))
  have hW' : IsOpen W' := hW.isOpenMap_subtype_val _ ((hV'.preimage csv).preimage E.homeo.continuous)
  have hpW' : p ∈ W' := ⟨⟨p, hpW⟩, hpV', rfl⟩
  have hW'W : W' ⊆ W := fun _ ⟨w, _, hw⟩ => hw ▸ w.2
  refine ⟨W', hW', hpW', hW'W.trans sIL, fun q hq A _ a => ?_⟩
  obtain ⟨⟨q, hqW⟩, hqV', rfl⟩ := hq
  have heq : ∀ (z : M) (hz : z ∈ W), mPC m M U hU z hz.1 A a = cP0 (tO (Nat.succ_pos m) M) Set.inter_subset_left (m + 1) A (E.cP (m + 1) A
       (ePC m _ E.hV (E.homeo ⟨z, hz⟩).1 (E.homeo ⟨z, hz⟩).2 A a)) := fun z hz => by
   have h1 : cP0 (tO (Nat.succ_pos m) M) Set.inter_subset_left (m + 1) A
     (mPC m M W hW z hz A a) = mPC m M U hU z hz.1 A a := by
    dsimp only [mPC, AddMonoidHom.comp_apply]
    rw [cPc, ← mP1 m M z (hW.inter (chartAt _ z).open_source) (hU.inter (chartAt _ z).open_source) (Set.inter_subset_inter_left _ sIL) sIR z ⟨hz, mem_chart_source _ z⟩ A a, cPc]
   rw [← h1, mP0 m M p hW sIR z hz A a]; rfl
  rw [heq q hqW, heq p hpW]
  congr 2
  exact hV'loc (E.homeo ⟨q, hqW⟩).1 hqV' A a
 pt_coeff U hU p hp {A B} _ _ φ a := by
  let E := cOC m M p (hU.inter (chartAt (Euc (m + 1)) p).open_source) sIR
  let hp0 : p ∈ U ∩ (chartAt (Euc (m + 1)) p).source := ⟨hp, mem_chart_source _ p⟩
  dsimp only [mPC, mP, AddMonoidHom.comp_apply]
  rw [cCp, OC.cpF]
  exact congrArg (cP0 _ Set.inter_subset_left (m + 1) B) (congrArg (E.cP (m + 1) B) ((ePD m).pt_coeff _ E.hV (E.homeo ⟨p, hp0⟩).1 (E.homeo ⟨p, hp0⟩).2 φ a))
lemma gOm (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] (x₀ : M) {U : Set M} (hU : IsOpen U) (hUsub : U ⊆ (chartAt (Euc (m + 1)) x₀).source) :
  (mPD m M).GO U := by
 let E := cOC m M x₀ hU hUsub
 exact (mPD m M).goE (ePD m) E (fun u A _ a => (mP0 m M x₀ hU hUsub u.1 u.2 A a).symm) (gO0 m _ E.hV)
abbrev CO (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc (m + 1)) M] : Type :=
 {U : Set M // IsOpen U ∧ ∃ x₀ : M, U ⊆ (chartAt (Euc (m + 1)) x₀).source }
def lC {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc (m + 1)) M] (L : List (CO m M)) : Set M := L.foldr (fun u acc => u.1 ∪ acc) ∅
lemma gO (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M] : ∀ (n : ℕ) (L : List (CO m M)), L.length = n → (mPD m M).GO (lC L)
 | 0, L, hlen => by
  cases L with
  | nil => exact (mPD m M).go0
  | cons _ _ => simp at hlen
 | n + 1, L, hlen => by
  cases L with
  | nil => simp at hlen
  | cons u us =>
   have hus : us.length = n := Nat.succ.inj hlen
   obtain ⟨x₀, hx₀⟩ := u.2.2
   let interL : List (CO m M) := us.map fun u' =>
    ⟨u.1 ∩ u'.1, u.2.1.inter u'.2.1, x₀, sIL.trans hx₀⟩
   have hinter_eq : u.1 ∩ lC us = lC interL := by
    clear hus hlen
    induction us with
    | nil => simp [lC, interL]
    | cons u' tl ih =>
     change u.1 ∩ (u'.1 ∪ lC tl) = (u.1 ∩ u'.1) ∪ lC _
     rw [Set.inter_union_distrib_left, ih]
   refine (mPD m M).goU (gOm m M x₀ u.2.1 hx₀) (gO m M n us hus) ?_
   change (mPD m M).GO (u.1 ∩ lC us)
   rw [hinter_eq]
   exact gO m M n interL (by simp [interL, hus])
theorem tC5 {d : ℕ} (hd : 1 ≤ d) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EucS d) M] [IsManifold (𝓡 d) ∞ M] {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (hφ : Function.Injective φ) :
  Function.Injective (tCM (tO hd M) φ d) := by
 classical
 obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
 have hgood_univ : (mPD m M).GO Set.univ := by
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover (fun x₀ : M => (chartAt (Euc (m + 1)) x₀).source) (fun x₀ => (chartAt (Euc (m + 1)) x₀).open_source) fun x _ => Set.mem_iUnion.2 ⟨x, mem_chart_source (Euc (m + 1)) x⟩
  let L : List (CO m M) := F.toList.map fun x₀ =>
   ⟨(chartAt (Euc (m + 1)) x₀).source, (chartAt (Euc (m + 1)) x₀).open_source, x₀, sRf⟩
  have hmem_list : ∀ (xs : List M) (x x₀ : M), x₀ ∈ xs → x ∈ (chartAt (Euc (m + 1)) x₀).source → x ∈ lC (xs.map fun z =>
     ⟨(chartAt (Euc (m + 1)) z).source, (chartAt (Euc (m + 1)) z).open_source, z, sRf⟩) := by
   intro xs x x₀ hm hx
   induction xs with
   | nil => cases hm
   | cons y ys ih =>
    rcases List.mem_cons.1 hm with rfl | htl
    ·exact Or.inl hx
    ·exact Or.inr (ih htl)
  have hLU : lC L = Set.univ := Set.eq_univ_of_forall fun x => by
   obtain ⟨x₀, hx₀F, hx⟩ := Set.mem_iUnion₂.1 (hFcov (Set.mem_univ x))
   exact hmem_list F.toList x x₀ (Finset.mem_toList.2 hx₀F) hx
  rw [← hLU]
  exact gO m M L.length L rfl
 obtain ⟨hU, _, hbij⟩ := hgood_univ
 let P := tO (Nat.succ_pos m) M
 suffices hker : ∀ x : TH P (m + 1) A, tCM P φ (m + 1) x = 0 → x = 0 by
  intro x₁ x₂ he
  exact sub_eq_zero.1 (hker (x₁ - x₂) (by rw [map_sub, he, sub_self]))
 intro x hx
 obtain ⟨y, rfl⟩ := (cU P (m + 1) A).surjective x
 rw [cUE] at hx
 have hy : cC P Set.univ φ (m + 1) y = 0 := (cU P (m + 1) B).injective (hx.trans (map_zero _).symm)
 obtain ⟨f, rfl⟩ := (hbij A).2 y
 rw [(mPD m M).ceF Set.univ hU φ f] at hy
 have hfB : f.mapRange φ φ.map_zero = 0 := (hbij B).1 (hy.trans (map_zero _).symm)
 have hfA : f = 0 := by
  ext C
  have hC : φ (f C) = φ 0 := by
   rw [φ.map_zero]; exact congrFun (congrArg DFunLike.coe hfB) C
  exact hφ hC
 rw [hfA, map_zero, map_zero]
end
end OMA.P_mo_320907

theorem OMA.solution : type_of% @OMA.S_mo_320907.main := by
  refine ⟨OMA.P_mo_320907.bO0 le_rfl,
    OMA.P_mo_320907.eUw.1, fun w1One hw1 d hd => ?_⟩
  have hw1_eq : w1One = OMA.P_mo_320907.tC6
      (OMA.S_mo_320907.boOrientCover (d := 1) le_rfl)
      (OMA.P_mo_320907.bOC le_rfl) :=
    OMA.P_mo_320907.eUw.2 w1One hw1
  refine ⟨OMA.P_mo_320907.bO0 hd,
    OMA.P_mo_320907.eUb hd, fun bdet _ M _ _ _ _ _ => ?_⟩
  let P := OMA.S_mo_320907.tangentOrientCover hd M
  have hPcov : OMA.S_mo_320907.IsTwoSheetedCover P :=
    OMA.P_mo_320907.tO1 hd M
  have hPfree : ∀ e : P.Total, P.inv e ≠ e := hPcov.2.2.1
  refine ⟨hPcov, OMA.P_mo_320907.nt hd M, fun c => ?_⟩
  have hw1TM : c.orientMap.pullback 1 ℤ (bdet.pullback 1 ℤ w1One) =
      OMA.P_mo_320907.tC6 P hPfree := by
    rw [hw1_eq,
      OMA.P_mo_320907.ptC (OMA.P_mo_320907.bOC hd)
        (OMA.P_mo_320907.bOC le_rfl) bdet,
      OMA.P_mo_320907.ptC hPfree (OMA.P_mo_320907.bOC hd)
        c.orientMap]
  refine ⟨by rw [hw1TM]; exact OMA.P_mo_320907.tz P hPfree,
    fun n hn x => ?_⟩
  have hinj_twoPow : Function.Injective (OMA.S_mo_320907.twoPowMulMap P hn d) := by
    change Function.Injective (OMA.P_mo_320907.pM P hn d)
    rw [OMA.P_mo_320907.tPM P hn d]
    exact (OMA.P_mo_320907.tC5 hd M
      (OMA.S_mo_320907.twoPowSubOneHom hn)
      (OMA.P_mo_320907.tP0 hn)).comp
      (OMA.P_mo_320907.z2 hPcov d)
  refine ⟨hinj_twoPow,
    OMA.P_mo_320907.eU0 M n (Nat.sub_add_cancel hd) x,
    OMA.P_mo_320907.eU P hd _ x,
    fun y z hy hz => ?_⟩
  have hz' : OMA.S_mo_320907.IsTwistedCup P hd (OMA.P_mo_320907.tC6 P hPfree) x z := by
    rwa [hw1TM] at hz
  have hmul2_inj : Function.Injective
      (OMA.P_mo_320907.tCM P (OMA.P_mo_320907.mTH n) d) :=
    OMA.P_mo_320907.tC5 hd M (OMA.P_mo_320907.mTH n)
      (OMA.P_mo_320907.mT3 n)
  have hdiff0 := OMA.P_mo_320907.mTw P hPfree hd hn x y z hy hz'
  exact sub_eq_zero.1 (hmul2_inj (hdiff0.trans (map_zero _).symm))
