import OMAReductions.R_Erdos509_erdos_509_R4
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.Polynomial.Reverse

/-
SPDX-License-Identifier: Apache-2.0
Original development and exposition by Leo Gao (AI-assisted).
Adapted from https://github.com/Leo66Gao/erdos509-palomar/tree/54ebacfd169df0bb6e1002b40183d8d706f95416
Palomar registration PALOMAR-2026-12-19-000181.
Original source: https://github.com/Leo66Gao/solved-conjectures/tree/e52c9e7448338f04f1aaee11718ae06c9d41f407/45-erdos-509-rotational-lemniscates
This version combines modules and adapts the proof to Lean v4.33.1 and the upstream statement.
Copyright 2025 The Formal Conjectures Authors (bounded disc cover and theorem statement).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! Transfer to compact pieces and finite disk assembly. -/

noncomputable section

namespace Split509
open Polynomial Set Metric Topology Filter

def level (f : ℂ[X]) := {z : ℂ | ‖f.eval z‖ ≤ 1}

def body (q : ℂ[X]) (r : ℝ) : Set ℂ := {z | ‖q.eval z‖ ≤ r ^ q.natDegree}

def scales (S : Set ℂ) :=
  {s : ℝ | 0 ≤ s ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q s}

def cap (S : Set ℂ) : ℝ := sInf (scales S)

structure Piece (f : ℂ[X]) (S : Set ℂ) : Prop where
  ne : S.Nonempty
  sub : S ⊆ level f
  compact : IsCompact S
  rest : IsCompact (level f \ S)

variable {f q : ℂ[X]} {S A B : Set ℂ} {r : ℝ}

theorem whole (hn : f.natDegree ≠ 0) : Piece f (level f) := by
  obtain ⟨z, hz⟩ := (f.isOpenQuotientMap_eval hn).surjective 0
  refine ⟨⟨z, by simp [level, hz]⟩, Subset.rfl, ?_, by simp⟩
  simpa [level, preimage, closedBall, dist_zero_right] using
    (f.isProperMap_eval (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hn))).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) 1)

theorem onto {t : ℝ} (hn : f.natDegree ≠ 0) (ha : A.Nonempty) (ca : IsCompact A)
    (cb : IsCompact B) (hd : Disjoint A B) (he : {z | ‖f.eval z‖ ≤ t} = A ∪ B) :
    closedBall (0 : ℂ) t ⊆ f.eval '' A := by
  have hsub : A ⊆ Bᶜ := Set.disjoint_left.1 hd
  intro y hy
  by_contra h0
  obtain ⟨z,hz⟩ := ha
  obtain ⟨_,hw,⟨v,hv,rfl⟩,hv'⟩ := (convex_closedBall (0 : ℂ) t).isPreconnected _ _
    ((f.isOpenQuotientMap_eval hn).isOpenMap _ cb.isClosed.isOpen_compl)
    (ca.image f.continuous).isClosed.isOpen_compl
    (fun w _ => (em (w ∈ f.eval '' A)).imp (image_mono hsub ·) id)
    ⟨_, by simpa using he.ge (Or.inl hz), z, hsub hz, rfl⟩ ⟨y,hy,h0⟩
  exact hv ((he.le (show ‖f.eval v‖ ≤ t by simpa using hw)).resolve_left fun h => hv' ⟨v,h,rfl⟩)

theorem onto_piece (hn : f.natDegree ≠ 0) (h : Piece f S) :
    closedBall (0 : ℂ) 1 ⊆ f.eval '' S :=
  onto hn h.ne h.compact h.rest disjoint_sdiff_right (union_sdiff_cancel h.sub).symm

theorem child (h : Piece f S) (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : S = A ∪ B) : Piece f A := by
  have hs : A ⊆ S := he.symm ▸ subset_union_left
  refine ⟨ha, hs.trans h.sub, ca, ?_⟩
  have hr : level f \ A = (level f \ S) ∪ B := by
    have := h.sub
    rw [Set.disjoint_left] at hd
    grind
  rw [hr]
  exact h.rest.union cb

open scoped Classical

def rootsIn (f : ℂ[X]) (S : Set ℂ) : Finset ℂ :=
  f.roots.toFinset.filter (· ∈ S)

theorem roots_pos (hm : f.Monic) (hn : f.natDegree ≠ 0) (h : Piece f S) :
    0 < (rootsIn f S).card := by
  obtain ⟨z,hz,he⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  exact Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots hm.ne_zero).2 he),hz⟩⟩

theorem roots_add (f : ℂ[X]) (hd : Disjoint A B) :
    (rootsIn f (A ∪ B)).card = (rootsIn f A).card + (rootsIn f B).card := by
  classical
  have he : rootsIn f (A ∪ B) = rootsIn f A ∪ rootsIn f B := by
    ext z
    simp [rootsIn, and_or_left]
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Set.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

def Cover (S : Set ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → ℂ) (R : ι → ℝ),
    Fintype.card ι ≤ n ∧ (∀ i, 0 < R i) ∧ (∑ i, R i) ≤ r ∧
      ∀ z ∈ S, ∃ i, dist z (C i) ≤ R i

theorem join {m n : ℕ} {r s : ℝ} (ha : Cover A r m) (hb : Cover B s n) :
    Cover (A ∪ B) (r+s) (m+n) := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := ha
  obtain ⟨κ,fk,d,v,hk,hv,ht,hd⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u v, by simp; omega,
    Sum.forall.2 ⟨hu, hv⟩, by simp; linarith, ?_⟩
  rintro z (h|h)
  · obtain ⟨i,h⟩ := hc z h; exact ⟨.inl i,h⟩
  · obtain ⟨i,h⟩ := hd z h; exact ⟨.inr i,h⟩

lemma norm_eval_factors {q : ℂ[X]} (hm : q.Monic) (z : ℂ) :
    ‖q.eval z‖ = (q.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)

theorem project_root (hs : S.Nonempty) (u : ℂ) :
    ∃ v ∈ closedConvexHull ℝ S, ∀ z ∈ S, ‖z-v‖ ≤ ‖z-u‖ := by
  have hh : S ⊆ closedConvexHull ℝ S := subset_closedConvexHull
  have hc : Convex ℝ (closedConvexHull ℝ S) := convex_closedConvexHull
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex (hs.mono hh)
    isClosed_closedConvexHull.isComplete hc u
  refine ⟨v,hv,fun z hz => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he z (hh hz)
  have heq := norm_sub_sq_real (u-v) (z-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u z] at heq
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (z-u),norm_nonneg (z-v)]

theorem project_polynomial (hs : S.Nonempty) (hm : q.Monic) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ w ∈ p.roots, w ∈ closedConvexHull ℝ S) ∧
      ∀ z ∈ S, ‖p.eval z‖ ≤ ‖q.eval z‖ := by
  choose v hv hd using project_root hs
  have hp := monic_multisetProd_X_sub_C (q.roots.map v)
  refine ⟨_,hp,?_,by rw [roots_multiset_prod_X_sub_C]; exact Multiset.forall_mem_map_iff.2 fun t _ => hv t,
    fun z hz => ?_⟩
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  · rw [norm_eval_factors hp,norm_eval_factors hm,roots_multiset_prod_X_sub_C,Multiset.map_map]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun x _ => hd x z hz

theorem scales_nonempty (hs : IsCompact S) : (scales S).Nonempty := by
  obtain ⟨R,hR,h⟩ := hs.isBounded.exists_pos_norm_le
  exact ⟨R,hR.le,X,monic_X,by simp,fun z hz => by simpa [body] using h z hz⟩

theorem cap_mono (h : A ⊆ B) (hb : IsCompact B) : cap A ≤ cap B := by
  apply le_csInf (scales_nonempty hb)
  rintro r ⟨hr,q,hm,hn,hq⟩
  exact csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨hr,q,hm,hn,h.trans hq⟩

theorem cap_nonneg (hs : IsCompact S) : 0 ≤ cap S :=
  le_csInf (scales_nonempty hs) (fun _ h => h.1)

theorem enclosure (hs : S.Nonempty) (hk : IsCompact S) (hr : cap S < r) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q r ∧
      ∀ w ∈ q.roots, w ∈ closedConvexHull ℝ S := by
  obtain ⟨s,⟨hs0,p,hp,hn,hps⟩,hsr⟩ := exists_lt_of_csInf_lt (scales_nonempty hk) hr
  obtain ⟨q,hq,hdeg,hw,hdom⟩ := project_polynomial hs hp
  refine ⟨q,hq,hdeg ▸ hn,fun z hz => ?_,hw⟩
  have := (hdom z hz).trans (le_trans (hps hz) (pow_le_pow_left₀ hs0 hsr.le _))
  rwa [← hdeg] at this

theorem cut_nonempty (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (hroots : ∀ w ∈ q.roots, w ∈ closedConvexHull ℝ S) (hsq : S ⊆ body q r)
    (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B) (hd : Disjoint A B)
    (he : body q r = A ∪ B) (sep : Disjoint (closedConvexHull ℝ A) (closedConvexHull ℝ B)) :
    (S ∩ A).Nonempty := by
  obtain ⟨w,hw,h0⟩ := onto hn ha ca cb hd he (mem_closedBall_self (pow_pos hr _).le)
  by_contra h
  exact Set.disjoint_left.1 sep (subset_closedConvexHull hw) ((closedConvexHull ℝ).monotone
    (fun z hz => (hsq.trans he.le hz).resolve_left fun ha => h ⟨z,hz,ha⟩ : S ⊆ B)
    (hroots w ((mem_roots hm.ne_zero).2 h0)))

def marked (f : ℂ[X]) (A : Set ℂ) := A ∩ {z | f.eval z = 0}

theorem piece_sub_of_marked_sub (hn : f.natDegree ≠ 0) (ha : Piece f A) (hb : Piece f B)
    (h : marked f A ⊆ marked f B) : A ⊆ B := by
  intro z hz
  by_contra hbz
  have := ha.sub
  have := hb.sub
  have he : A \ B = A ∩ (level f \ B) := by grind
  have he' : level f \ (A \ B) = (level f \ A) ∪ B := by grind
  obtain ⟨w,⟨hw,hwb⟩,h0⟩ := onto_piece (S := A \ B) hn ⟨⟨z,hz,hbz⟩,sdiff_subset.trans ha.sub,
    he.symm ▸ ha.compact.inter hb.rest,he'.symm ▸ ha.rest.union hb.compact⟩
    (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  exact hwb (h ⟨hw,h0⟩).1

theorem finite_pieces (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    {A | Piece f A}.Finite :=
  (finite_setOfPred_isRoot hm.ne_zero).powerset.of_injOn (f := marked f)
    (fun _ _ => inter_subset_right) fun A ha B hb h =>
      (piece_sub_of_marked_sub hn ha hb h.le).antisymm (piece_sub_of_marked_sub hn hb ha h.ge)

def parts (S : Set ℂ) : Set (Set ℂ × Set ℂ) :=
  {u | u.1.Nonempty ∧ u.2.Nonempty ∧ IsCompact u.1 ∧ IsCompact u.2 ∧
    Disjoint u.1 u.2 ∧ S = u.1 ∪ u.2}

lemma parts_finite (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S) :
    (parts S).Finite := by
  apply ((finite_pieces hm hn).prod (finite_pieces hm hn)).subset
  rintro ⟨A,B⟩ ⟨ha,hb,ca,cb,hd,he⟩
  exact ⟨child hs ha ca cb hd he,child hs hb cb ca hd.symm (he.trans (union_comm _ _))⟩

def alternative (S : Set ℂ) (r : ℝ) : Prop :=
  (∃ z, S ⊆ closedBall z (2*r)) ∨ ∃ u ∈ parts S, cap u.1 + cap u.2 ≤ r

lemma disk_budgets_closed (hs : S.Nonempty) (a : ℝ) :
    IsClosed {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} := by
  obtain ⟨w,hw⟩ := hs
  let C := ⋂ z ∈ S, {v : ℝ × ℂ | dist z v.2 ≤ 2*v.1}
  have hc : IsClosed C := isClosed_biInter fun z _ => isClosed_le (by fun_prop) (by fun_prop)
  have he : {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} =
      Prod.fst '' (Icc a (a+1) ×ˢ closedBall w (2*(a+1)) ∩ C) := by
    ext r
    constructor
    · rintro ⟨hr,c,hd⟩
      exact ⟨⟨r,c⟩,⟨⟨hr,(by linarith [dist_comm c w, mem_closedBall.1 (hd hw), hr.2] :
        dist c w ≤ _)⟩,mem_iInter₂.2 hd⟩,rfl⟩
    · rintro ⟨⟨r,c⟩,⟨⟨hr,_⟩,hc'⟩,rfl⟩
      exact ⟨hr,c,fun z hz => mem_iInter₂.1 hc' z hz⟩
  rw [he]
  exact (((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right hc).image
    continuous_fst).isClosed

def BodySplit : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2 * r)) ∨
    ∃ A B : Set ℂ, A.Nonempty ∧ B.Nonempty ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ body q r = A ∪ B ∧
      Disjoint (closedConvexHull ℝ A) (closedConvexHull ℝ B) ∧ cap A + cap B ≤ r

theorem transfer (H : BodySplit) (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S) :
    alternative S (cap S) := by
  have h : ∀ r > cap S, alternative S r := by
    intro r hr
    have hr' := (cap_nonneg hs.compact).trans_lt hr
    obtain ⟨q,hq,hdeg,hsq,hroots⟩ := enclosure hs.ne hs.compact hr
    rcases H q r hq hdeg hr' with ⟨c,hc⟩ | ⟨A,B,ha,hb,ca,cb,hd,he,sep,hcost⟩
    · exact Or.inl ⟨c,hsq.trans hc⟩
    exact Or.inr ⟨⟨S ∩ A,S ∩ B⟩,⟨cut_nonempty hq hdeg hr' hroots hsq ha ca cb hd he sep,
      cut_nonempty hq hdeg hr' hroots hsq hb cb ca hd.symm (he.trans (union_comm _ _)) sep.symm,
      hs.compact.inter ca,hs.compact.inter cb,hd.mono inter_subset_right inter_subset_right,
      (inter_eq_left.2 (hsq.trans he.le)).symm.trans (inter_union_distrib_left _ _ _)⟩,
      (add_le_add (cap_mono inter_subset_right ca) (cap_mono inter_subset_right cb)).trans hcost⟩
  let a := cap S
  let D := {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)}
  let P := ⋃ u ∈ parts S, Ici (cap u.1 + cap u.2)
  have hc : IsClosed (D ∪ P) := (disk_budgets_closed hs.ne a).union
    ((parts_finite hm hn hs).isClosed_biUnion (fun _ _ => isClosed_Ici))
  have ha : a ∈ D ∪ P := by
    apply hc.mem_of_tendsto (show Tendsto id (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (show a < a+1 by linarith)] with r hr
    rcases h r hr.1 with hd | ⟨u,hu,hle⟩
    · exact Or.inl ⟨⟨hr.1.le,hr.2⟩,hd⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨u,hu,hle⟩)
  rcases ha with hd|hp
  · exact Or.inl hd.2
  · obtain ⟨u,hu,hle⟩ := mem_iUnion₂.mp hp
    exact Or.inr ⟨u,hu,hle⟩

theorem cover_piece {S : Set ℂ} (H : BodySplit) (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (h : Piece f S) : Cover S (2 * cap S) (rootsIn f S).card := by
  rcases transfer H hm hn h with ⟨c,hc⟩ | ⟨w,⟨ha,hb,ca,cb,hd,he⟩,hcost⟩
  · exact ⟨Unit, inferInstance, fun _ => c, fun _ => 2 * cap S,
      by simpa using roots_pos hm hn h, fun _ => not_le.1 fun hr => zero_ne_one
        ((((subsingleton_closedBall c hr).anti hc).image _).anti (onto_piece hn h) (by simp) (by simp)),
      by simp, fun _ hz => ⟨(), mem_closedBall.mp (hc hz)⟩⟩
  · have hA := child h ha ca cb hd he
    have hB := child h hb cb ca hd.symm (he.trans (union_comm _ _))
    have hadd := congrArg (fun T => (rootsIn f T).card) he
    rw [roots_add f hd] at hadd
    have hpa := roots_pos hm hn hA
    have hpb := roots_pos hm hn hB
    obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ :=
      join (cover_piece H hm hn hA) (cover_piece H hm hn hB)
    exact ⟨ι,fi,c,u,hi.trans hadd.ge,hu,by linarith,he.symm ▸ hc⟩
termination_by (rootsIn f S).card
decreasing_by all_goals (simp_all only [roots_add f hd]; omega)

theorem finite_cover_of_split (H : BodySplit) (f : ℂ[X]) (hm : f.Monic)
    (hn : f.natDegree ≠ 0) : Cover (level f) 2 f.natDegree := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := cover_piece H hm hn (whole hn)
  have : cap (level f) ≤ 1 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨zero_le_one, f, hm, hn, by simp [level, body]⟩
  exact ⟨ι,fi,c,u,hi.trans ((Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans f.card_roots')),hu,by linarith,hc⟩

end Split509

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R4.H3 := by
  exact Split509.finite_cover_of_split
