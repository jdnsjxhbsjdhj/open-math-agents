import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/
-- Golf: measurability of the count from a sigma-compact image, one grid lemma for both variables.

open Real renaming pi→za
open ENNReal renaming ofReal→zb,ofReal_mul→zd,ofReal_natCast→ze
open Complex renaming exp→zc
open Polynomial MeasureTheory Set
open scoped ENNReal
lemma E {Z:Set ℂ} (c:IsClosed Z) {g:ℂ→ℝ} (d:Continuous g):MeasurableSet {h|{z|z∈Z∧g z=h}.encard≤4}:=by
  let A:={x:Fin 5→ℂ|(∀i j,i≠j→ x i≠x j)∧∀i,x i∈Z∧g (x i)=g (x 0)}
  have a:IsLocallyClosed A:=by
    refine IsLocallyClosed.inter (IsOpen.isLocallyClosed (s:={x:Fin 5→ℂ|∀i j,i≠j→ x i≠x j}) ?_) (IsClosed.isLocallyClosed (s:={x:Fin 5→ℂ|∀i,x i∈Z∧g (x i)=g (x 0)}) ?_)
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>isOpen_iInter_of_finite fun _=>isOpen_ne_fun (by fun_prop) (by fun_prop)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i=>(c.preimage (continuous_apply i)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have:=a.locallyCompactSpace
  obtain ⟨K,k,e⟩:=isSigmaCompact_range (f:=fun x:A=>g (x.1 0)) (d.comp ((continuous_apply 0).comp continuous_subtype_val))
  convert (MeasurableSet.iUnion fun n=>(k n).measurableSet).compl using 1
  rw [e]
  ext h
  change (_:ℕ∞)≤4↔¬∃x:A,g (x.1 0)=h
  rw [←not_lt]
  refine not_congr ⟨fun q=>?_,?_⟩
  · obtain ⟨x,x1,x2⟩:=(finite_univ (α:=Fin 5)).exists_injOn_of_encard_le (t:={z|z∈Z∧g z=h}) (by
      have:=Order.add_one_le_of_lt q
      norm_num at this
      simpa)
    have x1 i:=x1 (mem_univ i)
    exact ⟨⟨x,fun i j=>x2.ne trivial trivial,fun i=>⟨(x1 i).1,(x1 i).2.trans (x1 0).2.symm⟩⟩,(x1 0).2⟩
  · rintro ⟨⟨x,x1,x2⟩,rfl⟩
    have:=encard_le_encard_of_injOn (s:=univ) (f:=x) (t:={z|z∈Z∧g z=g (x 0)}) (fun i _=>x2 i) fun i _ j _ h=>by_contra fun k=>x1 i j k h
    simp at this
    exact lt_of_lt_of_le (by norm_num) this
lemma G {F:ℝ→ℝ≥0∞} {a:ℕ→ℝ≥0∞} {w:ℝ} (w0:0≤ w) {n:ℕ} (h:∀j< n,∀x∈Ioo (j*w) ((j+1:ℕ)*w),a j≤ F x):(∑j∈.range n,a j)*zb w≤∫⁻x in Ioo 0 (n*w),F x:=by
  induction n with
  | zero=>simp
  | succ n i=>
    rw [Finset.sum_range_succ,add_mul]
    have:=setLIntegral_mono' (μ:=volume) measurableSet_Ioo (h n n.lt_succ_self)
    rw [setLIntegral_const,Real.volume_Ioo,←sub_mul,Nat.cast_succ,add_sub_cancel_left,one_mul] at this
    refine (add_le_add (i fun j k=>h j (k.trans n.lt_succ_self)) this).trans ?_
    rw [←lintegral_union measurableSet_Ioo (disjoint_left.2 fun x h k=>h.2.not_gt k.1)]
    exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right (by push_cast;linarith)) (by
      push_cast
      exact Ioo_subset_Ioo_left (by positivity)))
lemma P {F:ℝ→ℝ≥0∞} (m:Measurable F):∫⁻h in Ioi 0,(F h+F (-h))≤∫⁻h,F h:=by
  have:=(Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding F (Iio 0)
  rw [lintegral_add_left m]
  convert setLIntegral_le_lintegral (Ioi 0∪Iio 0) F
  rw [lintegral_union measurableSet_Iio Ioi_disjoint_Iio_same,←this]
  simp
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1.H2:=by
  intro Q _ _ _ m M H
  let f (θ h:ℝ):ℝ≥0∞:=if ({z:ℂ|(Q.eval z).im=0∧(zc (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ℝ≥0∞)≤4 then 1 else 0
  have:=G (F:=fun θ=>∫⁻h,f θ h) (a:=fun i=>m i*zb (1/128)) (w:=za/256) (by positivity) (n:=256) fun i i0 θ t=>by
    obtain ⟨c,c1,c2⟩:=H i i0 θ t
    have M:Measurable (f θ):=by
      refine .ite ?_ measurable_const measurable_const
      convert E (Z:={z|(Q.eval z).im=0}) (isClosed_eq (by fun_prop) continuous_const) (g:=fun z=>(zc (-(θ:ℂ)*Complex.I)*z).im) (by fun_prop) using 2
      ext h
      exact ENat.toENNReal_le (n:=4)
    calc _≤(∑j∈.range 64,(c j:ℝ≥0∞))*zb (1/128):=by
          gcongr
          exact_mod_cast c1
      _≤_:=(G (F:=fun h=>f θ h+f θ (-h)) (by norm_num) c2).trans ((lintegral_mono_set Ioo_subset_Ioi_self).trans (P M))
  rw [←Finset.sum_mul,show ((256:ℕ):ℝ)*(za/256)=za by push_cast;ring] at this
  refine le_trans ?_ (this.trans (lintegral_mono_set Ioo_subset_Icc_self))
  rw [mul_assoc,←zd (by norm_num),show za/256*(7615/128)=(7615:ℕ)*(1/128*(za/256)) by push_cast;ring,zd (by positivity),ze]
  gcongr
  exact_mod_cast M
