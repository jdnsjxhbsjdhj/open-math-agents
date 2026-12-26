import OMAStatements.S_mo_347601
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  grind

namespace OMA.S_mo_347601.Inverse

open Polynomial
variable {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}

private theorem cofactor_ne (hb : Function.Injective b) (i : Fin n) :
    (cofactor b i).eval (b i) ≠ 0 := by
  simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (hb he).symm

theorem eval_node (a b : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    (normalized a b x).eval (b i) = a i / (n*x) * (cofactor b i).eval (b i) := by
  have hp : (poles b).eval (b i) = 0 := by
    simp only [poles, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [normalized, eval_add, hp, zero_add, eval_finsetSum, Finset.sum_eq_single i]
  · rw [eval_mul, eval_C]
  · intro j _ hji
    rw [eval_mul, cofactor, eval_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp), mul_zero]
  · simp

/-- For distinct poles the inverse problem has a unique solution, and the
pointwise signs of the recovered values decide positive realizability. -/
theorem inverse_iff (hn : 0 < n) (hx : 0 < x) (hb : Function.Injective b)
    (F : ℝ[X]) (hm : F.Monic) (hd : F.natDegree = n) :
    normalized a b x = F ↔ a = recover F b x := by
  have hnx : (n : ℝ) * x ≠ 0 := by positivity
  constructor
  · rintro rfl
    funext i
    rw [recover, eval_node]
    have hi := cofactor_ne hb i
    field_simp
  · rintro rfl
    have hdeg : F.degree = (poles b).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd, poles, ← Lagrange.nodal_eq,
        Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
    have hlt : (F - poles b).degree < (Finset.univ : Finset (Fin n)).card := by
      have h := degree_sub_lt_left hdeg hm.ne_zero
        (hm.trans (monic_prod_X_sub_C b Finset.univ).symm)
      rwa [hdeg, poles, ← Lagrange.nodal_eq, Lagrange.degree_nodal] at h
    rw [normalized, add_comm, ← eq_sub_iff_add_eq]
    conv_rhs => rw [Lagrange.eq_interpolate hb.injOn hlt, Lagrange.interpolate_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hp : (poles b).eval (b i) = 0 := Lagrange.eval_nodal_at_node hi
    rw [eval_sub, hp, sub_zero]
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib,
      ← map_prod, ← mul_assoc, ← map_mul]
    unfold recover cofactor
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    congr 2
    rw [div_right_comm, mul_div_cancel_left₀ _ hnx, div_eq_mul_inv, Finset.prod_inv_distrib]

theorem positive_iff (hn : 0 < n) (hx : 0 < x) (hb : Function.Injective b)
    (F : ℝ[X]) (hm : F.Monic) (hd : F.natDegree = n) :
    (∃ a, (∀ i, 0 < a i) ∧ normalized a b x = F) ↔ ∀ i, 0 < recover F b x i := by
  simp_rw [inverse_iff hn hx hb F hm hd]
  simp

/-- Expand all summands, retaining the multiplicity factor n, even for repeated poles. -/
theorem normalization (hn : 0 < n) (hx : 0 < x) (a b : Fin n → ℝ) (t : ℝ) :
    original a b x t = (-1 : ℝ)^n * n * (normalized a b x).eval t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs0 : (n : ℝ) * (poles b).eval t = ∑ _i : Fin n, (poles b).eval t := by simp
  rw [normalized, eval_add, eval_finsetSum, mul_add, mul_assoc, hs0, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (poles b).eval t = (t - b i) * (cofactor b i).eval t := by
    rw [poles, ← Finset.mul_prod_erase _ _ hi, eval_mul, eval_sub, eval_X, eval_C, cofactor]
  have hs : (∏ j ∈ Finset.univ.erase i, (b j - t)) =
      -((-1 : ℝ)^n) * (cofactor b i).eval t := by
    simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
    simp_rw [show ∀ j, b j - t = -1 * (t - b j) by intro j; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    nth_rw 2 [show n = n - 1 + 1 by omega]
    rw [pow_succ]
    ring
  rw [hs, hp, eval_mul, eval_C]
  field_simp
  ring

theorem root_iff (hn : 0 < n) (hx : 0 < x) (a b : Fin n → ℝ) (t : ℝ)
    (ht : ∀ i, t ≠ b i) :
    original a b x t = 0 ↔ ∑ i, a i / (b i - t) = n*x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq : (poles b).eval t ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have h : (normalized a b x).eval t =
      (poles b).eval t * (1 - (∑ i, a i / (b i - t)) / (n*x)) := by
    rw [normalized, eval_add, eval_finsetSum, mul_sub, mul_one, Finset.sum_div, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : b i - t ≠ 0 := sub_ne_zero.mpr (ht i).symm
    rw [eval_mul, eval_C, poles, ← Finset.mul_prod_erase _ _ hi, eval_mul, eval_sub, eval_X,
      eval_C, cofactor]
    field_simp
    ring
  rw [normalization hn hx, h, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), div_eq_iff (mul_ne_zero hn' hx.ne'), one_mul]
  simp [hq, hn', pow_ne_zero n (show (-1 : ℝ) ≠ 0 by norm_num)]

end OMA.S_mo_347601.Inverse

namespace OMA.S_mo_347601.Inverse
noncomputable section
open Polynomial Finset Filter Topology
variable {n : ℕ} {a b : Fin n → ℝ} {x u v : ℝ}

def nodes (b : Fin n → ℝ) := univ.image b
def D (s : Finset ℝ) : ℝ[X] := ∏ z ∈ s, (X - C z)
/-- Keep one factor per distinct pole and sum all contributions at each node. -/
def Q (a b : Fin n → ℝ) (x : ℝ) : ℝ[X] :=
  D (nodes b) + ∑ i, C (a i / (n*x)) * D ((nodes b).erase (b i))

lemma node (b : Fin n → ℝ) (i : Fin n) : b i ∈ nodes b :=
  mem_image_of_mem b (mem_univ i)

lemma peel {s : Finset ℝ} (h : u ∈ s) :
    D s = (X - C u) * D (s.erase u) :=
  (mul_prod_erase s (fun z => X - C z) h).symm

lemma degD (s : Finset ℝ) : (D s).degree = s.card :=
  Lagrange.degree_nodal (s := s) (v := id)

lemma shape (_hn : 0 < n) (a b : Fin n → ℝ) (x : ℝ) :
    (Q a b x).Monic ∧ (Q a b x).degree = (nodes b).card := by
  have lt : (∑ i, C (a i / (n*x)) * D ((nodes b).erase (b i))).degree <
      (D (nodes b)).degree := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [degD]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_
    intro i _
    refine (degree_mul_le _ _).trans_lt ((add_le_add_left degree_C_le _).trans_lt ?_)
    rw [zero_add]
    rw [degD]
    exact WithBot.coe_lt_coe.mpr (card_erase_lt_of_mem (node b i))
  exact ⟨Monic.add_of_left (monic_prod_X_sub_C id _) lt,
    (degree_add_eq_left_of_degree_lt lt).trans (degD _)⟩

lemma atNode (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x) (hu : u ∈ nodes b) :
    ∃ w : ℝ, 0 < w ∧ (Q a b x).eval u = w * (D ((nodes b).erase u)).eval u := by
  refine ⟨∑ i, if b i = u then a i / (n*x) else 0, ?_, ?_⟩
  · obtain ⟨i,_,hi⟩ := mem_image.mp hu
    apply sum_pos' _ ⟨i,mem_univ i,by rw [if_pos hi]; have := ha i; positivity⟩
    intro j _
    split
    · have := ha j
      positivity
    · exact le_rfl
  rw [Q, eval_add, peel hu, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    zero_add, eval_finsetSum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C]
  split
  · next h => rw [h]
  · next h =>
      rw [peel (mem_erase.mpr ⟨Ne.symm h,hu⟩), eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, mul_zero, zero_mul]

lemma sameSign {s : Finset ℝ} (h : ∀ z ∈ s, z < u ∧ z < v ∨ u < z ∧ v < z) :
    0 < (D s).eval u * (D s).eval v := by
  simp only [D, eval_prod, eval_sub, eval_X, eval_C, ← prod_mul_distrib]
  apply prod_pos
  intro z hz
  rcases h z hz with h|h
  · exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2)

/-- The open gap immediately to the left of v, unbounded if v is the least pole. -/
def Gap (s : Finset ℝ) (v t : ℝ) := t < v ∧ ∀ z ∈ s, z < v → z < t

lemma cross (P : ℝ[X]) (h : u < v) (hs : P.eval u * P.eval v < 0) :
    ∃ t ∈ Set.Ioo u v, P.eval t = 0 := by
  rcases mul_neg_iff.mp hs with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact intermediate_value_Ioo' h.le P.continuous.continuousOn ⟨hq,hp⟩
  · exact intermediate_value_Ioo h.le P.continuous.continuousOn ⟨hp,hq⟩

/-- Opposite endpoint signs give a root. In the first gap use Q / D → 1 at −∞. -/
theorem inGap (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x) (hv : v ∈ nodes b) :
    ∃ t, Gap (nodes b) v t ∧ (Q a b x).eval t = 0 := by
  obtain ⟨w,hw,he⟩ := atNode hn ha hx hv
  let s := (nodes b).filter (· < v)
  by_cases hs : s.Nonempty
  · let u := s.max' hs
    obtain ⟨hu,huv⟩ := mem_filter.mp (s.max'_mem hs)
    have le : ∀ z ∈ nodes b, z < v → z ≤ u :=
      fun z hz h => s.le_max' z (mem_filter.mpr ⟨hz,h⟩)
    obtain ⟨c,hc,ec⟩ := atNode hn ha hx hu
    have hsign : (Q a b x).eval u * (Q a b x).eval v < 0 := by
      rw [ec, he, peel (mem_erase.mpr ⟨huv.ne',hv⟩),
        peel (mem_erase.mpr ⟨huv.ne,hu⟩), erase_right_comm (a := v) (b := u)]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      have pos : 0 < (D (((nodes b).erase u).erase v)).eval u *
          (D (((nodes b).erase u).erase v)).eval v := by
        apply sameSign
        intro z hz
        obtain ⟨hne,hz'⟩ := mem_erase.mp hz
        obtain ⟨hne',hz''⟩ := mem_erase.mp hz'
        rcases lt_or_gt_of_ne hne with h|h
        · exact Or.inl ⟨lt_of_le_of_ne (le z hz'' h) hne',h⟩
        · exact Or.inr ⟨lt_trans huv h,h⟩
      refine lt_of_eq_of_lt ?_ (mul_neg_of_neg_of_pos (sub_neg.mpr huv)
        (mul_pos (mul_pos hc hw) (mul_pos (sub_pos.mpr huv) pos)))
      ac_rfl
    obtain ⟨t,ht,et⟩ := cross _ huv hsign
    exact ⟨t,⟨ht.2,fun z hz h => lt_of_le_of_lt (le z hz h) ht.1⟩,et⟩
  · have low : ∀ z ∈ nodes b, ¬ z < v :=
      fun z hz h => hs ⟨z,mem_filter.mpr ⟨hz,h⟩⟩
    obtain ⟨hm,hd⟩ := shape hn a b x
    have md : (D (nodes b)).Monic := monic_prod_X_sub_C id _
    have lim := (Q a b x).div_tendsto_atBot_leadingCoeff_div_of_degree_eq
      (D (nodes b)) (hd.trans (degD _).symm)
    rw [hm.leadingCoeff, md.leadingCoeff, div_one] at lim
    obtain ⟨t,ht,hp⟩ := ((eventually_lt_atBot v).and
      (lim.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    have pos : 0 < (D ((nodes b).erase v)).eval t * (D ((nodes b).erase v)).eval v := by
      apply sameSign
      intro z hz
      obtain ⟨h,hz⟩ := mem_erase.mp hz
      have l := lt_of_le_of_ne (not_lt.mp (low z hz)) h.symm
      exact Or.inr ⟨ht.trans l,l⟩
    have eq : (Q a b x).eval t =
        ((Q a b x).eval t / (D (nodes b)).eval t) * (D (nodes b)).eval t :=
      (div_mul_cancel₀ _ (by intro h; rw [h,div_zero] at hp; exact lt_irrefl _ hp)).symm
    have neg : (Q a b x).eval t * (Q a b x).eval v < 0 := by
      rw [eq,he]
      generalize hq : (Q a b x).eval t / (D (nodes b)).eval t = q
      have hq' : 0 < q := hq ▸ hp
      rw [peel hv,eval_mul,eval_sub,eval_X,eval_C]
      refine lt_of_eq_of_lt ?_ (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (mul_pos (mul_pos hq' hw) pos))
      ac_rfl
    obtain ⟨r,hr,er⟩ := cross _ ht neg
    exact ⟨r,⟨hr.2,fun z hz h => (low z hz h).elim⟩,er⟩

lemma gap_order {s : Finset ℝ} {t r : ℝ} (ht : Gap s u t) (hr : Gap s v r)
    (hu : u ∈ s) (h : u < v) : t < r := ht.1.trans (hr.2 u hu h)

lemma reduced (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x) (b : Fin n → ℝ) :
    ∃ r : ℝ → ℝ, (∀ v ∈ nodes b, Gap (nodes b) v (r v)) ∧
      Set.InjOn r (nodes b) ∧ (Q a b x).roots = ((nodes b).image r).val := by
  classical
  choose! r hr he using fun v hv => inGap hn ha hx (b := b) (v := v) hv
  have inj : Set.InjOn r (nodes b) := by
    intro u hu v hv eq
    rcases lt_trichotomy u v with h|h|h
    · exact ((gap_order (hr u hu) (hr v hv) hu h).ne eq).elim
    · exact h
    · exact ((gap_order (hr v hv) (hr u hu) hv h).ne eq.symm).elim
  refine ⟨r,hr,inj,Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)⟩
  · apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_val.mp ht)
    exact (mem_roots (shape hn a b x).1.ne_zero).mpr (he v hv)
  · rw [← Finset.card_def, card_image_of_injOn inj]
    exact (card_roots' _).trans_eq (natDegree_eq_of_degree_eq_some (shape hn a b x).2)

/-- Clearing denominators keeps track of the extra copies of repeated poles. -/
lemma identityD (a b : Fin n → ℝ) (x : ℝ) :
    D (nodes b) * normalized a b x = poles b * Q a b x := by
  rw [normalized,Q,mul_add,mul_add,mul_comm (D _) (poles _),mul_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [peel (node b i),poles,← mul_prod_erase _ _ hi,cofactor]
  ring

def poleList (b : Fin n → ℝ) := (univ : Finset (Fin n)).val.map b

lemma rootsP (b : Fin n → ℝ) : (poles b).roots = poleList b := by
  simpa [poleList,Multiset.map_map,Function.comp_def,poles,Finset.prod] using
    roots_multiset_prod_X_sub_C (poleList b)

/-- Multiset form of interlacing. Adding one copy of each distinct pole restores
the original pole multiset plus exactly one root in each gap. -/
theorem placement (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x) (b : Fin n → ℝ) :
    (normalized a b x).Splits ∧
    ∃ r : ℝ → ℝ, (∀ v ∈ nodes b, Gap (nodes b) v (r v)) ∧
      Set.InjOn r (nodes b) ∧
      (nodes b).val + (normalized a b x).roots =
        poleList b + ((nodes b).image r).val := by
  obtain ⟨r,hr,hi,he⟩ := reduced hn ha hx b
  have hp : (poles b).Monic := monic_prod_X_sub_C b _
  have hd : (D (nodes b)).Monic := monic_prod_X_sub_C id _
  obtain ⟨hm,hq⟩ := shape hn a b x
  have h := identityD a b x
  have nz := mul_ne_zero hp.ne_zero hm.ne_zero
  have nz' : D (nodes b) * normalized a b x ≠ 0 := h.symm ▸ nz
  have e := congrArg Polynomial.roots h
  rw [roots_mul nz',roots_mul nz,rootsP,he,show (D (nodes b)).roots = _ from
    roots_prod_X_sub_C (nodes b)] at e
  refine ⟨splits_iff_card_roots.mpr ?_,r,hr,hi,e⟩
  have c := congrArg Multiset.card e
  simp only [Multiset.card_add,← Finset.card_def,card_image_of_injOn hi,poleList,
    Multiset.card_map,card_univ,Fintype.card_fin] at c
  have d := congrArg Polynomial.natDegree h
  have pd : (poles b).degree = n := by
    rw [poles,← Lagrange.nodal_eq,Lagrange.degree_nodal,card_univ,Fintype.card_fin]
  rw [natDegree_mul hd.ne_zero (right_ne_zero_of_mul nz'),natDegree_mul hp.ne_zero hm.ne_zero,
    natDegree_eq_of_degree_eq_some (degD _),natDegree_eq_of_degree_eq_some hq,
    natDegree_eq_of_degree_eq_some pd] at d
  omega

lemma outside {s : Finset ℝ} (h : Gap s v u) : u ∉ s :=
  fun hu => (lt_irrefl u) (h.2 u hu h.1)

lemma countSet (s : Finset ℝ) (t : ℝ) :
    s.val.count t = if t ∈ s then 1 else 0 := by
  split
  · next h => exact Multiset.nodup_iff_count_eq_one.mp s.nodup _ h
  · next h => exact Multiset.count_eq_zero.mpr h

/-- Each pole of frequency d contributes d − 1 roots. All other roots are simple. -/
theorem multiplicities (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x) (b : Fin n → ℝ) :
    (∀ v ∈ nodes b, (normalized a b x).rootMultiplicity v = (poleList b).count v - 1) ∧
    (∀ v ∈ nodes b, ∃! t, Gap (nodes b) v t ∧ (normalized a b x).IsRoot t) ∧
    (∀ t, t ∉ nodes b → (normalized a b x).IsRoot t →
      (normalized a b x).rootMultiplicity t = 1 ∧ ∃ v ∈ nodes b, Gap (nodes b) v t) := by
  obtain ⟨_,r,hr,_,he⟩ := placement hn ha hx b
  have cnt (t : ℝ) := congrArg (Multiset.count t) he
  simp only [Multiset.count_add,countSet,count_roots] at cnt
  have off (t : ℝ) (ht : t ∉ nodes b) :
      (normalized a b x).rootMultiplicity t = if t ∈ (nodes b).image r then 1 else 0 := by
    have h : t ∉ poleList b := by simpa [nodes,poleList] using ht
    simpa [ht,Multiset.count_eq_zero.mpr h] using cnt t
  have nz : normalized a b x ≠ 0 := by
    intro h
    have e := identityD a b x
    rw [h,mul_zero] at e
    exact (mul_ne_zero (monic_prod_X_sub_C b univ).ne_zero (shape hn a b x).1.ne_zero) e.symm
  have spec (t : ℝ) (ht : t ∉ nodes b) :
      (normalized a b x).IsRoot t ↔ t ∈ (nodes b).image r := by
    rw [← rootMultiplicity_pos nz,off t ht]
    split <;> simp [*]
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have h : v ∉ (nodes b).image r := by
      intro hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      exact outside (hr z hz) hv
    have e := cnt v
    rw [if_pos hv,if_neg h] at e
    omega
  · intro v hv
    refine ⟨r v,⟨hr v hv,(spec _ (outside (hr v hv))).mpr (mem_image_of_mem r hv)⟩,?_⟩
    rintro t ⟨ht,et⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ((spec _ (outside ht)).mp et)
    rcases lt_trichotomy z v with h|h|h
    · exact (lt_irrefl _ (gap_order (hr z hz) ht hz h)).elim
    · rw [h]
    · exact (lt_irrefl _ (gap_order ht (hr z hz) hv h)).elim
  · intro t ht et
    have h := (spec t ht).mp et
    refine ⟨(off t ht).trans (if_pos h),?_⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨z,hz,hr z hz⟩

theorem original_gap (hn : 0 < n) (ha : ∀ i, 0 < a i) (hx : 0 < x)
    (hv : v ∈ nodes b) :
    ∃! t, Gap (nodes b) v t ∧ ∑ i, a i / (b i - t) = n*x := by
  have eq (t : ℝ) (h : Gap (nodes b) v t) :
      (∑ i, a i / (b i - t) = n*x) ↔ (normalized a b x).IsRoot t := by
    rw [← root_iff hn hx a b t (fun i e => outside h (e.symm ▸ node b i)),
      normalization hn hx, mul_eq_zero]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [hn',Polynomial.IsRoot]
  obtain ⟨t,⟨ht,et⟩,hu⟩ := (multiplicities hn ha hx b).2.1 v hv
  exact ⟨t,⟨ht,(eq t ht).mpr et⟩,fun z hz => hu z ⟨hz.1,(eq z hz.1).mp hz.2⟩⟩

/-- Distinct roots, with every root larger than another one strictly positive. -/
def Admissible (r : Fin n → ℝ) : Prop :=
  Function.Injective r ∧ ∀ i j, r i < r j → 0 < r j

lemma selectPoles {r : Fin n → ℝ} (h : Admissible r) :
    ∃ b : Fin n → ℝ, (∀ i, 0 < b i) ∧ (∀ i, r i < b i) ∧
    ∀ i j, r i < r j → b i < r j := by
  have ex (i : Fin n) : ∃ t, 0 < t ∧ r i < t ∧ ∀ j, r i < r j → t < r j := by
    let s := (nodes r).filter (r i < ·)
    by_cases hs : s.Nonempty
    · obtain ⟨hz,hz'⟩ := mem_filter.mp (s.min'_mem hs)
      obtain ⟨k,_,hk⟩ := mem_image.mp hz
      have pos : 0 < s.min' hs := hk ▸ h.2 i k (hk.symm ▸ hz')
      obtain ⟨t,ht,ht'⟩ := exists_between (max_lt pos hz')
      exact ⟨t,(max_lt_iff.mp ht).1,(max_lt_iff.mp ht).2,fun j hj =>
        ht'.trans_le (s.min'_le _ (mem_filter.mpr ⟨node r j,hj⟩))⟩
    · obtain ⟨t,ht⟩ := exists_gt (max 0 (r i))
      exact ⟨t,(max_lt_iff.mp ht).1,(max_lt_iff.mp ht).2,fun j hj =>
        (hs ⟨_,mem_filter.mpr ⟨node r j,hj⟩⟩).elim⟩
  choose b hb using ex
  exact ⟨b,fun i => (hb i).1,fun i => (hb i).2.1,fun i => (hb i).2.2⟩

theorem realize (hn : 0 < n) (hx : 0 < x) {r : Fin n → ℝ} (hr : Admissible r) :
    ∃ b : Fin n → ℝ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
      ∃ a, (∀ i, 0 < a i) ∧ normalized a b x = poles r := by
  obtain ⟨b,hb,lt,sep⟩ := selectPoles hr
  have inj : Function.Injective b := by
    intro i j e
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact ((lt_trans (sep i j h) (lt j)).ne e).elim
    · exact hr.1 h
    · exact ((lt_trans (sep j i h) (lt i)).ne e.symm).elim
  have deg : (poles r).natDegree = n := by
    rw [poles,← Lagrange.nodal_eq,Lagrange.natDegree_nodal,card_univ,Fintype.card_fin]
  refine ⟨b,inj,hb,(positive_iff hn hx inj (poles r) (monic_prod_X_sub_C r _) deg).mpr ?_⟩
  intro i
  rw [recover,poles,← mul_prod_erase _ _ (mem_univ i),eval_mul,eval_sub,eval_X,eval_C,
    cofactor,eval_prod,eval_prod,← mul_assoc,mul_div_assoc,← prod_div_distrib]
  simp only [eval_sub,eval_X,eval_C]
  refine mul_pos (mul_pos (by positivity) (sub_pos.mpr (lt i))) (prod_pos ?_)
  intro j hj
  have ne := hr.1.ne (mem_erase.mp hj).1
  rcases lt_or_gt_of_ne ne with h|h
  · exact div_pos (sub_pos.mpr (h.trans (lt i))) (sub_pos.mpr ((sep j i h).trans (lt i)))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (sep i j h))
      (sub_neg.mpr ((sep i j h).trans (lt j)))

/-- The normalized targets are exactly the monic products of n distinct real
linear factors with at most one nonpositive root. -/
theorem free_iff (hn : 0 < n) (hx : 0 < x) (F : ℝ[X]) :
    (∃ b : Fin n → ℝ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
      ∃ a, (∀ i, 0 < a i) ∧ normalized a b x = F) ↔
    ∃ r : Fin n → ℝ, Admissible r ∧ F = poles r := by
  constructor
  · rintro ⟨b,hb,pos,a,ha,rfl⟩
    obtain ⟨r,hr,hi,he⟩ := reduced hn ha hx b
    refine ⟨r ∘ b,⟨fun i j e => hb (hi (node b i) (node b j) e),?_⟩,?_⟩
    · intro i j h
      have lt : b i < b j := by
        rcases lt_trichotomy (b i) (b j) with l|l|l
        · exact l
        · exact (h.ne (congrArg r l)).elim
        · exact (h.not_ge (gap_order (hr _ (node b j)) (hr _ (node b i))
            (node b j) l).le).elim
      exact (pos i).trans ((hr _ (node b j)).2 _ (node b i) lt)
    have eq : D (nodes b) = poles b := by
      rw [D,nodes,prod_image hb.injOn]; rfl
    have e := identityD a b x
    rw [eq] at e
    have nz : poles b ≠ 0 := (monic_prod_X_sub_C b univ).ne_zero
    rw [mul_left_cancel₀ nz e]
    obtain ⟨hm,hd⟩ := shape hn a b x
    have card : (Q a b x).roots.card = (Q a b x).natDegree := by
      rw [he,← Finset.card_def,card_image_of_injOn hi,natDegree_eq_of_degree_eq_some hd]
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm card,he,
      image_val_of_injOn hi,nodes,image_val_of_injOn hb.injOn,Multiset.map_map,
      Multiset.map_map]
    rfl
  · rintro ⟨r,hr,rfl⟩
    exact realize hn hx hr

end
end OMA.S_mo_347601.Inverse
