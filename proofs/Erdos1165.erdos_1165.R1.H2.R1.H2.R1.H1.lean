import OMAReductions.R_Erdos1165_erdos_1165_R1_H2_R1_H2_R1
/-! A finite last-visit bound for the planar walk and its application at first attainment. -/

open Erdos1165 MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Escape1165

private abbrev Z := ℤ × ℤ
private abbrev W := ℕ → Z
private abbrev X (i : ℕ) (w : W) := w i
private abbrev S := position X
private noncomputable abbrev D := cond (Measure.count : Measure Z) steps

private lemma count_steps : (Measure.count : Measure Z) steps = 4 := by
  rw [show steps = (↑({(1,0),(-1,0),(0,1),(0,-1)} : Finset Z) : Set Z) by simp [steps]]
  rw [Measure.count_apply_finset]
  norm_num

private instance probD : IsProbabilityMeasure D := by
  constructor
  rw [cond_apply (MeasurableSet.of_discrete (s := steps)), Set.inter_univ, count_steps]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ => D)

private def Dep (s : Finset ℕ) (A : Set W) :=
  ∀ w v : W, (∀ i ∈ s, w i = v i) → w ∈ A → v ∈ A

private lemma cylinder {s : Finset ℕ} {A : Set W} (h : Dep s A) :
    A = s.restrict ⁻¹' (s.restrict '' A) := by
  ext w
  exact ⟨fun hw => ⟨w, hw, rfl⟩, by
    rintro ⟨v,hv,e⟩
    exact h v w (fun i hi => congrFun e ⟨i,hi⟩) hv⟩

private lemma meas {s : Finset ℕ} {A : Set W} (h : Dep s A) : MeasurableSet A := by
  rw [cylinder h]
  exact (Set.to_countable _).measurableSet.preimage (by unfold Finset.restrict; fun_prop)

private def tail (t : ℕ) (w : W) : W := fun i => w (t+i)

private lemma iid : iIndepFun X P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => D) (X := fun _ z => z) (fun _ => measurable_id)

private lemma factor {s u : Finset ℕ} {A B : Set W} (ha : Dep s A) (hb : Dep u B)
    (hd : Disjoint s u) : P.real (A ∩ B) = P.real A * P.real B := by
  have h := iid.indepFun_finset s u hd (fun i => measurable_pi_apply i)
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  rw [cylinder ha, cylinder hb]
  exact congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul ((fun (w : W) (i : s) => w i) '' A) ((fun (w : W) (i : u) => w i) '' B)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet)

private lemma fresh {t n : ℕ} {A B : Set W} (ha : Dep (range t) A) (hb : Dep (range n) B) :
    P.real (A ∩ tail t ⁻¹' B) = P.real A * P.real B := by
  have he : Dep (Ico t (t+n)) (tail t ⁻¹' B) := by
    intro w v e
    exact hb _ _ (fun i hi => e _ (mem_Ico.mpr ⟨Nat.le_add_right _ _, by
      have := mem_range.mp hi
      omega⟩))
  have hm : P.map (tail t) = P := by
    have h := iid.precomp (g := fun i : ℕ => t+i) (fun i j => Nat.add_left_cancel)
    refine (h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)).trans ?_
    exact congrArg Measure.infinitePi (funext fun i =>
      Measure.infinitePi_map_eval (fun _ : ℕ => D) (t+i))
  rw [factor ha he (disjoint_left.mpr fun i hi hj =>
    (Nat.not_le.mpr (mem_range.mp hi)) (mem_Ico.mp hj).1)]
  have heq : P (tail t ⁻¹' B) = P B := by
    exact (Measure.map_apply (by unfold tail; fun_prop : Measurable (tail t)) (meas hb)
      (μ := P)).symm.trans (congrArg (fun μ : Measure W => μ B) hm)
  simp only [measureReal_def, heq]

private def hit (n : ℕ) (z : Z) : Set W := {w | S n w = z}

private lemma seq {w v : W} {n t : ℕ} (h : n ≤ t)
    (e : ∀ i ∈ range t, w i = v i) : S n w = S n v :=
  sum_congr rfl fun i hi => e i (range_mono h hi)

private lemma dh (n : ℕ) (z : Z) : Dep (range n) (hit n z) :=
  fun _ _ e h => (seq le_rfl e).symm.trans h

private lemma atom (n : ℕ) (z : Z) (hz : z ∈ steps) :
    P.real {w | w n = z} = 1/4 := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => D) n
  change (P ((fun w : W => w n) ⁻¹' {z})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton z), h,
    cond_apply (MeasurableSet.of_discrete (s := steps)), count_steps,
    Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hz), Measure.count_singleton]
  norm_num

private lemma transition (n : ℕ) (z : Z) :
    (P.real (hit n (z - (1,0))) + P.real (hit n (z - (-1,0))) +
     P.real (hit n (z - (0,1))) + P.real (hit n (z - (0,-1)))) / 4 ≤
      P.real (hit (n+1) z) := by
  let f (a : Z) := hit n (z-a) ∩ {w : W | w n = a}
  let s : Finset Z := {(1,0),(-1,0),(0,1),(0,-1)}
  have de (a : Z) : Dep {n} {w : W | w n = a} :=
    fun _ _ e h => (e n (by simp)).symm.trans h
  have hf (a : Z) (ha : a ∈ s) : P.real (f a) = P.real (hit n (z-a)) * (1/4) := by
    unfold f
    rw [
      factor (dh _ _) (de a) (by simp), atom _ _ (by simpa [s,steps] using ha)]
  have sub : (⋃ a ∈ s, f a) ⊆ hit (n+1) z := by
    intro w hw
    obtain ⟨a,_,h1,h2⟩ := Set.mem_iUnion₂.mp hw
    change S n w = z-a at h1
    change w n = a at h2
    change position X (n+1) w = z
    rw [position_succ, show position X n w = _ from h1, show X n w = a from h2, sub_add_cancel]
  have hd : Set.PairwiseDisjoint (s : Set Z) f := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun w hi hj => hij ((show w n = i from hi.2).symm.trans hj.2)
  have h := measureReal_mono (μ := P) sub
  rw [measureReal_biUnion_finset hd (fun a _ => (meas (dh _ _)).inter (meas (de a))),
    sum_congr rfl hf] at h
  simp [s] at h
  linarith

private noncomputable def C (n : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ a then n.choose a.toNat else 0

private lemma pascal (n : ℕ) (a : ℤ) : C (n+1) a = C n (a-1) + C n a := by
  by_cases h : a < 0
  · simp [C, not_le.mpr h, show ¬1 ≤ a by omega]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a)
  cases k with
  | zero => simp [C]
  | succ k =>
    rw [show ((k+1 : ℕ) : ℤ) - 1 = k by omega]
    simp [C,Nat.choose_succ_succ]
    split <;> simp_all

private def pt (n : ℕ) (a b : ℤ) : Z := (a+b-n,a-b)

private lemma lower (n : ℕ) (a b : ℤ) :
    C n a * C n b / 4^n ≤ P.real (hit n (pt n a b)) := by
  induction n generalizing a b with
  | zero =>
    have hz (x : ℤ) (hx : x ≠ 0) : C 0 x = 0 := by
      unfold C
      split
      · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < x.toNat), Nat.cast_zero]
      · rfl
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst a b
        have e : hit 0 (pt 0 0 0) = Set.univ := by ext; simp [hit,S,pt,position]; rfl
        simp [e,C]
      · rw [hz _ hb, mul_zero, zero_div]
        exact measureReal_nonneg
    · rw [hz _ ha, zero_mul, zero_div]
      exact measureReal_nonneg
  | succ n ih =>
    have h := transition n (pt (n+1) a b)
    rw [show pt (n+1) a b - (1,0) = pt n (a-1) (b-1) by ext <;> simp [pt]; ring,
        show pt (n+1) a b - (-1,0) = pt n a b by ext <;> simp [pt]; ring,
        show pt (n+1) a b - (0,1) = pt n (a-1) b by ext <;> simp [pt] <;> ring,
        show pt (n+1) a b - (0,-1) = pt n a (b-1) by ext <;> simp [pt] <;> ring] at h
    refine le_trans ?_ h
    rw [pascal, pascal, pow_succ, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [add_mul, mul_add, mul_add, add_div, add_div, add_div]
    linarith only [ih (a-1) (b-1), ih a b, ih (a-1) b, ih a (b-1)]

private lemma central (n : ℕ) :
    (4:ℝ)^(2*n) ≤ (4*(n:ℝ)+1) * (n.centralBinom : ℝ)^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have e : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, Nat.mul_succ, pow_add]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    calc
      _ ≤ ((n:ℝ)+1)^2 * ((4*(n:ℝ)+1) * (n.centralBinom : ℝ)^2 * 4^2) := by gcongr
      _ ≤ (4*((n:ℝ)+1)+1) * (((n:ℝ)+1)*((n+1).centralBinom : ℝ))^2 := by
        rw [e]
        nlinarith only [sq_nonneg (n.centralBinom : ℝ)]
      _ = _ := by ring

private lemma ret (n : ℕ) :
    1 ≤ (4*(n:ℝ)+1) * P.real (hit (2*n) 0) := by
  have h := lower (2*n) n n
  rw [show pt (2*n) n n = 0 by ext <;> simp [pt]; ring] at h
  simp only [C, Int.natCast_nonneg, if_true, Int.toNat_natCast,
    ← Nat.centralBinom_eq_two_mul_choose] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4*n+1))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, ← sq]
  exact central n

private lemma green (d : ℕ) :
    ((d:ℝ)+2)/8 ≤ ∑ i ∈ range (2^d), P.real (hit (2*i) 0) := by
  induction d with
  | zero =>
    simp only [pow_zero, sum_range_one]
    have h := ret 0
    norm_num at h ⊢
    linarith
  | succ d ih =>
    rw [pow_succ, mul_two, sum_range_add, Nat.cast_succ]
    have block : (1:ℝ)/8 ≤ ∑ i ∈ range (2^d), P.real (hit (2*(2^d+i)) 0) := by
      calc
        _ = ∑ _i ∈ range (2^d), (1:ℝ)/(8*2^d) := by
          rw [sum_const,card_range,nsmul_eq_mul]
          push_cast
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          rw [div_le_iff₀ (by positivity), mul_comm]
          refine (ret _).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
          exact_mod_cast (show 4*(2^d+i)+1 ≤ 8*2^d by have := mem_range.mp hi; omega)
    linarith

private def avoid (n : ℕ) : Set W := {w | ∀ i, 0 < i → i ≤ n → S i w ≠ 0}

private lemma da (n : ℕ) : Dep (range n) (avoid n) :=
  fun _ _ e h i hi hin => by rw [← seq hin e]; exact h i hi hin

private lemma splitS (w : W) (t i : ℕ) :
    S (t+i) w = S t w + S i (tail t w) := sum_range_add w t i

private lemma separate {n t u : ℕ} {w : W} (ht : t < u) (hu : u ≤ n)
    (h : w ∈ hit t 0 ∩ tail t ⁻¹' avoid n) (k : w ∈ hit u 0) : False := by
  apply h.2 (u-t) (by omega) (by omega)
  have e := splitS w t (u-t)
  rw [Nat.add_sub_of_le ht.le, show S t w = 0 from h.1, zero_add] at e
  exact e.symm.trans k

private lemma bound (d : ℕ) :
    ((d:ℝ)+1) * P.real (avoid (2^d)) ≤ 8 := by
  cases d with
  | zero =>
    norm_num
    exact measureReal_le_one.trans (by norm_num)
  | succ d =>
    let n := 2^(d+1)
    let f (i : ℕ) := hit (2*i) 0 ∩ tail (2*i) ⁻¹' avoid n
    have he (i : ℕ) (hi : i ∈ range (2^d)) : 2*i ≤ n := by
      unfold n
      rw [pow_succ]
      have := mem_range.mp hi
      omega
    have hd : Set.PairwiseDisjoint (↑(range (2^d)) : Set ℕ) f := by
      intro i hi j hj hij
      apply Set.disjoint_left.mpr
      intro w hw hv
      rcases lt_or_gt_of_ne hij with h|h
      · exact separate (by omega : 2*i < 2*j) (he j hj) hw hv.1
      · exact separate (by omega : 2*j < 2*i) (he i hi) hv hw.1
    have h : P.real (⋃ i ∈ range (2^d), f i) ≤ 1 := measureReal_le_one
    rw [measureReal_biUnion_finset hd (fun i _ =>
      (meas (dh _ _)).inter ((meas (da _)).preimage (by unfold tail; fun_prop)))] at h
    unfold f at h
    simp_rw [fresh (dh _ _) (da _)] at h
    rw [← sum_mul] at h
    have g := (mul_le_mul_of_nonneg_right (green d)
      (show 0 ≤ P.real (avoid n) from measureReal_nonneg)).trans h
    rw [Nat.cast_succ]
    change ((d:ℝ)+1+1)*P.real (avoid n) ≤ 8
    linarith

private lemma no_visit {t n : ℕ} {w : W}
    (h : localTime X (t+n) w (S t w) = localTime X t w (S t w)) :
    tail t w ∈ avoid n := by
  intro i hi hin e
  have eq : S (t+i) w = S t w := by rw [splitS, e, add_zero]
  unfold localTime at h
  have sub := filter_subset_filter (fun j => position X j w = S t w)
    (range_mono (show t+1 ≤ t+n+1 by omega))
  have hh := eq_of_subset_of_card_le sub h.le
  have mem : t+i ∈ (range (t+n+1)).filter (fun j => position X j w = S t w) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), eq⟩
  rw [← hh] at mem
  have := mem_range.mp (mem_filter.mp mem).1
  omega

private lemma stopped (T n : ℕ) (A : ℕ → Set W) (R E : Set W)
    (dep : ∀ t, Dep (range t) (A t))
    (dis : ∀ i j w, w ∈ A i → w ∈ A j → i = j)
    (sub : ∀ t, A t ⊆ R)
    (esc : ∀ w ∈ E, ∃ t < T, w ∈ A t ∧
      localTime X (t+n) w (S t w) = localTime X t w (S t w)) :
    P.real E ≤ P.real (avoid n) * P.real R := by
  let f (t : ℕ) := A t ∩ tail t ⁻¹' avoid n
  have he : E ⊆ ⋃ t ∈ range T, f t := by
    intro w hw
    obtain ⟨t,ht,ha,h⟩ := esc w hw
    exact Set.mem_iUnion₂.mpr ⟨t,mem_range.mpr ht,ha,no_visit h⟩
  have hd : Set.PairwiseDisjoint (↑(range T) : Set ℕ) A :=
    fun i _ j _ hij => Set.disjoint_left.mpr fun w hi hj => hij (dis i j w hi hj)
  refine (measureReal_mono he (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  unfold f
  simp_rw [fresh (dep _) (da n)]
  rw [← sum_mul, ← measureReal_biUnion_finset hd (fun t _ => meas (dep t)), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.iUnion₂_subset fun t _ => sub t)) measureReal_nonneg

private lemma lt_eq {t : ℕ} {w v : W} (e : ∀ i ∈ range t, w i = v i)
    (s : ℕ) (hs : s ≤ t) : localTime X s w = localTime X s v := by
  funext x
  unfold localTime
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have hi' := mem_range.mp hi
  rw [show position X i w = position X i v from seq (by omega) e]

end Escape1165

open Escape1165

theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1165_erdos_1165_R1_H2_R1_H2_R1.H1
  intro Walk inc law high cap reached first race window q escape
  refine ⟨8, by norm_num, ?_⟩
  intro m k hm _ _
  have dep (t : ℕ) : Dep (range t) {w | first m k t w} := by
    intro w v e hw
    have hr (s : ℕ) (hs : s ≤ t) : reached m k s w ↔ reached m k s v := by
      unfold reached high
      rw [show localTime inc s w = localTime inc s v from lt_eq e s hs]
    refine ⟨hw.1, ?_, (hr t le_rfl).mp hw.2.2.1, ?_⟩
    · unfold cap
      rw [show localTime inc t v = localTime inc t w from (lt_eq e t le_rfl).symm]
      exact hw.2.1
    · exact fun s hs h => hw.2.2.2 s hs ((hr s hs.le).mpr h)
  have h := stopped (2^(m^3)) (window m) (fun t => {w | first m k t w})
    (race m k) (escape m k) dep (by
      intro i j w hi hj
      rcases lt_trichotomy i j with l|l|l
      · exact (hj.2.2.2 i l hi.2.2.1).elim
      · exact l
      · exact (hi.2.2.2 j l hj.2.2.1).elim)
    (fun t _ ht => ⟨t,ht.1,ht.2.1,ht.2.2.1⟩) (by
      rintro w ⟨t,ht,he⟩
      exact ⟨t,ht.1,ht,he⟩)
  let r := (m:ℝ)^(2/5:ℝ)
  have hp : 0 < r := by unfold r; positivity
  have b : P.real (avoid (window m)) ≤ 8 * (1/r) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one r).le
      measureReal_nonneg).trans (bound ⌊r⌋₊)
  have g := h.trans (mul_le_mul_of_nonneg_right b measureReal_nonneg)
  have u := ENNReal.ofReal_le_ofReal g
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)] at u
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at u
  exact u
