import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1

/-! Convergence by partition into smooth multiples of a fixed coprime integer. -/
open Filter Erdos1062
open scoped Topology Classical
noncomputable section
namespace Trunc

def opt (S : Set ℕ) := Nat.findGreatest (fun k => ∃ A ⊆ S, ForkFree A ∧ A.ncard = k) S.ncard

lemma attain (S : Set ℕ) : ∃ A ⊆ S, ForkFree A ∧ A.ncard = opt S :=
  Nat.findGreatest_spec (P := fun k => ∃ A ⊆ S, ForkFree A ∧ A.ncard = k)
    (Nat.zero_le _) ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩

lemma lower {A S : Set ℕ} (hs : S.Finite) (h : A ⊆ S) (f : ForkFree A) :
    A.ncard ≤ opt S :=
  Nat.le_findGreatest (Set.ncard_le_ncard h hs) ⟨A,h,f,rfl⟩

lemma restrict {A B : Set ℕ} (f : ForkFree A) (h : B ⊆ A) : ForkFree B := by
  intro a ha b hb c hc
  exact f a (h ha) (x := b) ⟨⟨h hb.1.1,hb.1.2⟩,hb.2⟩
    (y := c) ⟨⟨h hc.1.1,hc.1.2⟩,hc.2⟩

lemma splitOpt {S T U : Set ℕ} (ht : T.Finite) (hu : U.Finite) (h : S ⊆ T ∪ U) :
    opt S ≤ opt T + opt U := by
  obtain ⟨A,ha,fa,e⟩ := attain S
  rw [← e]
  have hs : A ⊆ (A ∩ T) ∪ (A ∩ U) := by
    intro x hx
    exact (h (ha hx)).imp (fun y => ⟨hx,y⟩) (fun y => ⟨hx,y⟩)
  exact (Set.ncard_le_ncard hs ((ht.inter_of_right A).union (hu.inter_of_right A))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (lower ht Set.inter_subset_right (restrict fa Set.inter_subset_left))
      (lower hu Set.inter_subset_right (restrict fa Set.inter_subset_left))))

lemma joinOpt {T U : Set ℕ} (ht : T.Finite) (hu : U.Finite)
    (sep : ∀ x ∈ T, ∀ y ∈ U, ¬ x ∣ y ∧ ¬ y ∣ x) :
    opt (T ∪ U) = opt T + opt U := by
  refine le_antisymm (splitOpt ht hu (Set.Subset.refl _)) ?_
  obtain ⟨A,ha,fa,ea⟩ := attain T
  obtain ⟨B,hb,fb,eb⟩ := attain U
  have dis : Disjoint A B := Set.disjoint_left.mpr fun x ax bx =>
    (sep x (ha ax) x (hb bx)).1 dvd_rfl
  rw [← ea, ← eb, ← Set.ncard_union_eq dis (ht.subset ha) (hu.subset hb)]
  apply lower (ht.union hu) (Set.union_subset_union ha hb)
  intro x hx y hy z hz
  rcases hx with ax | bx
  · have aux : ∀ w ∈ A ∪ B, x ∣ w → w ∈ A := fun w hw dw =>
      hw.resolve_right fun bw => (sep x (ha ax) w (hb bw)).1 dw
    exact fa x ax (x := y) ⟨⟨aux y hy.1.1 hy.2,hy.1.2⟩,hy.2⟩
      (y := z) ⟨⟨aux z hz.1.1 hz.2,hz.1.2⟩,hz.2⟩
  · have aux : ∀ w ∈ A ∪ B, x ∣ w → w ∈ B := fun w hw dw =>
      hw.resolve_left fun aw => (sep w (ha aw) x (hb bx)).2 dw
    exact fb x bx (x := y) ⟨⟨aux y hy.1.1 hy.2,hy.1.2⟩,hy.2⟩
      (y := z) ⟨⟨aux z hz.1.1 hz.2,hz.1.2⟩,hz.2⟩

lemma scale (r : ℕ) (hr : 0 < r) (S : Set ℕ) (hs : S.Finite) :
    opt ((· * r) '' S) = opt S := by
  let f : ℕ → ℕ := (· * r)
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_right hr h
  have eqv (A : Set ℕ) : ForkFree (f '' A) ↔ ForkFree A := by
    constructor
    · intro h a ha b hb c hc
      apply inj
      exact h (f a) ⟨a,ha,rfl⟩ (x := f b)
        ⟨⟨⟨b,hb.1.1,rfl⟩,fun e => hb.1.2 (inj e)⟩,mul_dvd_mul_right hb.2 r⟩
        (y := f c) ⟨⟨⟨c,hc.1.1,rfl⟩,fun e => hc.1.2 (inj e)⟩,mul_dvd_mul_right hc.2 r⟩
    · rintro h _ ⟨a,ha,rfl⟩ _ ⟨⟨⟨b,hb,rfl⟩,nb⟩,db⟩ _ ⟨⟨⟨c,hc,rfl⟩,nc⟩,dc⟩
      exact congrArg f (h a ha (x := b) ⟨⟨hb,fun e => nb (congrArg f e)⟩,
        (Nat.mul_dvd_mul_iff_right hr).mp db⟩ (y := c) ⟨⟨hc,fun e => nc (congrArg f e)⟩,
        (Nat.mul_dvd_mul_iff_right hr).mp dc⟩)
  apply le_antisymm
  · obtain ⟨A,ha,fa,e⟩ := attain (f '' S)
    have he := Set.image_preimage_eq_of_subset (ha.trans (Set.image_subset_range f S))
    rw [← e, ← he, Set.ncard_image_of_injective _ inj]
    apply lower hs ((Set.preimage_mono ha).trans (Set.preimage_image_eq _ inj).subset)
    exact (eqv _).mp (by rwa [he])
  · obtain ⟨A,ha,fa,e⟩ := attain S
    rw [← e, ← Set.ncard_image_of_injective A inj]
    exact lower (hs.image f) (Set.image_mono ha) ((eqv A).mpr fa)

def block (d n : ℕ) := Set.Ioc (n / d) n ∩ Nat.smoothNumbers (d+1)
lemma fin (d n : ℕ) : (block d n).Finite := (Set.finite_Ioc _ _).inter_of_left _

def part (d n i : ℕ) := (· * (i+1)) '' block d (n / (i+1))
lemma memPart {d n i x : ℕ} : x ∈ part d n i ↔
    x ∈ Set.Ioc (n/d) n ∧ ∃ s ∈ Nat.smoothNumbers (d+1), s * (i+1) = x := by
  have aux (s : ℕ) : s ∈ Set.Ioc (n/(i+1)/d) (n/(i+1)) ↔
      s * (i+1) ∈ Set.Ioc (n/d) n := by
    simp only [Set.mem_Ioc]
    rw [ Nat.div_div_eq_div_mul, mul_comm (i+1) d,
      ← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.succ_pos i),
      Nat.le_div_iff_mul_le (Nat.succ_pos i)]
  constructor
  · rintro ⟨s,⟨h,g⟩,rfl⟩
    exact ⟨(aux s).mp h,s,g,rfl⟩
  · rintro ⟨h,s,g,rfl⟩
    exact ⟨s,⟨(aux s).mpr h,g⟩,rfl⟩

lemma factor (d x : ℕ) (hx : 0 < x) :
    ∃ r : ℕ, 0 < r ∧ d.factorial.Coprime r ∧
      ∃ s ∈ Nat.smoothNumbers (d+1), s*r = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hc : d.factorial.Coprime x
    · exact ⟨x,hx,hc,1,Nat.mem_smoothNumbers'.mpr (fun p hp h =>
        False.elim (hp.not_dvd_one h)),one_mul _⟩
    have hn : ¬ ∀ p, Nat.Prime p → p ∣ d.factorial → ¬p ∣ x :=
      fun h => hc (Nat.coprime_of_dvd h)
    push Not at hn
    obtain ⟨p,hp,hd,y,rfl⟩ := hn
    have hy := Nat.pos_of_mul_pos_left hx
    obtain ⟨r,hr,hc',s,hs,e⟩ := ih y (by nlinarith [hp.two_le]) hy
    exact ⟨r,hr,hc',p*s,Nat.mul_mem_smoothNumbers
      (Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le (hp.dvd_factorial.mp hd))) hs,
      by rw [mul_assoc,e]⟩

lemma unique {d r u s t : ℕ} (hr : d.factorial.Coprime r) (hu : d.factorial.Coprime u)
    (hs : s ∈ Nat.smoothNumbers (d+1)) (ht : t ∈ Nat.smoothNumbers (d+1))
    (e : s*r = t*u) : r = u := by
  have aux {a b : ℕ} (ha : d.factorial.Coprime a) (hb : b ∈ Nat.smoothNumbers (d+1)) :
      a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    exact (hp.coprime_iff_not_dvd.mp
      (ha.of_dvd_left (hp.dvd_factorial.mpr (Nat.le_of_lt_succ
        (Nat.mem_smoothNumbers'.mp hb p hp pb))))) pa
  exact Nat.dvd_antisymm ((aux hr ht).dvd_of_dvd_mul_left (e ▸ dvd_mul_left r s))
    ((aux hu hs).dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left u t))

open Finset
def keys (d n : ℕ) := (range n).filter fun i => d.factorial.Coprime (i+1)

lemma partition (d n : ℕ) (hd : 0 < d) :
    opt (Set.Ioc (n/d) n) = ∑ i ∈ keys d n, opt (block d (n/(i+1))) := by
  have cover : Set.Ioc (n/d) n = ⋃ i ∈ keys d n, part d n i := by
    ext x
    simp only [Set.mem_iUnion,memPart]
    constructor
    · intro hx
      obtain ⟨r,hr,hc,s,hs,e⟩ := factor d x (lt_of_le_of_lt (Nat.zero_le _) hx.1)
      have hle := Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le _) hx.1)
        (show r ∣ x from e ▸ dvd_mul_left r s)
      have h := hx.2
      cases r with
      | zero => omega
      | succ i => exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,hx,s,hs,e⟩
    · rintro ⟨i,_,h,_⟩
      exact h
  have sep {i j x y : ℕ} (hi : i ∈ keys d n) (hj : j ∈ keys d n)
      (hx : x ∈ part d n i) (hy : y ∈ part d n j) (dv : x ∣ y) : i = j := by
    obtain ⟨h,s,hs,e⟩ := memPart.mp hx
    obtain ⟨g,t,ht,f⟩ := memPart.mp hy
    obtain ⟨k,rfl⟩ := dv
    have hk : k < d := Nat.lt_of_mul_lt_mul_left
      (g.2.trans_lt ((Nat.div_lt_iff_lt_mul hd).mp h.1))
    have hp : 0 < k := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt g.1)
    apply Nat.succ.inj
    exact unique (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt hp (Nat.lt_succ_of_lt hk)) hs)
      ht (by rw [mul_assoc,e,f,mul_comm])
  rw [cover]
  suffices ∀ a : Finset ℕ, a ⊆ keys d n →
      opt (⋃ i ∈ a, part d n i) = ∑ i ∈ a, opt (block d (n/(i+1))) from this _ (by simp)
  intro a
  induction a using Finset.induction_on with
  | empty => simp [opt]
  | @insert i a hi ih =>
    intro sub
    have si := sub (mem_insert_self i a)
    have sa := (insert_subset_iff.mp sub).2
    have ins : (⋃ j ∈ insert i a, part d n j) = part d n i ∪ ⋃ j ∈ a, part d n j := by
      ext x
      simp only [Set.mem_iUnion,mem_insert,Set.mem_union]
      aesop
    have fp (j : ℕ) : (part d n j).Finite := (fin _ _).image _
    have fu : (⋃ j ∈ a, part d n j).Finite := a.finite_toSet.biUnion (fun j _ => fp j)
    rw [ins,sum_insert hi,joinOpt (fp i) fu,ih sa]
    · rw [part,scale _ (Nat.succ_pos _) _ (fin _ _)]
    · intro x hx y hy
      obtain ⟨j,hj,hy⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨fun h => hi ((sep si (sa hj) hx hy h).symm ▸ hj),
        fun h => hi ((sep (sa hj) si hy hx h) ▸ hj)⟩

def delta (d j : ℕ) : ℝ := (opt (block d (j+1)) : ℝ) - opt (block d j)

lemma zeroOpt : opt ∅ = 0 := by simp [opt]

lemma expand (d n : ℕ) (hd : 0 < d) :
    (opt (Set.Ioc (n/d) n) : ℝ) =
      ∑ j ∈ range n, ((keys d (n/(j+1))).card : ℝ) * delta d j := by
  rw [partition d n hd,Nat.cast_sum]
  have tel (i : ℕ) : (opt (block d (n/(i+1))) : ℝ) =
      ∑ j ∈ range n, if i < n/(j+1) then delta d j else 0 := by
    rw [← sum_filter]
    have e : (range n).filter (fun j => i < n/(j+1)) = range (n/(i+1)) := by
      ext j
      simp only [mem_filter,mem_range,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le
        (Nat.succ_pos _)]
      rw [mul_comm (i+1)]
      exact and_iff_right_of_imp fun h => le_trans (Nat.le_mul_of_pos_right _
        (Nat.succ_pos i)) h
    have z : block d 0 = ∅ := by simp [block]
    unfold delta
    rw [e,sum_range_sub (fun j => (opt (block d j) : ℝ)),z,zeroOpt,Nat.cast_zero,sub_zero]
  simp_rw [tel]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  have e : (keys d n).filter (fun i => i < n/(j+1)) = keys d (n/(j+1)) := by
    ext i
    simp only [keys,mem_filter,mem_range]
    have := Nat.div_le_self n (j+1)
    omega
  rw [e,sum_const,nsmul_eq_mul]

lemma diff (d j : ℕ) (hd : 0 < d) :
    |delta d j| ≤ if j+1 ∈ Nat.smoothNumbers (d+1) then (1 : ℝ) else 0 := by
  have up : block d (j+1) ⊆ block d j ∪ {j+1} := by
    rintro x ⟨⟨a,b⟩,c⟩
    have : j/d ≤ (j+1)/d := Nat.div_le_div_right (by omega)
    by_cases e : x = j+1
    · exact Or.inr e
    exact Or.inl ⟨⟨by omega,by omega⟩,c⟩
  have down (x : ℕ) (hx : x ∈ block d j) (hn : x ∉ block d (j+1)) : x*d = j+1 := by
    have a := (Nat.div_lt_iff_lt_mul hd).mp hx.1.1
    have b := hx.1.2
    by_contra h
    exact hn ⟨⟨(Nat.div_lt_iff_lt_mul hd).mpr (by omega),by omega⟩,hx.2⟩
  unfold delta
  split
  next =>
    have lo : block d j ⊆ block d (j+1) ∪ {(j+1)/d} := by
      intro x hx
      by_cases h : x ∈ block d (j+1)
      · exact Or.inl h
      · right
        change x = (j+1)/d
        rw [← down x hx h,Nat.mul_div_cancel _ hd]
    have one (x : ℕ) : opt {x} ≤ 1 := by
      unfold opt
      exact (Nat.findGreatest_le _).trans (by simp)
    have h1 := (splitOpt (fin _ _) (Set.finite_singleton _) up).trans
      (Nat.add_le_add_left (one _) _)
    have h2 := (splitOpt (fin _ _) (Set.finite_singleton _) lo).trans
      (Nat.add_le_add_left (one _) _)
    rw [abs_le]
    have a : (opt (block d (j+1)) : ℝ) ≤ opt (block d j) + 1 := by exact_mod_cast h1
    have b : (opt (block d j) : ℝ) ≤ opt (block d (j+1)) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  next hn =>
    have e : block d (j+1) = block d j := by
      apply Set.Subset.antisymm
      · intro x hx
        exact (up hx).resolve_right fun h => hn ((show x = j+1 from h) ▸ hx.2)
      · intro x hx
        by_contra h
        apply hn
        rw [← down x hx h]
        exact Nat.mul_mem_smoothNumbers hx.2 (Nat.mem_smoothNumbers_of_lt hd (by omega))
    simp [e]

lemma count_le (d n : ℕ) : (keys d n).card ≤ n :=
  (card_filter_le _ _).trans (card_range n).le

lemma count_add (d q r : ℕ) :
    (keys d (d.factorial*q+r)).card = (keys d d.factorial).card*q + (keys d r).card := by
  have aux (m s : ℕ) : (keys d (d.factorial*m+s)).card =
      (keys d (d.factorial*m)).card + (keys d s).card := by
    let f (i : ℕ) : ℕ := if d.factorial.Coprime (i+1) then 1 else 0
    have e (k : ℕ) : (keys d k).card = ∑ i ∈ range k, f i := by simp [f,sum_boole,keys]
    rw [e,e,e,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold f
    rw [add_assoc,add_comm (d.factorial*m)]
    simp only [Nat.coprime_add_mul_left_right]
  rw [aux]
  congr 1
  induction q with
  | zero => simp [keys]
  | succ q ih => rw [Nat.mul_succ,aux,ih,Nat.mul_succ]

def rate (d k : ℕ) : ℝ := ((keys d d.factorial).card : ℝ) / ((k : ℝ) * d.factorial)

lemma count_limit (d k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((keys d (n/k)).card : ℝ) / n) atTop (𝓝 (rate d k)) := by
  let P := d.factorial
  let C := (keys d P).card
  have hp : 0 < P := Nat.factorial_pos _
  have lim : Tendsto (fun n : ℕ => (P : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hn0
  apply lt_of_le_of_lt _ hn
  let q := n/k/P
  let r := n/k%P
  have hr : r < P := Nat.mod_lt _ hp
  have eq : P*q+r = n/k := Nat.div_add_mod _ _
  have h1 : k*(P*q) ≤ n := by
    apply le_trans (Nat.mul_le_mul_left k (show P*q ≤ n/k by omega))
    exact Nat.mul_div_le _ _
  have h2 : n ≤ k*(P*q+P) := by
    have h : n/k < P*q+P := by omega
    exact ((Nat.div_lt_iff_lt_mul hk).mp h).le.trans (mul_comm _ _).le
  have e : (keys d (n/k)).card = C*q+(keys d r).card := by
    rw [← eq]
    exact count_add d q r
  have a : (k : ℝ)*(P*q) ≤ n := by exact_mod_cast h1
  have b : (n : ℝ) ≤ k*((P : ℝ)*q+P) := by exact_mod_cast h2
  have c : (C : ℝ) ≤ P := by exact_mod_cast count_le d P
  have u : ((keys d r).card : ℝ) ≤ P := by exact_mod_cast (count_le d r).trans hr.le
  change dist (((keys d (n/k)).card : ℝ) / n) ((C : ℝ) / ((k : ℝ)*P)) ≤ (P : ℝ)/n
  rw [Real.dist_eq,e,Nat.cast_add,Nat.cast_mul,abs_le]
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) C),
      mul_le_mul_of_nonneg_right c (show 0 ≤ (k : ℝ)*P by positivity),
      show 0 ≤ ((keys d r).card : ℝ)*k*P by positivity]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) C),
      mul_le_mul_of_nonneg_right u (show 0 ≤ (k : ℝ)*P by positivity)]

def major (d : ℕ) := (Nat.smoothNumbers (d+1)).indicator (fun m : ℕ => ‖(m : ℝ)⁻¹‖)

lemma summ (d : ℕ) : Summable (fun j => major d (j+1)) := by
  apply (summable_nat_add_iff 1).mpr
  unfold major
  apply summable_subtype_iff_indicator.mp
  let f : ℕ →* ℝ := {
    toFun := fun m => (m : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [norm_inv,Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (d+1)).1

def term (d n j : ℕ) : ℝ := ((keys d (n/(j+1))).card : ℝ) / n * delta d j

lemma convergence (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (opt (Set.Ioc (n/d) n) : ℝ) / n) atTop (𝓝 c) := by
  let g (j : ℕ) := rate d (j+1) * delta d j
  have lim : Tendsto (fun n => ∑' j, term d n j) atTop (𝓝 (∑' j, g j)) := by
    apply tendsto_tsum_of_dominated_convergence (summ d)
    · intro j
      exact (count_limit d (j+1) (by omega)).mul_const _
    filter_upwards [eventually_gt_atTop 0] with n hn j
    have h := diff d j hd
    unfold term major
    rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
    by_cases hs : j+1 ∈ Nat.smoothNumbers (d+1)
    · rw [if_pos hs] at h
      rw [Set.indicator_of_mem hs,Real.norm_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_right (by positivity) h).trans ?_
      have a : ((keys d (n/(j+1))).card : ℝ) * ↑(j+1 : ℕ) ≤ n := by
        exact_mod_cast (Nat.mul_le_mul_right (j+1) (count_le d (n/(j+1)))).trans
          (Nat.div_mul_le_self n (j+1))
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact a
    · rw [if_neg hs] at h
      rw [Set.indicator_of_notMem hs]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  refine ⟨_,lim.congr' (Eventually.of_forall fun n => ?_)⟩
  dsimp only
  rw [tsum_eq_sum (s := range n),expand d n hd,Finset.sum_div]
  · apply sum_congr rfl
    intro j _
    exact div_mul_eq_mul_div _ _ _
  · intro j hj
    have e : n/(j+1) = 0 := Nat.div_eq_of_lt (by simp at hj; omega)
    simp [term,e,keys]

end Trunc

open Trunc in
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1.H1
  intro topCount density d hd
  obtain ⟨c,hc⟩ := convergence d hd
  have eq (n : ℕ) : opt (Set.Ioc (n/d) n) = topCount d n := by
    obtain ⟨A,ha,fa,e⟩ := attain (Set.Ioc (n/d) n)
    apply le_antisymm
    · rw [← e]
      apply Nat.le_findGreatest _ ⟨A,ha,fa,rfl⟩
      exact (Set.ncard_le_ncard ha (Set.finite_Ioc _ _)).trans (by simp)
    · obtain ⟨B,hb,fb,eb⟩ := Nat.findGreatest_spec (P := fun k =>
        ∃ B ⊆ Set.Ioc (n/d) n, ForkFree B ∧ B.ncard = k) (Nat.zero_le n)
        ⟨∅,Set.empty_subset _,by simp [ForkFree],by simp⟩
      exact eb.ge.trans (lower (Set.finite_Ioc _ _) hb fb)
  simp_rw [eq] at hc
  exact ⟨c,hc.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))⟩
