import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1_H2_R2

/-! The first differences of F admit periodic approximations in mean. -/

open Erdos168 Finset Filter
open scoped Topology Classical

namespace Density168

lemma best (n : ℕ) : ∃ S, NonTernary S ∧ S ⊆ Icc 1 n ∧ F n = S.card := by
  obtain ⟨S,h,e⟩ := exists_mem_eq_sup (IntervalNonTernarySets n)
    ⟨∅, by rw [mem_IntervalNonTernarySets_iff]; simp [NonTernary]⟩ card
  exact ⟨S, ((mem_IntervalNonTernarySets_iff n S).mp h).1,
    ((mem_IntervalNonTernarySets_iff n S).mp h).2, e⟩

lemma bound {S : Finset ℕ} {n : ℕ} (h : NonTernary S) (hs : S ⊆ Icc 1 n) :
    S.card ≤ F n :=
  le_sup ((mem_IntervalNonTernarySets_iff n S).mpr ⟨h,hs⟩)

lemma sub {S T : Finset ℕ} (h : NonTernary S) (ht : T ⊆ S) : NonTernary T := by
  intro x
  specialize h x
  grind

-- Replace the multiples of k in an optimizer by a scaled optimizer.
lemma swap {k a b A B : ℕ} (hk : 0 < k) (hc : k.Coprime 6)
    (ha : A / k = a) (hb : k * b ≤ B)
    (hab : ∀ x ≤ A, ¬ k ∣ x → x ≤ B) :
    F A + F b ≤ F B + F a := by
  obtain ⟨S,hS,sS,eS⟩ := best A
  obtain ⟨T,hT,sT,eT⟩ := best b
  let U := S.filter fun x => ¬ k ∣ x
  let V := (Icc 1 a).filter fun x => k*x ∈ S
  let W := T.image (k * ·)
  have hv : NonTernary V := by
    intro x
    have h := hS (k*x)
    rw [mul_left_comm 2 k, mul_left_comm 3 k] at h
    simp only [V, mem_filter]
    tauto
  have hv' := bound hv (show V ⊆ Icc 1 a from filter_subset _ _)
  have hd : S.filter (k ∣ ·) ⊆ V.image (k * ·) := by
    intro x hx
    obtain ⟨h, y, rfl⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_Icc.mp (sS h)
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h⟩,rfl⟩
    · by_contra! hy
      simp [show y = 0 by omega] at l
    · rw [← ha, Nat.le_div_iff_mul_le hk, mul_comm]
      exact r
  have hcard := (card_le_card hd).trans (card_image_le.trans hv')
  have hw (x : ℕ) : k*x ∈ W ↔ x ∈ T :=
    by
      constructor
      · intro h
        obtain ⟨y,hy,e⟩ := mem_image.mp h
        rwa [← Nat.eq_of_mul_eq_mul_left hk e]
      · exact fun h => mem_image_of_mem _ h
  have dw {x : ℕ} (h : x ∈ W) : k ∣ x := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact dvd_mul_right _ _
  have hu {x : ℕ} (h : x ∈ U) := (mem_filter.mp h).2
  have hnt : NonTernary (U ∪ W) := by
    intro x
    by_cases hx : k ∣ x
    · obtain ⟨y,rfl⟩ := hx
      rw [mul_left_comm 2 k, mul_left_comm 3 k]
      have eq (z : ℕ) : k*z ∈ U ∪ W ↔ z ∈ T := by
        rw [mem_union, hw, or_iff_right (fun h => hu h (dvd_mul_right k z))]
      simpa only [eq] using hT y
    · have eq (z : ℕ) (hz : ¬ k ∣ z) : z ∈ U ∪ W ↔ z ∈ U := by
        rw [mem_union, or_iff_left (fun h => hz (dw h))]
      rw [eq x hx, eq _ (mt (hc.of_dvd_right (by decide : 2 ∣ 6)).dvd_of_dvd_mul_left hx),
        eq _ (mt (hc.of_dvd_right (by decide : 3 ∣ 6)).dvd_of_dvd_mul_left hx)]
      exact sub hS (filter_subset _ _) x
  have hs : U ∪ W ⊆ Icc 1 B := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨l,r⟩ := mem_Icc.mp (sS (mem_filter.mp h).1)
      exact mem_Icc.mpr ⟨l,hab x r (hu h)⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨l,r⟩ := mem_Icc.mp (sT hy)
      exact mem_Icc.mpr ⟨Nat.mul_pos hk l,(Nat.mul_le_mul_left k r).trans hb⟩
  have h := bound hnt hs
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ u w => hu u (dw w)),
    show W.card = T.card from card_image_of_injective _ (fun _ _ e =>
      Nat.eq_of_mul_eq_mul_left hk e)] at h
  have e : (S.filter (k ∣ ·)).card + U.card = S.card :=
    card_filter_add_card_filter_not _
  omega

noncomputable def diff (n : ℕ) : ℝ := (F n : ℝ) - F (n-1)

lemma unit_diff (n : ℕ) : diff n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨S,h,s,e⟩ := best n
  obtain ⟨T,g,t,d⟩ := best (n-1)
  have a := bound g (t.trans (Icc_subset_Icc le_rfl (Nat.sub_le n 1)))
  have b : (S.erase n).card ≤ F (n-1) := by
    apply bound (sub h (erase_subset _ _))
    intro x hx
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    obtain ⟨l,r⟩ := mem_Icc.mp (s m)
    exact mem_Icc.mpr ⟨l,by omega⟩
  have c : S.card ≤ (S.erase n).card + 1 := by
    by_cases hn : n ∈ S
    · rw [card_erase_of_mem hn]; omega
    · simp [erase_eq_of_notMem hn]
  change 0 ≤ (F n : ℝ) - F (n-1) ∧ (F n : ℝ) - F (n-1) ≤ 1
  rw [sub_nonneg, sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

lemma scale {k n : ℕ} (hk : 0 < k) (hc : k.Coprime 6) (hn : 0 < n) :
    diff (k*n) = diff n := by
  have hp := Nat.mul_pos hk hn
  have l : k*(n-1) ≤ k*n-1 := by rw [Nat.mul_sub]; simp; omega
  have d : (k*n-1)/k = n-1 := by
    apply le_antisymm
    · have : (k*n-1)/k < n := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm n k]; omega)
      omega
    · rw [Nat.le_div_iff_mul_le hk,mul_comm]; exact l
  have h := swap hk hc (Nat.mul_div_cancel_left n hk) l (by
    intro x hx h
    have : x ≠ k*n := fun e => h (e ▸ dvd_mul_right k n)
    omega)
  have g := swap hk hc d (le_refl (k*n)) (by intros; omega)
  unfold diff
  rw [sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (by omega : F (k*n) + F (n-1) = F n + F (k*n-1))

lemma good {x m : ℕ} (hx : 0 < x) (h2 : ¬ 2^m ∣ x) (h3 : ¬ 3^m ∣ x) :
    diff x = diff (x.gcd (6^m)) := by
  let g := x.gcd (6^m)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have c : (x/g).Coprime (6^m/g) := Nat.coprime_div_gcd_div_gcd hg
  have aux (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ 6) (h : ¬ p^m ∣ x) :
      (x/g).Coprime p := by
    apply c.of_dvd_right
    by_contra hn
    have cp := (hp.coprime_iff_not_dvd.mpr hn).pow_left m
    apply h
    apply dvd_trans _ (show g ∣ x from Nat.gcd_dvd_left _ _)
    apply cp.dvd_of_dvd_mul_left
    rw [Nat.div_mul_cancel (show g ∣ 6^m from Nat.gcd_dvd_right _ _)]
    exact pow_dvd_pow_of_dvd hd m
  have e : x/g*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have k : 0 < x/g := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; omega)
  have r := scale k ((aux 2 Nat.prime_two (by decide) h2).mul_right
    (aux 3 Nat.prime_three (by decide) h3)) hg
  rwa [e] at r

noncomputable def approx (m i : ℕ) := diff ((i+1).gcd (6^m))

lemma err (m n : ℕ) :
    |(F n : ℝ) - ∑ i ∈ range n, approx m i| ≤
      ((n / 2^m : ℕ) : ℝ) + ((n / 3^m : ℕ) : ℝ) := by
  induction n with
  | zero => simp [F_0]
  | succ n ih =>
    have h : |diff (n+1) - approx m n| ≤
        (if 2^m ∣ n+1 then (1:ℝ) else 0) + (if 3^m ∣ n+1 then (1:ℝ) else 0) := by
      obtain ⟨a,b⟩ := unit_diff (n+1)
      have c : 0 ≤ approx m n := (unit_diff _).1
      have d : approx m n ≤ 1 := (unit_diff _).2
      split_ifs with u v v
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · simp [approx, good (Nat.succ_pos n) u v]
    rw [sum_range_succ, Nat.succ_div, Nat.succ_div (b := 3^m)]
    push_cast
    have t := (abs_add_le _ _).trans (add_le_add ih h)
    simp only [diff, Nat.add_sub_cancel] at t
    rw [add_add_add_comm] at t
    rw [show (F n : ℝ) - (∑ i ∈ range n, approx m i) +
        ((F (n+1) : ℝ) - F n - approx m n) =
        (F (n+1) : ℝ) - ((∑ i ∈ range n, approx m i) + approx m n) by ring] at t
    exact t

lemma periodic_bound (m : ℕ) : ∃ L C : ℝ, ∀ n : ℕ,
    |(∑ i ∈ range n, approx m i) - n * L| ≤ C := by
  let P := 6^m
  have hp : 0 < P := by unfold P; positivity
  let s (n : ℕ) := ∑ i ∈ range n, approx m i
  let L := s P / P
  let d (n : ℕ) := |s n - n * L|
  have step (n : ℕ) : d (P+n) = d n := by
    have e : s (P+n) = s P + s n := by
      unfold s
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold approx
      rw [show P+i+1 = i+1+6^m by unfold P; omega, Nat.gcd_add_self_left]
    have l : (P : ℝ)*L = s P := mul_div_cancel₀ _ (by positivity)
    unfold d
    rw [e,Nat.cast_add,add_mul,l,add_sub_add_left_eq_sub]
  refine ⟨L, ∑ i ∈ range P, d i, ?_⟩
  intro n
  change d n ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < P
    · exact single_le_sum (f := d) (fun i _ => abs_nonneg _) (mem_range.mpr hn)
    · have e := step (n-P)
      rw [Nat.add_sub_of_le (by omega : P ≤ n)] at e
      rw [e]
      exact ih _ (by omega)

lemma ratio_err (m n : ℕ) (hn : 0 < n) (L C : ℝ)
    (h : |(∑ i ∈ range n, approx m i) - n * L| ≤ C) :
    |(F n : ℝ)/n - L| ≤ 1/(2:ℝ)^m + 1/(3:ℝ)^m + C/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have aux (p : ℕ) (hp : 0 < p) :
      ((n / p^m : ℕ) : ℝ) ≤ 1/(p:ℝ)^m * n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (p^m)
  have a := (err m n).trans (add_le_add (aux 2 (by decide)) (aux 3 (by decide)))
  norm_num only [Nat.cast_ofNat] at a
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn',
    add_mul, div_mul_cancel₀ _ hn'.ne', add_mul]
  have t := (abs_add_le _ _).trans (add_le_add a h)
  rw [sub_add_sub_cancel] at t
  exact t

end Density168

open Density168

theorem OMA.solution : OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R2.H1
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have small (p : ℝ) (hp : 1 < p) :
      Tendsto (fun m : ℕ => 1 / p^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
  obtain ⟨m,hm⟩ := (((small 2 (by norm_num)).add (small 3 (by norm_num))).eventually
    (gt_mem_nhds (show (0:ℝ)+0 < ε/4 by linarith))).exists
  change 1/(2:ℝ)^m + 1/(3:ℝ)^m < ε/4 at hm
  obtain ⟨L,C,h⟩ := periodic_bound m
  have lim : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have near : ∀ᶠ n : ℕ in atTop, dist ((F n : ℝ)/n) L < ε/2 := by
    filter_upwards [eventually_gt_atTop 0, lim.eventually (gt_mem_nhds
      (show (0:ℝ) < ε/4 by linarith))] with n hn hc
    change C/(n:ℝ) < ε/4 at hc
    rw [Real.dist_eq]
    exact (ratio_err m n hn L C (h n)).trans_lt (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp near
  refine ⟨N,fun i hi j hj => ?_⟩
  exact (dist_triangle_right _ _ L).trans_lt
    ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
