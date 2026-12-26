import OMAReductions.R_arxiv_2603_00344_R1
import Mathlib

section
open OMA.S_arxiv_2603_00344 Finset MeasureTheory

private theorem return_range (o : Offspring) (n : ℕ) (v : Vertex) :
    0 ≤ returnFrom o n v ∧ returnFrom o n v ≤ 1 := by
  induction n generalizing v with
  | zero =>
    rw [returnFrom]
    split_ifs <;> simp
  | succ n ih =>
    rw [returnFrom]
    exact ⟨div_nonneg (sum_nonneg fun j _ => (ih j).1) (by positivity), div_le_one_of_le₀
      ((sum_le_card_nsmul _ _ 1 fun j _ => (ih j).2).trans (by simp)) (by positivity)⟩

private theorem return_meas (n : ℕ) (v : Vertex) :
    Measurable (fun o => returnFrom o n v) := by
  induction n generalizing v with
  | zero => simp [returnFrom]
  | succ n ih =>
    let S (k : ℕ) : Finset Vertex :=
      let ch := (range k).image (fun j => j :: v)
      match v with
      | [] => ch
      | _ :: p => insert p ch
    let g (p : Offspring × ℕ) := (∑ j ∈ S p.2, returnFrom p.1 n j) / ((S p.2).card:ℝ)
    have h : Measurable g := measurable_from_prod_countable_left fun k =>
      (Finset.measurable_sum (S k) fun j _ => ih j).div_const ((S k).card:ℝ)
    exact h.comp (measurable_id.prodMk (measurable_pi_apply v))

private theorem adjacent (o : Offspring) {v j : Vertex} (h : present o v)
    (hj : j ∈ neighbors o v) : present o j ∧ v ∈ neighbors o j := by
  rcases v with _ | ⟨i, p⟩ <;> simp [neighbors] at hj
  · obtain ⟨i, hi, rfl⟩ := hj
    exact ⟨⟨h, hi⟩, by simp [neighbors]⟩
  obtain rfl | ⟨k, hk, rfl⟩ := hj
  · exact ⟨h.1, by cases j <;> simp [neighbors, h.2]⟩
  exact ⟨⟨h, hk⟩, by simp [neighbors]⟩

private theorem step_eq (o : Offspring) (n : ℕ) (v : Vertex) :
    (neighbors o v).card * returnFrom o (n+1) v = ∑ j ∈ neighbors o v, returnFrom o n j := by
  rw [returnFrom]
  exact mul_div_cancel_of_imp' fun h => by simp_all

private theorem interchange (o : Offspring) (S T : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) (ht : ∀ v ∈ T, present o v) (f g : Vertex → ℝ) :
    ∑ v ∈ S, f v * ∑ j ∈ neighbors o v ∩ T, g j =
    ∑ j ∈ T, (∑ v ∈ neighbors o j ∩ S, f v) * g j := by
  simp_rw [mul_sum, sum_mul]
  exact sum_comm' fun v j => by
    simp only [mem_inter]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨(adjacent o (hs v a) b).2, a⟩, c⟩,
      fun ⟨⟨a, b⟩, c⟩ => ⟨b, (adjacent o (ht j c) a).2, c⟩⟩

private theorem return_energy (o : Offspring) (n m : ℕ) (S : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) :
    ∑ v ∈ S, (neighbors o v).card * returnFrom o n v * returnFrom o m v ≤
      (neighbors o []).card * returnFrom o (n+m) [] := by
  induction n generalizing m S with
  | zero =>
    simp only [returnFrom,zero_add,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (return_range _ _ _).1
  | succ n ih =>
    let T := S.biUnion (neighbors o)
    have ht (j) (hj : j ∈ T) : present o j := by
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp hj
      exact (adjacent o (hs v hv) he).1
    rw [add_right_comm]
    refine ((sum_congr rfl fun v hv => ?_).trans (interchange o S T hs ht (returnFrom o m)
      (returnFrom o n))).trans_le ((sum_le_sum fun j _ => ?_).trans (ih (m+1) T ht))
    · have sub : neighbors o v ⊆ T := fun j hj => mem_biUnion.mpr ⟨v,hv,hj⟩
      rw [step_eq,inter_eq_left.mpr sub,mul_comm]
    · rw [mul_right_comm,step_eq]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
        fun v _ _ => (return_range _ _ _).1) (return_range _ _ _).1

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1.H2 := by
  intro μ n L B hL hB E me hE he
  let P := treeLaw μ
  have : IsProbabilityMeasure P := by unfold P treeLaw; infer_instance
  have hi : Integrable (fun o => returnFrom o (2*n) []) P :=
    .of_bound (return_meas _ _).aestronglyMeasurable 1 (ae_of_all _ fun o =>
      (Real.norm_of_nonneg (return_range _ _ _).1).trans_le (return_range _ _ _).2)
  rw [div_mul_eq_mul_div, mul_comm]
  refine div_le_div_of_nonneg_right ((setIntegral_ge_of_const_le_real me (measure_ne_top _ _)
    (fun o ho => ?_) hi.integrableOn).trans (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun o => (return_range _ _ _).1) (ae_of_all _ hE))) (by positivity)
  obtain ⟨S,w,hr,h0,hs,hw,hm⟩ := he o ho
  let d (v) : ℝ := (neighbors o v).card
  have hd (v) : 0 ≤ d v := Nat.cast_nonneg _
  have hroot : 1 ≤ d [] := by
    obtain ⟨_|⟨i,_|_⟩,hv,hp⟩ := hE ho 1 <;> simp at hv
    exact Nat.one_le_cast.2 (card_pos.2 ⟨_, mem_image_of_mem _ (mem_range.2 hp.2)⟩)
  have pr (v) (hv : v ∈ S) := (hs v hv).1
  have a (k : ℕ) : d [] * L^k ≤ ∑ v ∈ S, d v * returnFrom o k v * w v := by
    induction k with
    | zero => simp [returnFrom,ite_mul,mul_ite,hr,h0]
    | succ k ih =>
      rw [pow_succ,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right ih hL.le).trans ?_
      rw [sum_mul]
      refine (sum_le_sum fun v hv => ?_).trans ((interchange o S S pr pr (returnFrom o k)
        w).trans_le (sum_le_sum fun v hv => ?_))
      · exact Eq.trans_le (by unfold d; ring)
          (mul_le_mul_of_nonneg_left (hw v hv) (return_range _ _ _).1)
      · unfold d
        rw [step_eq]
        exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
          fun i _ _ => (return_range _ _ _).1) (hs v hv).2
  rw [two_mul, div_le_iff₀ hB]
  refine (le_mul_of_one_le_left (by positivity) hroot).trans
    (le_of_mul_le_mul_left ?_ (one_pos.trans_le hroot))
  calc d [] * (d [] * L^(n+n)) = (d [] * L^n)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (a n) 2
    _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun v _ => mul_nonneg (mul_nonneg (hd v)
        (return_range o n v).1) (return_range o n v).1) (fun v _ => mul_nonneg (hd v)
        (sq_nonneg (w v))) fun v _ => le_of_eq (by ring)
    _ ≤ d [] * returnFrom o (n+n) [] * B := mul_le_mul (return_energy o n n S pr) hm
        (sum_nonneg fun v _ => mul_nonneg (hd v) (sq_nonneg _))
        (mul_nonneg (hd _) (return_range _ _ _).1)
    _ = _ := mul_assoc ..

end
