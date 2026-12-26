import OMAReductions.R_mo_462058_R1_H2_R1_H3_R1

-- Credit: @a458312

namespace WalkLayers
open Finset OMA.S_mo_462058

section

lemma flip (u v : Vertex) : u ∈ neighbors v ↔ v ∈ neighbors u := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  unfold neighbors
  dsimp only
  split_ifs <;> simp <;> omega

lemma once (u : Vertex) : (neighbors u).Nodup := by
  rcases u with ⟨i,j⟩
  unfold neighbors
  dsimp only
  split_ifs <;> simp <;> omega

lemma near {u v : Vertex} (h : u ∈ neighbors v) :
    u.1+u.2+1 = v.1+v.2 ∨ v.1+v.2+1 = u.1+u.2 := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  simp only [neighbors] at h
  split_ifs at h <;> simp at h <;> dsimp only <;> omega

/-- Count closed walks with some visits selected. V includes the starting
point among possible selections, W excludes it. The length comes first. -/
theorem counts (f : Vertex → Bool) :
    ∃ V W : ℕ → ℕ → Vertex → ℚ,
    (∀ n i v, V n i v = ((walkSums f n v).map (fun s => (s.choose i : ℚ))).sum) ∧
    (∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0) ∧
    (∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum) ∧
    (∀ n v, V n 0 v = W n 0 v) ∧
    (∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0) := by
  let V (n i : ℕ) (v : Vertex) :=
    ((walkSums f n v).map (fun s => (s.choose i : ℚ))).sum
  let W (n i : ℕ) (v : Vertex) : ℚ :=
    match n with
    | 0 => if v=(0,0) ∧ i=0 then 1 else 0
    | n+1 => ((neighbors v).map (V n i)).sum
  refine ⟨V,W,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro n v
    cases n with
    | zero =>
      by_cases e : v = (0,0) <;> simp [V,W,walkSums,e]
    | succ n =>
      simp only [V,W,walkSums,Multiset.map_map,Function.comp_def,Nat.choose_zero_right,
        Multiset.map_bind,Multiset.sum_bind,Multiset.map_coe,Multiset.sum_coe]
  · intro n i v
    cases n with
    | zero =>
      by_cases e : v = (0,0)
      · subst v
        cases i <;> cases hf : f (0,0) <;> simp [V,W,walkSums,hf,Nat.choose]
      · simp [V,W,walkSums,e]
    | succ n =>
      cases hf : f v
      · simp only [V,W,walkSums,hf,Bool.toNat_false,zero_add,Bool.false_eq_true,if_false,
          add_zero,Multiset.map_map,Function.comp_def,Multiset.map_bind,Multiset.sum_bind,
          Multiset.map_coe,Multiset.sum_coe]
      · simp only [V,W,walkSums,hf,Bool.toNat_true,if_true,
          Multiset.map_map,Function.comp_def,Nat.add_comm 1,Nat.choose_succ_succ,
          Nat.cast_add,Multiset.sum_map_add,Multiset.map_bind,Multiset.sum_bind,
          Multiset.map_coe,Multiset.sum_coe,List.sum_map_add]
        ac_rfl

end

section

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀ hm

lemma nonneg (n i : ℕ) (u : Vertex) :
    0 ≤ W n i u ∧ 0 ≤ V n i u := by
  induction n generalizing i u with
  | zero =>
    have h (j : ℕ) : 0 ≤ W 0 j u := by rw [hz]; split <;> norm_num
    refine ⟨h _,?_⟩
    cases i with
    | zero => rw [h₀]; exact h _
    | succ i =>
      rw [hm]
      exact add_nonneg (h _) (by split; exact h _; exact le_rfl)
  | succ n ih =>
    have h (j : ℕ) : 0 ≤ W (n+1) j u := by
      rw [hs,← List.sum_toFinset _ (once _)]
      exact Finset.sum_nonneg fun x _ => (ih j x).2
    refine ⟨h _,?_⟩
    cases i with
    | zero => rw [h₀]; exact h _
    | succ i =>
      rw [hm]
      exact add_nonneg (h _) (by split; exact h _; exact le_rfl)

lemma outside (n i : ℕ) (u : Vertex)
    (hu : n < u.1+u.2 ∨ n%2 ≠ (u.1+u.2)%2) :
    W n i u = 0 ∧ V n i u = 0 := by
  induction n generalizing i u with
  | zero =>
    have hn : u ≠ (0,0) := by rintro rfl; norm_num at hu
    cases i <;> simp [h₀,hm,hz,hn]
  | succ n ih =>
    have h (j : ℕ) : W (n+1) j u = 0 := by
      rw [hs,← List.sum_toFinset _ (once _)]
      refine sum_eq_zero fun x hx => (ih j x ?_).2
      have := near (List.mem_toFinset.mp hx)
      omega
    cases i <;> simp [hm,h₀,h]

lemma up_one {n i : ℕ} {u v : Vertex} (h : u ∈ neighbors v) :
    V n i u ≤ W (n+1) i v := by
  rw [hs,← List.sum_toFinset _ (once _)]
  exact single_le_sum (f:=V n i) (fun x _ => (nonneg hz hs h₀ hm n i x).2)
    (List.mem_toFinset.mpr h)

lemma lower (n i : ℕ) (u : Vertex) : W n i u ≤ V n i u := by
  cases i with
  | zero => exact (h₀ _ _).ge
  | succ i =>
    rw [hm]
    exact le_add_of_nonneg_right (by split; exact (nonneg hz hs h₀ hm n i u).1; exact le_rfl)

lemma next_mark (n i : ℕ) (u : Vertex) (hu : f u = true) :
    W n i u ≤ V n (i+1) u := by
  rw [hm,if_pos hu]
  exact le_add_of_nonneg_left (nonneg hz hs h₀ hm _ _ _).1

end

lemma inside {u : Vertex} {n : ℕ} (h : u.1+u.2 ≤ n) : u ∈ Iic (n,n) := by
  exact mem_Iic.mpr ⟨by omega,by omega⟩

lemma restrict_sum (U : Vertex → ℚ) (B : Finset Vertex) (h : ∀ x ∉ B, U x = 0)
    (v : Vertex) : ((neighbors v).map U).sum =
      ∑ u ∈ B, if u ∈ neighbors v then U u else 0 := by
  rw [← List.sum_toFinset U (once _),← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr (mem_filter.mp hx).2
  · intro x hx hn
    exact h x (fun p => hn (mem_filter.mpr ⟨p,List.mem_toFinset.mp hx⟩))

lemma swap_sum (U T : Vertex → ℚ) (B : Finset Vertex)
    (hu : ∀ x ∉ B, U x = 0) (ht : ∀ x ∉ B, T x = 0) :
    ∑ v ∈ B, ((neighbors v).map U).sum * T v =
    ∑ u ∈ B, U u * ((neighbors u).map T).sum := by
  simp only [restrict_sum U B hu,restrict_sum T B ht,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [flip u v,ite_mul,mul_ite,mul_zero,zero_mul]

end

section

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀ hm

/-- Move a step from the left to the right of a marked visit. The
boundary at time zero contributes just the observation at the corner. -/
lemma telescope (n i j : ℕ) (B : Finset Vertex)
    (hb : ∀ u : Vertex, u.1+u.2 ≤ n → u ∈ B) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, W d i v * V (n-d) (j+1) v) =
    (∑ d ∈ range (n+1), ∑ v ∈ B, V d i v * W (n-d) (j+1) v) +
      if i=0 then V n (j+1) (0,0) else 0 := by
  have stop : (∑ v ∈ B, V n i v * W (n-n) (j+1) v) = 0 := by simp [hz]
  have start : (∑ v ∈ B, W 0 i v * V (n-0) (j+1) v) =
      if i=0 then V n (j+1) (0,0) else 0 := by
    have hc : (0,0) ∈ B := hb _ (Nat.zero_le n)
    by_cases h : i=0 <;> simp [hz,h,hc,ite_mul]
  rw [sum_range_succ',start,sum_range_succ (fun d => ∑ v ∈ B, V d i v * W (n-d) (j+1) v),
    stop,add_zero]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hdn := mem_range.mp hd
  have vt (a b : ℕ) (ha : a ≤ n) : ∀ x ∉ B, V a b x = 0 := by
    intro x hx
    have hh : n < x.1+x.2 := lt_of_not_ge (fun e => hx (hb _ e))
    exact (outside hz hs h₀ hm a b x (Or.inl (by omega))).2
  rw [show n-d=n-(d+1)+1 by omega]
  simp only [hs]
  exact swap_sum _ _ _ (vt d i (by omega)) (vt (n-(d+1)) (j+1) (by omega))

/-- The convolution with a marked central visit counts choices of
i earlier visits, the pivot, and j later visits. -/
theorem gram (n i j : ℕ) (B : Finset Vertex)
    (hb : ∀ u : Vertex, u.1+u.2 ≤ n → u ∈ B) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, if f v then W d i v * W (n-d) j v else 0) =
      V n (i+j+1) (0,0) := by
  induction i generalizing j with
  | zero =>
    have H := telescope hz hs h₀ hm n 0 j B hb
    simp only [h₀,hm,mul_add,mul_ite,mul_zero,if_true,sum_add_distrib] at H
    rw [Nat.zero_add,hm]
    exact add_left_cancel H
  | succ i ih =>
    have H := telescope hz hs h₀ hm n (i+1) j B hb
    simp only [hm,mul_add,add_mul,mul_ite,ite_mul,mul_zero,zero_mul,Nat.succ_ne_zero,
      if_false,add_zero,sum_add_distrib] at H
    rw [show i+1+j+1=i+(j+1)+1 by omega]
    exact (add_left_cancel H).trans (ih (j+1))

end

end

section

/-- Coefficient at length n of the unrestricted (all colors allowed)
walk kernel in the quadrant. -/
def K : ℕ → Vertex → Vertex → ℚ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => ∑ z ∈ (neighbors x).toFinset, K n z y

def len (x y : Vertex) :=
  (x.1-y.1)+(y.1-x.1)+(x.2-y.2)+(y.2-x.2)

lemma origin_len (x : Vertex) : len x (0,0) = x.1+x.2 ∧ len (0,0) x = x.1+x.2 := by
  simp [len]

end

section

lemma len_step {x z : Vertex} (h : z ∈ neighbors x) (y : Vertex) :
    len z y + 1 = len x y ∨ len z y = len x y + 1 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := z
  have horz : (a+1=c ∨ c+1=a) ∧ b=d ∨ (b+1=d ∨ d+1=b) ∧ a=c := by
    simp only [neighbors] at h
    split_ifs at h <;> simp at h <;> omega
  rcases horz with ⟨le,rfl⟩|⟨le,rfl⟩
  · have he : c-y.1+(y.1-c)+1 = a-y.1+(y.1-a) ∨ c-y.1+(y.1-c) = a-y.1+(y.1-a)+1 := by omega
    simp only [len]
    omega
  · have he : d-y.2+(y.2-d)+1 = b-y.2+(y.2-b) ∨ d-y.2+(y.2-d) = b-y.2+(y.2-b)+1 := by omega
    simp only [len]
    omega

lemma K_support {n : ℕ} {x y : Vertex} (h : K n x y ≠ 0) :
    ∃ k : ℕ, n = len x y + 2*k := by
  induction n generalizing x with
  | zero =>
    have e : x = y := by by_contra hn;simp [K,hn] at h
    exact ⟨0,by simp [e,len]⟩
  | succ n ih =>
    rw [K] at h
    obtain ⟨z,hz,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k,he⟩ := ih hk
    rcases len_step (List.mem_toFinset.mp hz) y with hd|hd
    · exact ⟨k,by omega⟩
    exact ⟨k+1,by omega⟩

lemma K_early {n : ℕ} {x y : Vertex} (h : n < len x y) : K n x y = 0 := by
  by_contra ne
  obtain ⟨k,e⟩ := K_support ne
  omega

lemma K_expand (n a b : ℕ) (y : Vertex) :
    K (n+1) (a,b) y =
      K n (a+1,b) y + K n (a,b+1) y +
      (if a = 0 then 0 else K n (a-1,b) y) +
      (if b = 0 then 0 else K n (a,b-1) y) := by
  rw [K,List.sum_toFinset _ (once _)]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [neighbors,ha,hb,add_assoc]

lemma K_reflect (n : ℕ) (x y : Vertex) : K n x.swap y.swap = K n x y := by
  induction n generalizing x with
  | zero => simp [K]
  | succ n ih =>
    have he (a b : ℕ) : K n (b,a) y.swap = K n (a,b) y := ih (a,b)
    obtain ⟨a,b⟩ := x
    change K (n+1) (b,a) y.swap = _
    rw [K_expand,K_expand,he,he,he,he]
    ring

end

section

lemma to_zero {n a b : ℕ} (h : n < a+b) :
    K n (a,b) (0,0) = 0 := K_early (by simpa [len] using h)

lemma shortest (a b : ℕ) : K (a+b) (a,b) (0,0) = ((a+b).choose a : ℚ) := by
  suffices ∀ n a b, a+b=n → K n (a,b) (0,0) = (n.choose a : ℚ) from this _ a b rfl
  intro n
  induction n with
  | zero =>
    intro a b h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp [K]
  | succ n ih =>
    intro a b h
    rw [K_expand,to_zero (show n<a+1+b by omega),to_zero (show n<a+(b+1) by omega)]
    cases a with
    | zero =>
      have e : b ≠ 0 := by omega
      simp [e,ih 0 (b-1) (by omega)]
    | succ a =>
      cases b with
      | zero =>
        have e : a=n := by omega
        subst a
        simp [ih n 0 rfl]
      | succ b =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,zero_add]
        rw [ih a (b+1) (by omega),ih (a+1) b (by omega),Nat.choose_succ_succ,Nat.cast_add]

/-- At one step pair beyond the minimum, exactly one step points
away from the corner. The two summands distinguish its direction. -/
def detour (a b : ℕ) : ℚ :=
  (a+1:ℚ)*((a+b+2).choose (a+2):ℚ)+(b+1:ℚ)*((a+b+2).choose a:ℚ)

lemma more (a b : ℕ) :
    detour a b =
      ((a+b+1).choose (a+1):ℚ) + ((a+b+1).choose a:ℚ) +
      (if a=0 then 0 else detour (a-1) b) +
      (if b=0 then 0 else detour a (b-1)) := by
  unfold detour
  rw [Nat.choose_succ_succ (a+b+1) (a+1)]
  cases a <;> cases b
  · norm_num [Nat.choose]
  · rename_i b
    simp only [zero_add,Nat.succ_ne_zero,if_true,if_false,Nat.succ_sub_one,
      Nat.choose_zero_right,Nat.cast_one,Nat.cast_add,Nat.cast_zero]
    ring
  · rename_i a
    rw [Nat.choose_succ_succ (a+1+0+1) a]
    simp only [Nat.succ_ne_zero,if_true,if_false,Nat.succ_sub_one,Nat.add_zero,
      Nat.choose_succ_self,Nat.choose_self,Nat.cast_one,Nat.cast_add,Nat.cast_zero]
    ring
  · rename_i a b
    rw [Nat.choose_succ_succ (a+1+(b+1)+1) a]
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,
      show a+(b+1)+2=a+1+(b+1)+1 by omega,show a+1+b+2=a+1+(b+1)+1 by omega,
      Nat.cast_add,Nat.cast_one]
    ring

lemma one_back (a b : ℕ) : K (a+b+2) (a,b) (0,0) = detour a b := by
  suffices ∀ n a b, a+b=n → K (n+2) (a,b) (0,0) = detour a b from this _ a b rfl
  intro n
  induction n with
  | zero =>
    intro a b h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    rw [K_expand,more]
    simp [shortest 1 0,shortest 0 1]
  | succ n ih =>
    intro a b h
    have e (i l : ℕ) (hl : i+l=n+1+1) :
        K (n+1+1) (i,l) (0,0) = ((a+b+1).choose i : ℚ) := by
      rw [←hl,shortest,h,hl]
    rw [K_expand,more,e (a+1) b (by omega),e a (b+1) (by omega)]
    split_ifs
    · rfl
    · rw [ih a (b-1) (by omega)]
    · rw [ih (a-1) b (by omega)]
    · rw [ih a (b-1) (by omega),ih (a-1) b (by omega)]

end

section

/-- Total number of visits to x over all corner loops of length 2n. -/
def wt (n : ℕ) (x : Vertex) :=
  ∑ t ∈ range (2*n+1), K t x (0,0) * K (2*n-t) x (0,0)

lemma wt_flip (n : ℕ) (x : Vertex) : wt n x.swap = wt n x := by
  unfold wt
  have e (k : ℕ) : K k x.swap (0,0) = K k x (0,0) := K_reflect k x (0,0)
  simp_rw [e]

lemma wt_far {n : ℕ} {x : Vertex} (h : n < x.1+x.2) : wt n x = 0 := by
  rcases x with ⟨a,b⟩
  apply sum_eq_zero
  intro t ht
  dsimp only at h
  rcases lt_or_ge t (a+b) with l|l
  · rw [to_zero l,zero_mul]
  rw [to_zero (show 2*n-t<a+b by omega),mul_zero]

lemma wt_first (a b : ℕ) :
    wt (a+b) (a,b) = ((a+b).choose a : ℚ)^2 := by
  unfold wt
  rw [sum_eq_single (a+b)]
  · rw [show 2*(a+b)-(a+b)=a+b by omega,shortest,pow_two]
  · intro t ht h
    rw [mem_range] at ht
    rcases lt_or_gt_of_ne h with l|l
    · rw [to_zero l,zero_mul]
    rw [to_zero (show 2*(a+b)-t<a+b by omega),mul_zero]
  · exact fun h => False.elim (h (mem_range.mpr (by omega)))

lemma wt_second (a b : ℕ) :
    wt (a+b+1) (a,b) = 2*((a+b).choose a : ℚ)*detour a b := by
  let d := a+b
  let J : Finset ℕ := {d,d+2}
  let f (t : ℕ) := K t (a,b) (0,0) * K (2*(d+1)-t) (a,b) (0,0)
  have incl : J ⊆ range (2*(d+1)+1) := by
    intro x h
    simp [J] at h
    exact mem_range.mpr (by omega)
  have e : ∑ t ∈ J, f t = ∑ t ∈ range (2*(d+1)+1), f t := by
    apply sum_subset incl
    intro t ht hn
    rw [mem_range] at ht
    simp [J] at hn
    by_cases h : K t (a,b) (0,0) = 0
    · exact mul_eq_zero_of_left h _
    obtain ⟨k,he⟩ := K_support h
    rw [(origin_len _).1] at he
    change t=d+2*k at he
    exact mul_eq_zero_of_right _ (to_zero (show 2*(d+1)-t<a+b by unfold d at *;omega))
  change (∑ t ∈ range (2*(d+1)+1), f t) = _
  rw [←e,show J={d,d+2} from rfl,sum_pair (by omega : d ≠ d+2)]
  unfold f
  rw [show 2*(d+1)-d=d+2 by omega,show 2*(d+1)-(d+2)=d by omega]
  unfold d
  rw [shortest,one_back]
  ring

end

section

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀

lemma zero_weight (n : ℕ) (x : Vertex) : W n 0 x = K n x (0,0) := by
  induction n generalizing x with
  | zero => simp [hz,K]
  | succ n ih =>
    rw [hs,K,← List.sum_toFinset _ (once _)]
    exact sum_congr rfl fun z _ => (h₀ n z).trans (ih z)

end

/-- Decompose the first moment by the distance of the selected visit. -/
lemma shell_sum (n : ℕ) (u : Vertex → ℚ) (hu : ∀ x : Vertex, n < x.1+x.2 → u x = 0) :
    (∑ x ∈ Iic ((2*n,2*n) : Vertex), u x) =
    ∑ d ∈ range (n+1), ∑ i ∈ range (d+1), u (i,d-i) := by
  let B := Iic ((2*n,2*n) : Vertex)
  let r (x : Vertex) := x.1+x.2
  have he : (∑ x ∈ B with r x ∈ range (n+1), u x) = ∑ x ∈ B, u x := by
    refine sum_subset (filter_subset _ _) fun x hx hn => hu x ?_
    have h : r x ∉ range (n+1) := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    simp [r] at h
    omega
  rw [←he,←sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hdn := mem_range.mp hd
  refine sum_bij' (fun x _ => x.1) (fun i _ => (i,d-i)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := (mem_filter.mp hx).2
    unfold r at this
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    refine mem_filter.mpr ⟨inside (by dsimp;omega),?_⟩
    unfold r;dsimp;omega
  · intro x hx
    have := (mem_filter.mp hx).2
    unfold r at this
    exact Prod.ext rfl (by dsimp;omega)
  · intro _ _;rfl
  · intro x hx
    have := (mem_filter.mp hx).2
    unfold r at this
    rw [show (x.1,d-x.1) = x from Prod.ext rfl (by dsimp;omega)]

lemma measured (b : Vertex → Bool) (n : ℕ) :
    ((walkSums b (2*n) (0,0)).map (fun s => (s.choose 1 : ℚ))).sum =
    ∑ d ∈ range (n+1), ∑ i ∈ range (d+1),
      ((b (i,d-i)).toNat : ℚ)*wt n (i,d-i) := by
  obtain ⟨U,Z,ho,gz,gs,g₀,gm⟩ := counts b
  let B := Iic ((2*n,2*n) : Vertex)
  have he := gram gz gs g₀ gm (2*n) 0 0 B (fun _ => inside)
  rw [←ho,←he,sum_comm]
  have z (x : Vertex) (hx : n < x.1+x.2) : ((b x).toNat : ℚ)*wt n x = 0 :=
    by rw [wt_far hx,mul_zero]
  rw [←shell_sum n (fun x => ((b x).toNat : ℚ)*wt n x) z]
  refine sum_congr rfl fun x _ => ?_
  unfold wt
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [zero_weight gz gs g₀,zero_weight gz gs g₀]
  cases b x <;> simp

end

section

def digit (f g : Vertex → Bool) (d i : ℕ) : ℤ :=
  ((f (i,d-i)).toNat : ℤ) - (g (i,d-i)).toNat

def shell (f g : Vertex → Bool) (n d : ℕ) : ℚ :=
  ∑ i ∈ range (d+1), (digit f g d i : ℚ)*wt n (i,d-i)

def no_change (f g : Vertex → Bool) (m : ℕ) : Prop :=
  ∀ x : Vertex, x.1+x.2 < m →
    (f x).toNat + (f x.swap).toNat = (g x).toNat + (g x.swap).toNat

lemma lower_cancels {f g : Vertex → Bool} {n m d : ℕ}
    (h : no_change f g m) (hd : d < m) : shell f g n d = 0 := by
  let F (i : ℕ) := (digit f g d i : ℚ)*wt n (i,d-i)
  have e (i : ℕ) (hi : i ∈ range (d+1)) : F (d+1-1-i) + F i = 0 := by
    have him := mem_range.mp hi
    have he : d-(d-i)=i := by omega
    have rev : digit f g d (d-i) = -digit f g d i := by
      have hh := h (i,d-i) (by dsimp;omega)
      unfold digit
      dsimp only [Prod.swap] at hh
      rw [he]
      omega
    have same : wt n (d-i,i) = wt n (i,d-i) := wt_flip n (i,d-i)
    unfold F
    rw [Nat.add_sub_cancel,rev,he,same,Int.cast_neg,neg_mul,neg_add_cancel]
  have z : (∑ i ∈ range (d+1), (F (d+1-1-i)+F i)) = 0 := sum_eq_zero e
  rw [sum_add_distrib,sum_range_reflect] at z
  change (∑ i ∈ range (d+1), F i) = 0
  linarith

lemma total (b : Vertex → Bool) (n : ℕ) :
    ((walkSums b (2*n) (0,0)).sum : ℚ) = ∑ d ∈ range (n+1), ∑ i ∈ range (d+1),
      ((b (i,d-i)).toNat : ℚ)*wt n (i,d-i) := by
  rw [Nat.cast_multiset_sum]
  simpa only [Nat.choose_one_right] using measured b n

lemma collapse {f g : Vertex → Bool} {n : ℕ}
    (obs : (walkSums f (2*n) (0,0)).sum = (walkSums g (2*n) (0,0)).sum) :
    ∑ d ∈ range (n+1), shell f g n d = 0 := by
  have he := total f n
  rw [obs,total] at he
  unfold shell digit
  simp only [Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr he.symm

lemma front {f g : Vertex → Bool} {m : ℕ}
    (h : no_change f g m)
    (obs : (walkSums f (2*m) (0,0)).sum = (walkSums g (2*m) (0,0)).sum)
    (next : (walkSums f (2*(m+1)) (0,0)).sum = (walkSums g (2*(m+1)) (0,0)).sum) :
    shell f g m m = 0 ∧ shell f g (m+1) m + shell f g (m+1) (m+1) = 0 := by
  have z (n : ℕ) : ∑ d ∈ range m, shell f g n d = 0 :=
    sum_eq_zero (fun d hd => lower_cancels h (mem_range.mp hd))
  have a := collapse obs
  have b := collapse next
  rw [sum_range_succ,z,zero_add] at a
  rw [sum_range_succ,sum_range_succ,z,zero_add] at b
  exact ⟨a,b⟩

end

section

lemma nominal_sum (f g : Vertex → Bool) (n : ℕ) :
    shell f g n n = ((∑ i ∈ range (n+1), digit f g n i * (n.choose i : ℤ)^2 : ℤ) : ℚ) := by
  rw [Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i+(n-i)=n := by have := mem_range.mp hi;omega
  have hw := wt_first i (n-i)
  rw [h] at hw
  rw [hw,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma next_sum (f g : Vertex → Bool) (n : ℕ) :
    shell f g (n+1) n =
      ((∑ i ∈ range (n+1), digit f g n i * (2 * (n.choose i : ℤ)) *
        (((i:ℤ)+1)*((n+2).choose (i+2):ℤ) +
          (((n-i:ℕ):ℤ)+1)*((n+2).choose i:ℤ)) : ℤ) : ℚ) := by
  rw [Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i+(n-i)=n := by have := mem_range.mp hi;omega
  have hw := wt_second i (n-i)
  unfold detour at hw
  rw [h] at hw
  rw [hw]
  push_cast
  ring

theorem two_rows : OMA.R_mo_462058_R1_H2_R1_H3_R1.H1 := by
  intro f g n h obs next
  obtain ⟨ha,hb⟩ := front (f:=f) (g:=g) (m:=n) h obs next
  rw [nominal_sum] at ha
  rw [next_sum,nominal_sum,←Int.cast_add] at hb
  exact ⟨Int.cast_eq_zero.mp ha,Int.cast_eq_zero.mp hb⟩

end

end WalkLayers

theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1_H3_R1.H1 := WalkLayers.two_rows
