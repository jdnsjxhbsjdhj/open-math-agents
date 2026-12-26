import OMAStatements.S_mo_462058

-- Reduction mo-462058.R2 of Recovering a binary function on a lattice by studying its sum along closed walks
-- Credit: @a458312

/-!
# Separating finite from infinite color classes by marked walks

For GSofer's quarter-plane problem (MathOverflow 462058), the two
classes can be studied separately. Even an infinite competitor
cannot mimic a finite configuration. More quantitatively, a chain
of k+1 occupied points in radius R can be told apart from every
configuration of ≤ k occupied points by lengths ≤ 2(k+1)R and
binomial moments of order ≤ 2k+1.

The proof below uses no convergence assumptions. The central chosen
visit gives a convolution Gram identity (gram). A short polynomial
dependence exists by counting variables (dependence). Equality of
the measured energies transfers it to the competitor by positivity
(transfer). Leading terms on geodesics force independence in the
presence of a long chain (independent). These yield distinguish.
Dickson's lemma and complementation handle both colors.
-/

namespace OMA.R_mo_462058_R2
open OMA.S_mo_462058 Finset

/-- A single occupied point against a finite antichain. -/
def H1 : Prop :=
  ∀ (f g : Vertex → Bool) (p : Vertex),
    (∀ v, f v = true ↔ v = p) →
    {v | g v = true}.Finite →
    (∀ u v : Vertex, g u = true → g v = true → u ≤ v → u = v) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1))

/-- Finite configurations with at least two points each. The height
of the larger configuration is bounded by the size of the smaller. -/
def H2 : Prop :=
  ∀ (f g : Vertex → Bool) (S T : Finset Vertex),
    (∀ v, f v = true ↔ v ∈ S) → (∀ v, g v = true ↔ v ∈ T) →
    2 ≤ S.card → S.card ≤ T.card →
    (∀ x : ℕ → Vertex, StrictMono x → ∃ i ≤ S.card, x i ∉ T) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1))

/-- The regime where each color occurs infinitely often on both sides. -/
def H3 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ b : Bool, {v | f v = b}.Infinite) →
    (∀ b : Bool, {v | g v = b}.Infinite) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1))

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

lemma translate (f : Vertex → Bool) (B : Finset Vertex) (n a b : ℕ)
    (U T : ℕ → Vertex → ℚ) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, if f v then
      (if a ≤ d then U (d-a) v else 0) * (if b ≤ n-d then T (n-d-b) v else 0) else 0) =
      if a+b ≤ n then (∑ d ∈ range (n-a-b+1), ∑ v ∈ B, if f v then U d v * T (n-a-b-d) v else 0) else 0 := by
  let L (d : ℕ) := ∑ v ∈ B, if f v then
      (if a ≤ d then U (d-a) v else 0) * (if b ≤ n-d then T (n-d-b) v else 0) else 0
  have z (d : ℕ) (h : ¬(a ≤ d ∧ b ≤ n-d)) : L d = 0 := by
    by_cases h₁ : a ≤ d
    · have h₂ : ¬b ≤ n-d := fun t => h ⟨h₁,t⟩
      simp [L,h₂]
    · simp [L,h₁]
  by_cases hab : a+b ≤ n
  · rw [if_pos hab]
    let E := (range (n+1)).filter fun d => a ≤ d ∧ b ≤ n-d
    have e : (∑ d ∈ E, L d) = ∑ d ∈ range (n+1), L d := by
      refine sum_subset (filter_subset _ _) ?_
      intro d hd hn
      exact z d (fun h => hn (mem_filter.mpr ⟨hd,h⟩))
    rw [← e]
    symm
    refine sum_bij' (fun d _ => a+d) (fun d _ => d-a) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_range] at hd
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    · intro d hd
      obtain ⟨hd,ha,hb⟩ := mem_filter.mp hd
      rw [mem_range] at hd ⊢
      omega
    · intro d _
      omega
    · intro d hd
      have ha := (mem_filter.mp hd).2.1
      omega
    · intro d hd
      rw [mem_range] at hd
      have ha : a ≤ a+d := by omega
      have hb : b ≤ n-(a+d) := by omega
      simp only [L,if_pos ha,if_pos hb,show a+d-a=d by omega,
        show n-(a+d)-b=n-a-b-d by omega]
  · rw [if_neg hab]
    exact sum_eq_zero fun d hd => z d (by have := mem_range.mp hd; omega)

lemma hidden (f : Vertex → Bool) (B : Finset Vertex) (U : ℕ → Vertex → ℚ)
    (L : ℕ) (h : ∀ n ≤ L, ∀ v ∈ B, f v = true → U n v = 0) :
    ∀ n ≤ L, (∑ d ∈ range (2*n+1), ∑ v ∈ B, if f v then U d v * U (2*n-d) v else 0) = 0 := by
  intro n hn
  refine sum_eq_zero fun d hd => sum_eq_zero fun v hv => ?_
  split
  next hf =>
    by_cases h₁ : d ≤ n
    · rw [h d (by omega) v hv hf,zero_mul]
    · rw [h (2*n-d) (by omega) v hv hf,mul_zero]
  next => rfl

/-- The first nonzero vector of coefficients would give a strictly
positive sum of squares. This uses only even-length observations. -/
lemma visible (f : Vertex → Bool) (B : Finset Vertex) (U : ℕ → Vertex → ℚ)
    (L : ℕ) (h : ∀ n ≤ L, (∑ d ∈ range (2*n+1), ∑ v ∈ B, if f v then U d v * U (2*n-d) v else 0) = 0) :
    ∀ n ≤ L, ∀ v ∈ B, f v = true → U n v = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn v hv hf
    have eq := h n hn
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))] at eq
    · rw [show 2*n-n=n by omega] at eq
      have nn (x : Vertex) (_ : x ∈ B) :
          0 ≤ (if f x then U n x * U n x else 0) := by
        split
        · exact mul_self_nonneg _
        · exact le_rfl
      have e := (sum_eq_zero_iff_of_nonneg nn).mp eq v hv
      simpa [hf] using e
    · intro d hd ne
      rw [mem_range] at hd
      refine sum_eq_zero fun x hx => ?_
      split
      next fx =>
        rcases lt_or_gt_of_ne ne with lt|gt
        · rw [ih d lt (by omega) x hx fx,zero_mul]
        · rw [ih (2*n-d) (by omega) (by omega) x hx fx,mul_zero]
      next => rfl

end

section

lemma across {I : Type} [Fintype I] (B : Finset Vertex) (n : ℕ)
    (F : ℕ → Vertex → I → ℚ) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, ∑ p, F d v p) =
      ∑ p, ∑ d ∈ range (n+1), ∑ v ∈ B, F d v p := by
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun d _ => ?_
  exact sum_comm

lemma expand {I : Type} [Fintype I] (f : Vertex → Bool) (B : Finset Vertex)
    (n : ℕ) (c : I → ℚ) (U : I → ℕ → Vertex → ℚ) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, if f v then
      (∑ p, c p * U p d v) * (∑ q, c q * U q (n-d) v) else 0) =
    ∑ p, ∑ q, (c p * c q) * (∑ d ∈ range (n+1), ∑ v ∈ B,
      if f v then U p d v * U q (n-d) v else 0) := by
  let F (d : ℕ) (v : Vertex) (p q : I) :=
    (c p * c q) * if f v then U p d v * U q (n-d) v else 0
  have E (d : ℕ) (v : Vertex) :
      (if f v then (∑ p, c p * U p d v) * (∑ q, c q * U q (n-d) v) else 0) =
        ∑ p, ∑ q, F d v p q := by
    cases hv : f v
    · simp [F,hv]
    rw [if_pos (Eq.refl true),sum_mul]
    simp only [F,hv,if_true,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [E]
  rw [across B n (fun d v p => ∑ q, F d v p q)]
  refine sum_congr rfl fun p _ => ?_
  rw [across B n (fun d v q => F d v p q)]
  simp only [F,mul_sum]

/-- There are (k+1)(D+1) free coefficients against at most k(L+1)
constraints. The coefficients are shared by all vertices and times. -/
theorem dependence (k D L : ℕ) (S : Finset Vertex) (h : S.card ≤ k)
    (a : (L+1)*k < (D+1)*(k+1)) (W : ℕ → ℕ → Vertex → ℚ) :
    ∃ c : (Fin (k+1) × Fin (D+1)) → ℚ, c ≠ 0 ∧
      ∀ d ≤ L, ∀ v ∈ S, (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0)) = 0 := by
  let A (p : Fin (k+1) × Fin (D+1)) (q : Fin (L+1) × ↥S) : ℚ :=
    if (p.2 : ℕ) ≤ q.1 then W ((q.1 : ℕ)-(p.2 : ℕ)) p.1 q.2 else 0
  let T : ((Fin (k+1) × Fin (D+1)) → ℚ) →ₗ[ℚ] ((Fin (L+1) × ↥S) → ℚ) :=
    { toFun := fun c q => ∑ p, c p * A p q
      map_add' := by
        intro c b
        funext q
        simp [add_mul,sum_add_distrib]
      map_smul' := by
        intro a c
        funext q
        simp [mul_sum,mul_assoc] }
  have ne : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    rw [mul_comm (k+1)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) a
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨c,hne,?_⟩
  intro d hd v hv
  exact congrFun (LinearMap.mem_ker.mp hc) (⟨d,by omega⟩,⟨v,hv⟩)

end

section

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀ hm

/-- All the shifted quadratic measurements can be evaluated directly
from the binomial moments of the original closed walks. -/
lemma energy {k D : ℕ} (c : (Fin (k+1) × Fin (D+1)) → ℚ) (n : ℕ) (B : Finset Vertex)
    (hb : ∀ u : Vertex, u.1+u.2 ≤ n → u ∈ B) :
    (∑ d ∈ range (n+1), ∑ v ∈ B, if f v then
      (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0)) *
      (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ n-d then W (n-d-p.2) p.1 v else 0)) else 0) =
    ∑ p : Fin (k+1) × Fin (D+1), ∑ q : Fin (k+1) × Fin (D+1), (c p * c q) *
      (if (p.2 : ℕ) + (q.2 : ℕ) ≤ n then V (n-p.2-q.2) ((p.1 : ℕ)+q.1+1) (0,0) else 0) := by
  let U (p : Fin (k+1) × Fin (D+1)) (d : ℕ) (v : Vertex) :=
    (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0)
  rw [expand f B n c U]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  dsimp only [U]
  rw [translate f B n p.2 q.2 (fun d => W d p.1) (fun d => W d q.1)]
  rw [gram hz hs h₀ hm (n-p.2-q.2) (p.1 : ℕ) (q.1 : ℕ) B
    (fun u hu => hb u (by omega))]

end

variable {g : Vertex → Bool} {Y Z : ℕ → ℕ → Vertex → ℚ}
  (gz : ∀ i v, Z 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (gs : ∀ n i v, Z (n+1) i v = ((neighbors v).map (Y n i)).sum)
  (g₀ : ∀ n v, Y n 0 v = Z n 0 v)
  (gm : ∀ n i v, Y n (i+1) v = Z n (i+1) v + if g v then Z n i v else 0)

section
include hz hs h₀ hm gz gs g₀ gm

/-- A common homogeneous relation on the red vertices propagates
between two colorings with equal moments. -/
theorem transfer {k D : ℕ} (c : (Fin (k+1) × Fin (D+1)) → ℚ) (L : ℕ)
    (B : Finset Vertex) (hb : ∀ u : Vertex, u.1+u.2 ≤ 2*L → u ∈ B)
    (obs : ∀ n ≤ L, ∀ i ≤ 2*k+1, V (2*n) i (0,0) = Y (2*n) i (0,0))
    (hf : ∀ d ≤ L, ∀ v ∈ B, f v = true → (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0)) = 0) :
    ∀ d ≤ L, ∀ v ∈ B, g v = true → (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then Z (d-p.2) p.1 v else 0)) = 0 := by
  let F (d : ℕ) (v : Vertex) := (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0))
  let G (d : ℕ) (v : Vertex) := (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then Z (d-p.2) p.1 v else 0))
  have same (t i : ℕ) (ht : t ≤ 2*L) (hi : i ≤ 2*k+1) :
      V t i (0,0) = Y t i (0,0) := by
    by_cases h : t%2=0
    · have he := obs (t/2) (by omega) i hi
      rwa [show 2*(t/2)=t by omega] at he
    · exact (outside hz hs h₀ hm t i (0,0) (Or.inr h)).2.trans
        (outside gz gs g₀ gm t i (0,0) (Or.inr h)).2.symm
  apply visible g B G L
  intro n hn
  have sub : ∀ u : Vertex, u.1+u.2 ≤ 2*n → u ∈ B := fun u h => hb u (by omega)
  have he := hidden f B F L hf n hn
  unfold F at he
  unfold G
  rw [energy hz hs h₀ hm c _ B sub] at he
  rw [energy gz gs g₀ gm c _ B sub]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [same (2*n-p.2-q.2) ((p.1 : ℕ)+q.1+1) (by omega) (by omega)]

end

end

section

lemma predecessor {u v : Vertex} (h : u < v) :
    ∃ w : Vertex, u ≤ w ∧ w ∈ neighbors v ∧ w.1+w.2+1 = v.1+v.2 := by
  obtain ⟨i,j⟩ := u
  obtain ⟨x,y⟩ := v
  obtain ⟨⟨a,b⟩,hne⟩ := lt_iff_le_not_ge.mp h
  change i ≤ x at a
  change j ≤ y at b
  by_cases hi : i < x
  · have hx : x ≠ 0 := by omega
    exact ⟨(x-1,y),⟨by dsimp; omega,b⟩,by simp [neighbors,hx],by dsimp; omega⟩
  have hj : j < y := lt_of_le_of_ne b (fun e => hne ⟨le_of_not_gt hi,e.ge⟩)
  have hy : y ≠ 0 := by omega
  exact ⟨(x,y-1),⟨a,by dsimp;omega⟩,by simp [neighbors,hy],by dsimp;omega⟩

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀ hm

/-- A monotone extension preserves all chosen earlier visits. -/
lemma grow {u v : Vertex} (i : ℕ) (h : u < v) :
    V (u.1+u.2) i u ≤ W (v.1+v.2) i v := by
  generalize he : v.1+v.2 = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    obtain ⟨w,hw,hn,hsum⟩ := predecessor h
    have H := up_one hz hs h₀ hm (n:=w.1+w.2) (i:=i) hn
    rw [hsum,he] at H
    rcases hw.eq_or_lt with rfl|hlt
    · exact H
    exact (ih (w.1+w.2) (by omega) hlt rfl).trans ((lower hz hs h₀ hm _ _ _).trans H)

lemma geodesic (v : Vertex) : 0 < W (v.1+v.2) 0 v := by
  have hc : 0 < W 0 0 (0,0) := by simp [hz]
  rcases (show ((0,0) : Vertex) ≤ v from ⟨Nat.zero_le _,Nat.zero_le _⟩).eq_or_lt with h|h
  · rw [← h]
    exact hc
  · have he := grow hz hs h₀ hm 0 h
    rw [h₀] at he
    exact hc.trans_le he

/-- Any geodesic with a selected visit has an earlier red site. -/
lemma drop_mark {n i : ℕ} {u : Vertex} (e : u.1+u.2 = n)
    (hu : W n (i+1) u ≠ 0) :
    ∃ v : Vertex, v.1+v.2 < n ∧ f v = true ∧ W (v.1+v.2) i v ≠ 0 := by
  induction n generalizing u with
  | zero => simp [hz] at hu
  | succ n ih =>
    rw [hs,← List.sum_toFinset _ (once _)] at hu
    obtain ⟨v,hv,hn⟩ := exists_ne_zero_of_sum_ne_zero hu
    have h := near (List.mem_toFinset.mp hv)
    have hle : v.1+v.2 ≤ n := le_of_not_gt fun h' =>
      hn (outside hz hs h₀ hm n (i+1) v (Or.inl h')).2
    have ev : v.1+v.2 = n := by omega
    by_cases hw : W n (i+1) v = 0
    · rw [hm,hw,zero_add] at hn
      split at hn
      next h' => exact ⟨v,by omega,h',by rw [ev];exact hn⟩
      next => contradiction
    · obtain ⟨z,hz',hf,hne⟩ := ih ev hw
      exact ⟨z,by omega,hf,hne⟩

lemma earlier {i j : ℕ} {u : Vertex}
    (hu : W (u.1+u.2) j u ≠ 0) (hij : i < j) :
    ∃ v : Vertex, v.1+v.2 < u.1+u.2 ∧ f v = true ∧ W (v.1+v.2) i v ≠ 0 := by
  induction j generalizing u with
  | zero => omega
  | succ j ih =>
    obtain ⟨v,hlt,hf,hv⟩ := drop_mark hz hs h₀ hm rfl hu
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|h
    · exact ⟨v,hlt,hf,hv⟩
    obtain ⟨w,hlt',hg,hw⟩ := ih hv h
    exact ⟨w,hlt'.trans hlt,hg,hw⟩

end

end

section

lemma lex_first {k D : ℕ} (c : (Fin (k+1) × Fin (D+1)) → ℚ) (hc : c ≠ 0) :
    ∃ p, c p ≠ 0 ∧ ∀ q, c q ≠ 0 → p.2 < q.2 ∨ p.2=q.2 ∧ p.1 ≤ q.1 := by
  let S := univ.filter (fun p => c p ≠ 0)
  have he : S.Nonempty := by
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hc
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image S Prod.snd he
  let T := S.filter fun q => p.2 = q.2
  obtain ⟨r,hr,hrmin⟩ := exists_min_image T Prod.fst ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hr',er⟩ := mem_filter.mp hr
  refine ⟨r,(mem_filter.mp hr').2,?_⟩
  intro q hq
  have e : q ∈ S := mem_filter.mpr ⟨mem_univ _,hq⟩
  rw [← er]
  rcases (hmin q e).lt_or_eq with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,hrmin q (mem_filter.mpr ⟨e,h⟩)⟩

lemma long_chain {f : Vertex → Bool} (h : {v | f v = true}.Infinite) :
    ∃ x : ℕ → Vertex, StrictMono x ∧ ∀ i, f (x i) = true := by
  let a := h.natEmbedding _
  let b (i : ℕ) : Vertex := (a i).val
  have inj : Function.Injective b := Subtype.val_injective.comp a.injective
  obtain ⟨t,ht⟩ := WellQuasiOrderedLE.wqo.exists_monotone_subseq b
  refine ⟨fun i => b (t i),?_,fun i => (a (t i)).property⟩
  intro i j hij
  exact lt_of_le_of_ne (ht i j hij.le) (fun e => hij.ne (t.injective (inj e)))

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)
  (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)

section
include hz hs h₀ hm

/-- Each new red point on a chain allows one more chosen red visit
strictly before the endpoint of a shortest walk. -/
lemma along_chain (x : ℕ → Vertex) (hx : StrictMono x) (k : ℕ)
    (red : ∀ i ≤ k, f (x i) = true) :
    0 < W ((x k).1+(x k).2) k (x k) := by
  induction k with
  | zero => exact geodesic hz hs h₀ hm _
  | succ k ih =>
    have h := ih (fun i hi => red i (by omega))
    exact (h.trans_le (next_mark hz hs h₀ hm _ _ _ (red k (by omega)))).trans_le
      (grow hz hs h₀ hm (k+1) (hx (Nat.lt_succ_self k)))

lemma level (x : ℕ → Vertex) (hx : StrictMono x) {k R : ℕ}
    (red : ∀ i ≤ k, f (x i) = true) (hr : (x k).1+(x k).2 ≤ R)
    {i : ℕ} (hi : i ≤ k) :
    ∃ v : Vertex, v.1+v.2 ≤ R ∧ f v = true ∧ W (v.1+v.2) i v ≠ 0 ∧
      ∀ j > i, W (v.1+v.2) j v = 0 := by
  classical
  have hg := along_chain hz hs h₀ hm x hx i (fun t ht => red t (by omega))
  obtain ⟨a,b⟩ := hx.monotone hi
  have ex : ∃ n : ℕ, ∃ v : Vertex, v.1+v.2=n ∧ f v = true ∧ W n i v ≠ 0 :=
    ⟨_,x i,rfl,red i hi,hg.ne'⟩
  obtain ⟨v,hv,hf,hne⟩ := Nat.find_spec ex
  have le : Nat.find ex ≤ (x i).1+(x i).2 := Nat.find_min' ex ⟨x i,rfl,red i hi,hg.ne'⟩
  refine ⟨v,by omega,hf,by rwa [hv],?_⟩
  intro j hj
  by_contra h
  obtain ⟨w,hw,fw,ne⟩ := earlier hz hs h₀ hm h hj
  exact Nat.find_min ex (show w.1+w.2 < Nat.find ex by omega) ⟨w,rfl,fw,ne⟩

/-- Isolate the first nonzero vector coefficient in the time direction,
then the first nonzero index in the binomial moment direction. -/
theorem independent {k D R : ℕ} (x : ℕ → Vertex) (hx : StrictMono x)
    (red : ∀ i ≤ k, f (x i) = true) (hr : (x k).1+(x k).2 ≤ R)
    (c : (Fin (k+1) × Fin (D+1)) → ℚ) (hc : c ≠ 0) :
    ∃ d ≤ D+R, ∃ v : Vertex, v.1+v.2 ≤ R ∧ f v = true ∧
      (∑ p : Fin (k+1) × Fin (D+1), c p * (if (p.2 : ℕ) ≤ d then W (d-p.2) p.1 v else 0)) ≠ 0 := by
  obtain ⟨p,hp,first⟩ := lex_first c hc
  obtain ⟨v,hv,hf,hw,late⟩ := level hz hs h₀ hm x hx red hr (i:=p.1) (by omega)
  let d := (p.2 : ℕ) + (v.1+v.2)
  refine ⟨d,by unfold d;omega,v,hv,hf,?_⟩
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [if_pos (show (p.2 : ℕ) ≤ d by unfold d; omega),
      show d-p.2=v.1+v.2 by unfold d;omega]
    exact mul_ne_zero hp hw
  · intro q _ hne
    by_cases hq : c q = 0
    · simp [hq]
    rcases first q hq with h|⟨he,h⟩
    · split
      · rw [(outside hz hs h₀ hm (d-q.2) q.1 v (Or.inl (by unfold d;omega))).1,mul_zero]
      · exact mul_zero _
    have lt : (p.1 : ℕ) < q.1 := by
      exact lt_of_le_of_ne h (fun e => hne (Prod.ext (Fin.ext e.symm) he.symm))
    rw [← he,if_pos (show (p.2 : ℕ) ≤ d by unfold d; omega),
      show d-p.2=v.1+v.2 by unfold d;omega,late q.1 lt,mul_zero]

end

end

section

/-- A coloring with k occupied sites is distinguishable from any
coloring with an increasing (k+1)-point chain inside radius R. It
suffices to know binomial moments through order 2k+1 of observations
of length at most 2(k+1)R. Outside the radius the second support may
be arbitrary, including infinite. -/
theorem distinguish (f g : Vertex → Bool) {k R : ℕ} (S : Finset Vertex)
    (hs : S.card ≤ k) (hf : ∀ v, f v = true → v ∈ S)
    (x : ℕ → Vertex) (hx : StrictMono x) (hg : ∀ i ≤ k, g (x i) = true)
    (hr : (x k).1+(x k).2 ≤ R) :
    ∃ n ≤ (k+1)*R, ∃ i ≤ 2*k+1,
      ((walkSums f (2*n) (0,0)).map (fun s => (s.choose i : ℚ))).sum ≠
      ((walkSums g (2*n) (0,0)).map (fun s => (s.choose i : ℚ))).sum := by
  by_contra! h
  obtain ⟨V,W,ho,hz,hstep,h₀,hm⟩ := counts f
  obtain ⟨Y,Z,go,gz,gstep,g₀,gm⟩ := counts g
  let L := (k+1)*R
  let D := k*R
  have he : L = D+R := by unfold L D;ring
  have lt : (L+1)*k < (D+1)*(k+1) := by
    have e : (D+1)*(k+1) = (L+1)*k+1 := by unfold L D;ring
    omega
  obtain ⟨c,hc,rel⟩ := dependence k D L S hs lt W
  let B : Finset Vertex := Iic (2*L,2*L)
  have eql : ∀ n ≤ L, ∀ i ≤ 2*k+1, V (2*n) i (0,0) = Y (2*n) i (0,0) := by
    intro n hn i hi
    rw [ho,go]
    exact h n hn i hi
  have t := transfer hz hstep h₀ hm gz gstep g₀ gm c L B (fun _ => inside) eql
    (fun d hd v _ hv => rel d hd v (hf v hv))
  obtain ⟨d,hd,v,hv,gv,ne⟩ := independent gz gstep g₀ gm x hx hg hr c hc
  exact ne (t d (by omega) v (inside (by omega)) gv)

theorem finite_of_same (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (hf : {v | f v = true}.Finite) : {v | g v = true}.Finite := by
  by_contra inf
  obtain ⟨x,hx,hg⟩ := long_chain inf
  let S := hf.toFinset
  have mem : ∀ v, f v = true → v ∈ S :=
    fun v hv => (Set.Finite.mem_toFinset hf).mpr hv
  obtain ⟨n,_,i,_,ne⟩ := distinguish f g S le_rfl mem x hx (fun i _ => hg i) le_rfl
  rw [obs n] at ne
  exact ne rfl

theorem finite_iff (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    {v | f v = true}.Finite ↔ {v | g v = true}.Finite :=
  ⟨finite_of_same f g obs,finite_of_same g f fun n => (obs n).symm⟩

end

section

lemma reading_bound (f : Vertex → Bool) (n i : ℕ) (u : Vertex)
    (hi : i ∈ walkSums f n u) : i ≤ n+1 := by
  induction n generalizing i u with
  | zero =>
    by_cases h : u = (0,0)
    · simp [walkSums,h] at hi
      rw [hi]
      cases f (0,0) <;> decide
    simp [walkSums,h] at hi
  | succ n ih =>
    rw [walkSums,Multiset.mem_map] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    obtain ⟨v,_,hv⟩ := Multiset.mem_bind.mp hs
    have := ih s v hv
    cases f u <;> simp <;> omega

lemma switch (f : Vertex → Bool) (n : ℕ) (u : Vertex) :
    walkSums (fun v => !(f v)) n u = (walkSums f n u).map (fun i => n+1-i) := by
  induction n generalizing u with
  | zero =>
    by_cases h : u = (0,0)
    · subst u;cases hf : f (0,0) <;> simp [walkSums,hf]
    simp [walkSums,h]
  | succ n ih =>
    rw [walkSums,walkSums,Multiset.map_map]
    have e : walkSums (fun v => !(f v)) n =
        fun v => (walkSums f n v).map (fun i => n+1-i) := funext ih
    rw [e,← Multiset.map_bind,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    obtain ⟨v,_,hv⟩ := Multiset.mem_bind.mp hi
    have := reading_bound f n i v hv
    simp only [Function.comp_def]
    cases f u <;> simp <;> omega

lemma switch_observations (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    ∀ n : ℕ, walkSums (fun v => !(f v)) (2*n) (0,0) =
      walkSums (fun v => !(g v)) (2*n) (0,0) := by
  intro n
  rw [switch,switch,obs n]

theorem finite_zero_iff (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    {v | f v = false}.Finite ↔ {v | g v = false}.Finite := by
  simpa only [Bool.not_eq_true'] using
    finite_iff _ _ (switch_observations f g obs)

end

lemma cap (f g : Vertex → Bool) (S : Finset Vertex)
    (hs : ∀ v, f v = true ↔ v ∈ S)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (x : ℕ → Vertex) (hx : StrictMono x) : ∃ i ≤ S.card, g (x i) = false := by
  by_contra! h
  have hh : ∀ i ≤ S.card, g (x i) = true := by
    intro i hi
    simpa using h i hi
  obtain ⟨n,_,i,_,ne⟩ :=
    distinguish f g S le_rfl (fun v => (hs v).mp) x hx hh le_rfl
  rw [obs n] at ne
  exact ne rfl

lemma antichain (g : Vertex → Bool)
    (h : ∀ x : ℕ → Vertex, StrictMono x → ∃ i ≤ 1, g (x i) = false)
    (u v : Vertex) (hu : g u = true) (hv : g v = true) (le : u ≤ v) : u = v := by
  by_contra ne
  let x : ℕ → Vertex
    | 0 => u
    | n+1 => (v.1+n,v.2)
  have hi : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact lt_of_le_of_ne le ne
    | succ n =>
      exact Prod.mk_lt_mk_of_lt_of_le (Nat.lt_succ_self (v.1+n)) (le_refl v.2)
  obtain ⟨i,hi,hg⟩ := h x hi
  interval_cases i
  · exact Bool.noConfusion (hu.symm.trans hg)
  · exact Bool.noConfusion (hv.symm.trans hg)

lemma ordered (one : H1) (many : H2) (f g : Vertex → Bool)
    (S T : Finset Vertex) (hs : ∀ v, f v = true ↔ v ∈ S)
    (ht : ∀ v, g v = true ↔ v ∈ T) (le : S.card ≤ T.card)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)) := by
  have h := cap f g S hs obs
  by_cases z : S.card = 0
  · left
    rw [z] at h
    funext v
    obtain ⟨i,hi,hg⟩ := h (fun n => (v.1+n,v.2))
      (fun a b lt => Prod.mk_lt_mk_of_lt_of_le (Nat.add_lt_add_left lt v.1) le_rfl)
    rw [Nat.eq_zero_of_le_zero hi] at hg
    have e : f v = false := by
      have nn : f v ≠ true := fun hv => by
        simpa [card_eq_zero.mp z] using (hs v).mp hv
      simpa using nn
    exact e.trans hg.symm
  by_cases s : S.card = 1
  · rw [s] at h
    obtain ⟨p,hp⟩ := card_eq_one.mp s
    exact one f g p (by simpa only [hp,mem_singleton] using hs)
      (T.finite_toSet.subset fun v hv => (ht v).mp hv) (antichain g h) obs
  refine many f g S T hs ht (by omega) le ?_ obs
  intro x hx
  obtain ⟨i,hi,hg⟩ := h x hx
  exact ⟨i,hi,fun m => Bool.noConfusion (((ht _).mpr m).symm.trans hg)⟩

lemma finite_case (one : H1) (many : H2) (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (hf : {v | f v = true}.Finite) :
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)) := by
  have hg := finite_of_same f g obs hf
  have hs : ∀ v, f v = true ↔ v ∈ hf.toFinset :=
    fun _ => (Set.Finite.mem_toFinset hf).symm
  have ht : ∀ v, g v = true ↔ v ∈ hg.toFinset :=
    fun _ => (Set.Finite.mem_toFinset hg).symm
  rcases le_total hf.toFinset.card hg.toFinset.card with h|h
  · exact ordered one many f g _ _ hs ht h obs
  rcases ordered one many g f _ _ ht hs h (fun n => (obs n).symm) with e|e
  · exact Or.inl e.symm
  exact Or.inr fun v => (e (v.2,v.1)).symm

lemma combine (one : H1) (many : H2) (both : H3) (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)) := by
  by_cases ht : {v | f v = true}.Finite
  · exact finite_case one many f g obs ht
  by_cases hz : {v | f v = false}.Finite
  · have hf : {v | (!(f v)) = true}.Finite := by simpa only [Bool.not_eq_true'] using hz
    rcases finite_case one many _ _ (switch_observations f g obs) hf with h|h
    · left
      funext v
      simpa using congrFun h v
    right
    intro v
    simpa using h v
  refine both f g ?_ ?_ obs
  · rintro (_|_)
    · exact hz
    exact ht
  rintro (_|_)
  · exact fun h => hz ((finite_zero_iff f g obs).mpr h)
  exact fun h => ht ((finite_iff f g obs).mpr h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_462058.main := by
  exact combine

end OMA.R_mo_462058_R2
