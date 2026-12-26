import OMAReductions.R_oeis_a399995_R1
/- Prefix validation adapted from the merged parent reduction by aleksandralekseev78140-star. -/
namespace OMA.R_oeis_a399995_R1_H2_R1
open Finset
theorem collision_bound (I : Finset ℕ) (g : ℕ → ℤ) (t : ℤ) :
    let S := I.image g ∪ I.image (fun i => t-g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    let P := ((I ×ˢ I).filter (fun ij => ij.1 < ij.2 ∧ g ij.1+g ij.2=t)).card
    4*(P:ℤ) + (∑ x ∈ S, (f x-f (t-x))^2) ≤ 2*(∑ x ∈ S,(f x)^2) := by
  dsimp only
  let S := I.image g ∪ I.image (fun i => t-g i)
  let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
  let U := (I ×ˢ I).filter (fun ij => ij.1 < ij.2 ∧ g ij.1+g ij.2=t)
  let O := (I ×ˢ I).filter (fun ij => g ij.1+g ij.2=t)
  change 4*(U.card:ℤ) + _ ≤ _
  have flip (x : ℤ) (h:x∈S) : t-x ∈ S := by
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨i,hi,by ring⟩)
  have sym : (∑ x ∈ S,f (t-x)^2) = ∑ x ∈ S,f x^2 := by
    apply sum_nbij' (fun x : ℤ => t-x) (fun x : ℤ => t-x)
    · exact flip
    · exact flip
    · intro x _; ring
    · intro x _; ring
    · intros; rfl
  have split : Disjoint U (U.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hij hj
    obtain ⟨⟨x,y⟩,hy,e⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp hij).2.1
    have h₂ := (mem_filter.mp hy).2.1
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at e
    omega
  have subs : U ∪ U.image Prod.swap ⊆ O := by
    rintro ⟨i,j⟩ h
    rcases mem_union.mp h with a|a
    · exact mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.2⟩
    · obtain ⟨⟨x,y⟩,hb,e⟩ := mem_image.mp a
      obtain ⟨ei,ej⟩ := Prod.mk.inj e
      subst i; subst j
      have b := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp b.1).2,(mem_product.mp b.1).1⟩,
        by simpa [add_comm] using b.2.2⟩
  have cc := card_le_card subs
  have inj : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := by
    intro x y h
    simpa using congrArg Prod.swap h
  rw [card_union_of_disjoint split,card_image_of_injective _ inj] at cc
  have ff (x : ℤ) : f x = ∑ j ∈ I, (if g j=x then (1:ℤ) else 0) := by
    simp [f]
  have oc : (O.card:ℤ) = ∑ x ∈ S, f x*f (t-x) := by
    calc
      (O.card:ℤ) = ∑ i ∈ I, ∑ j ∈ I, (if g j=t-g i then (1:ℤ) else 0) := by
        rw [←sum_product']
        simp only [Finset.sum_boole]
        congr 1
        apply congrArg Finset.card
        ext ij
        simp only [O,mem_filter,mem_product]
        constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by omega⟩
      _ = ∑ i ∈ I,f (t-g i) := by simp_rw [←ff]
      _ = ∑ x ∈ S,f x*f (t-x) := by
        symm
        simp_rw [ff,Finset.sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        have hgi : g i ∈ S := mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)
        simp [ite_mul, Finset.sum_ite_eq, hgi]
  have ident : (∑ x ∈ S,(f x-f (t-x))^2) =
      (∑ x ∈ S,f x^2) + (∑ x ∈ S,f (t-x)^2) - 2*(∑ x ∈ S,f x*f (t-x)) := by
    rw [←sum_add_distrib,Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intros; ring
  change 4*(U.card:ℤ)+(∑ x ∈ S,(f x-f (t-x))^2) ≤ 2*(∑ x ∈ S,f x^2)
  rw [ident,sym,←oc]
  omega
open OMA.S_oeis_a399995
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem initial {r : ℕ} (hr : r < 128)
    (high : 54 < (lists r).getLast?.getD 0) :
    (lists r).getLast?.getD 0 / 2 + 8 ≤ r/2 := by
  let pairs (l : List ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
    (range l.length ×ˢ range l.length).filter fun p =>
      p.1 < p.2 ∧ l.getD p.1 0 + l.getD p.2 0 = t

  let ways (l : List ℕ) (t : ℕ) := (pairs l t).card

  let col (l : List ℕ) (x t : ℕ) : Finset ℕ :=
    (range l.length).filter fun i => l.getD i 0 + x = t

  have old_get {l : List ℕ} (r : List ℕ) {i : ℕ} (hi : i < l.length) :
      (l ++ r).getD i 0 = l.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have last_get (l : List ℕ) (x : ℕ) :
      (l ++ [x]).getD l.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]

  have mem_pairs {l : List ℕ} {t i j : ℕ} :
      (i,j) ∈ pairs l t ↔ i < j ∧ j < l.length ∧ l.getD i 0 + l.getD j 0 = t := by
    simp only [pairs, mem_filter, mem_product, mem_range]
    omega

  /- Appending a term preserves old pairs and adds precisely one column. -/
  have ways_snoc (l : List ℕ) (x t : ℕ) :
      ways (l ++ [x]) t = ways l t + (col l x t).card := by
    let C := col l x t ×ˢ ({l.length} : Finset ℕ)
    have hc (i j : ℕ) : (i,j) ∈ C ↔ (i < l.length ∧ l.getD i 0 + x = t) ∧ j = l.length := by
      simp [C, col, eq_comm]
    have he : pairs (l ++ [x]) t = pairs l t ∪ C := by
      ext ⟨i,j⟩
      simp only [mem_union, mem_pairs, hc, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hij,hj,hs⟩
        by_cases h : j < l.length
        · exact Or.inl ⟨hij,h,by simpa only [old_get _ (hij.trans h),old_get _ h] using hs⟩
        · have h' : j = l.length := by omega
          subst j
          exact Or.inr ⟨⟨hij,by simpa only [old_get _ hij,last_get] using hs⟩,rfl⟩
      · rintro (⟨hij,hj,hs⟩ | ⟨⟨hi,hs⟩,rfl⟩)
        · exact ⟨hij,by omega,by simpa only [old_get _ (hij.trans hj),old_get _ hj] using hs⟩
        · exact ⟨hi,by omega,by simpa only [old_get _ hi,last_get] using hs⟩
    have hd : Disjoint (pairs l t) C := by
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hp hq
      have := (mem_pairs.mp hp).2.1
      have := ((hc i j).mp hq).2
      omega
    simp only [ways, he, Finset.card_union_of_disjoint hd, C, Finset.card_product,
      Finset.card_singleton, Nat.mul_one]

  let v (i : ℕ) : ℕ := (lists i).getLast?.getD 0

  have len (i : ℕ) : (lists i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [lists, ih]

  have next_v (i : ℕ) : v (i+1) = next (lists i) := by
    simp [v,lists]

  have succ_ways (i : ℕ) : v (i+1) = ways (lists i) (v i) := next_v i

  have col_count (l : List ℕ) (x t : ℕ) :
      (col l x t).card = l.countP (fun d => decide (d+x=t)) := by
    have hr : (List.range l.length).toFinset = range l.length := by ext; simp
    have hl : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp [List.getD_eq_getElem?_getD,h₂]
    have hc := congrArg (List.countP (fun d : ℕ => decide (d+x=t))) hl
    dsimp only [col]
    rw [←hr,List.Nodup.card_eq_countP (List.nodup_range)]
    simpa only [List.countP_map,Function.comp_def] using hc

  /- Pair count in a reversed prefix, executable using only equality and lists. -/
  let fast (t : ℕ) (r : List ℕ) : ℕ :=
    List.rec (motive := fun _ : List ℕ => ℕ) 0
      (fun x s acc => acc + s.countP (fun d => decide (d+x=t))) r

  have fast_correct (t : ℕ) (r : List ℕ) : fast t r = ways r.reverse t := by
    induction r with
    | nil => rfl
    | cons x r ih =>
      change fast t r + _ = ways (x::r).reverse t
      simp only [List.reverse_cons,ways_snoc,col_count,List.countP_reverse,ih]

  /- Validate proposed terms from the recurrence; the input is not assumed correct. -/
  let valid (r xs : List ℕ) : Bool :=
    List.rec (motive := fun _ : List ℕ => List ℕ → Bool) (fun _ => true)
      (fun x _ more p => (x == fast (p.reverse.getLast?.getD 0) p) && more (x::p)) xs r

  have valid_sound (tail r : List ℕ) (i : ℕ) (hr : r.reverse = lists i)
      (h : valid r tail = true) : r.reverse ++ tail = lists (i+tail.length) := by
    induction tail generalizing r i with
    | nil => simp [hr]
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
      have hx' : x = next (lists i) := by
        change (x == fast _ r) = true at hx
        rw [beq_iff_eq,fast_correct,hr] at hx
        exact hx
      have hn : (x::r).reverse = lists (i+1) := by simp [List.reverse_cons,hr,hx',lists]
      have he := ih (x::r) (i+1) hn hs
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.add_right_comm i 1 xs.length,Nat.add_assoc] using he

  let sample : List ℕ := [0,1,2,2,4,3,4,6,6,8,7,6,10,11,6,12,13,10,15,8,14,18,14,20,16,19,13,13,15,17,21,26,18,22,22,24,27,22,26,30,28,37,20,26,36,27,27,29,29,31,30,40,36,35,38,31,33,44,43,37,47,33,46,44,48,46,48,50,51,43,45,38,35,46,55,45,43,49,61,49,63,52,56,59,58,59,61,57,64,63,66,57,66,59,67,68,54,51,65,80,54,54,56,67,83,67,85,66,70,77,67,88,61,70,80,80,82,70,82,73,93,74,91,68,71,86,87]
  have ck : [0] ++ sample = lists 127 :=
    valid_sound sample [0] 0 rfl (by decide +kernel)
  have good : (List.range 128).all (fun i =>
      decide (54 < (([0] ++ sample).getD i 0) →
        (([0] ++ sample).getD i 0)/2+8 ≤ i/2)) = true := by decide +kernel
  have val (i m : ℕ) (h : i ≤ m) : (lists m).getD i 0 = v i := by
    induction m, h using Nat.le_induction with
    | base =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [lists]
        rw [←len i,last_get]
        simpa only [len] using (next_v i).symm
    | succ m hm ih =>
      change (lists m ++ [next (lists m)]).getD i 0 = _
      rw [old_get _ (by rw [len]; omega)]
      exact ih
  have ok := of_decide_eq_true (List.all_eq_true.mp good r (List.mem_range.mpr hr))
  rw [ck,val r 127 (by omega)] at ok
  exact ok high

/-- Prefix frequency concentration before a high record. -/
def H1 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 128 ≤ r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let I := range l.length
    let g := fun i : ℕ => (l.getD i 0 : ℤ)
    let z := (l.getLast?.getD 0 : ℤ)
    let S := I.image g ∪ I.image (fun i => z - g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    2*(∑ x ∈ S,(f x)^2)+64 ≤ 5*(r:ℤ)

/-- Squared frequency mismatch under reflection about half the predecessor. -/
def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 128 ≤ r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let I := range l.length
    let g := fun i : ℕ => (l.getD i 0 : ℤ)
    let z := (l.getLast?.getD 0 : ℤ)
    let S := I.image g ∪ I.image (fun i => z - g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    (r:ℤ) ≤ ∑ x ∈ S,(f x - f (z-x))^2

theorem main : H1 → H2 → OMA.R_oeis_a399995_R1.H2 := by
  intro concentration mismatch r hr recd high
  by_cases small : r < 128
  · exact initial small high
  · have large : 128 ≤ r := by omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let l := lists n
    let I := range l.length
    let g := fun i : ℕ => (l.getD i 0 : ℤ)
    let z := (l.getLast?.getD 0 : ℤ)
    have ec := concentration (n+1) large recd high
    have mm := mismatch (n+1) large recd high
    have bound := collision_bound I g z
    dsimp only at bound
    let P := ((I ×ˢ I).filter (fun ij => ij.1 < ij.2 ∧ g ij.1+g ij.2=z)).card
    have lim : 4*(P:ℤ)+64 ≤ 4*((n+1:ℕ):ℤ) := by
      change 2*(∑ x ∈ I.image g ∪ I.image (fun i => z-g i), (((I.filter (fun i => g i=x)).card : ℤ))^2)+64 ≤ 5*((n+1:ℕ):ℤ) at ec
      change ((n+1:ℕ):ℤ) ≤ ∑ x ∈ I.image g ∪ I.image (fun i => z-g i), ((((I.filter (fun i => g i=x)).card : ℤ))-((I.filter (fun i => g i=z-x)).card : ℤ))^2 at mm
      change 4*(P:ℤ)+_ ≤ _ at bound
      linarith only [bound,ec,mm]
    have pval : P = next l := by
      unfold P next
      congr 1
      ext ij
      simp only [mem_filter,mem_product,I,g,z,←Nat.cast_add,Nat.cast_inj]
    have nv : (lists (n+1)).getLast?.getD 0 = next l := by simp [lists,l]
    change (lists (n+1)).getLast?.getD 0 / 2 + 8 ≤ (n+1)/2
    rw [nv,←pval]
    omega

end OMA.R_oeis_a399995_R1_H2_R1