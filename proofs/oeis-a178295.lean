import OMAStatements.S_oeis_a178295

-- Credit: @treybeathard-jpg
-- Credit: @ahrazzle
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A178295
-- Source: https://github.com/Foundation-0/math0/pull/1

/- Prior ordered-column proof adapted from Foundation-0/math0 (Apache-2.0).
   Here we separate just the first coordinate. A constant coordinate leaves
   a lower-dimensional copy. A nonconstant coordinate determines a parameter
   on the line, so all other coordinates are independent affine images. -/

namespace OMA.GridCount
open Finset
variable {m k n : ℕ}

private abbrev Col (m k : ℕ) := Fin k → Fin m
private abbrev Pts (m k n : ℕ) := Fin n → Col m k

private def injCols (m k : ℕ) : Finset (Col m k) :=
  univ.filter fun u => ∀ i j, u i = u j → i = j

private def options (a b : Fin k) (u : Col m k) : Finset (Col m k) :=
  univ.filter fun v => ∀ i, ((v i : ℤ) - (v a : ℤ)) * ((u b : ℤ) - (u a : ℤ)) =
    ((u i : ℤ) - (u a : ℤ)) * ((v b : ℤ) - (v a : ℤ))

private def affine (r : Fin k → ℝ) (u : Col m k) : Prop :=
  ∃ p v : ℝ, ∀ i, (u i : ℝ) = r i * v + p

private def good (G : Pts m k n) : Prop :=
  Function.Injective (fun i j => G j i) ∧ ∃ r, ∀ j, affine r (G j)

private lemma options_iff (a b : Fin k) (ab : a ≠ b) {u : Col m k}
    (hu : Function.Injective u) (v : Col m k) :
    v ∈ options a b u ↔ affine (fun i => (u i : ℝ)) v := by
  rw [options, mem_filter, and_iff_right (mem_univ _)]
  have hd : (u b : ℝ) - u a ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast show (u b).val ≠ (u a).val from fun h => ab.symm (hu (Fin.ext h)))
  constructor
  · intro h
    let t := ((v b : ℝ) - v a) / ((u b : ℝ) - u a)
    refine ⟨(v a : ℝ) - u a * t, t, fun i => ?_⟩
    have e : ((v i : ℝ) - v a) * ((u b : ℝ) - u a) =
        ((u i : ℝ) - u a) * ((v b : ℝ) - v a) := by exact_mod_cast h i
    unfold t
    field_simp
    linarith
  · rintro ⟨p,t,h⟩ i
    have e : ((v i : ℝ) - v a) * ((u b : ℝ) - u a) =
        ((u i : ℝ) - u a) * ((v b : ℝ) - v a) := by
      rw [h i, h a, h b]; ring
    exact_mod_cast e

private lemma good_cons (a b : Fin k) (ab : a ≠ b) (u : Col m k) (G : Pts m k n) :
    good (Fin.cons u G : Pts m k (n+1)) ↔
    if ∀ i, u i = u a then good G else Function.Injective u ∧ ∀ j, G j ∈ options a b u := by
  split
  next hu =>
    constructor
    · rintro ⟨hi,r,hr⟩
      refine ⟨fun i j e => hi (funext ?_), r, fun j => by simpa using hr j.succ⟩
      intro z
      cases z using Fin.cases with
      | zero => simpa using (hu i).trans (hu j).symm
      | succ l => simpa using congrFun e l
    · rintro ⟨hi,r,hr⟩
      refine ⟨fun i j e => hi (funext fun l => by simpa using congrFun e l.succ),r,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨(u a : ℝ),0,fun i => by simp [hu i]⟩
      | succ l => simpa using hr l
  next hu =>
    constructor
    · rintro ⟨hi,r,hr⟩
      obtain ⟨p,t,h⟩ : affine r u := by simpa using hr 0
      have ht : t ≠ 0 := by
        intro e
        apply hu
        intro i
        have hv : (u i : ℝ) = u a := by rw [h i, h a, e]; ring
        exact Fin.ext (by exact_mod_cast hv)
      have hinj : Function.Injective u := by
        intro i j he
        have hr' : r i = r j := mul_right_cancel₀ ht
          (add_right_cancel (by rw [← h i, ← h j, he]))
        apply hi
        funext z
        obtain ⟨v,w,e⟩ := hr z
        have hv : ((Fin.cons u G : Pts m k (n+1)) z i : ℝ) = (Fin.cons u G : Pts m k (n+1)) z j :=
          by rw [e i, e j, hr']
        exact Fin.ext (by exact_mod_cast hv)
      refine ⟨hinj, fun j => (options_iff a b ab hinj _).mpr ?_⟩
      obtain ⟨v,w,e⟩ : affine r (G j) := by simpa using hr j.succ
      refine ⟨v-p*(w/t), w/t, fun i => ?_⟩
      simp only [e i,h i]
      field_simp
      ring
    · rintro ⟨hi,h⟩
      refine ⟨fun i j e => hi (by simpa using congrFun e 0), fun i => (u i : ℝ), ?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨0,1,fun i => by simp⟩
      | succ l => simpa using (options_iff a b ab hi _).mp (h l)

private lemma option_card (a b : Fin k) (ab : a ≠ b) {u v : Col m k}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (he : univ.image u = univ.image v) : (options a b u).card = (options a b v).card := by
  have hx (i : Fin k) : ∃ j, u j = v i := by
    have ht : v i ∈ univ.image u := he.symm ▸ mem_image_of_mem v (mem_univ i)
    obtain ⟨j,_,e⟩ := mem_image.mp ht
    exact ⟨j,e⟩
  choose g hg using hx
  have hi : Function.Injective g := fun i j h => hv (by rw [← hg, ← hg, h])
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  have heq (i : Fin k) : u (e i) = v i := hg i
  refine card_bij' (fun w _ => w ∘ e) (fun w _ => w ∘ e.symm) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨p,t,h⟩ := (options_iff a b ab hu w).mp hw
    exact (options_iff a b ab hv _).mpr ⟨p,t,fun i => by simpa [heq] using h (e i)⟩
  · intro w hw
    obtain ⟨p,t,h⟩ := (options_iff a b ab hv w).mp hw
    exact (options_iff a b ab hu _).mpr ⟨p,t,fun i => by simpa [← heq] using h (e.symm i)⟩
  · intros; ext; simp
  · intros; ext; simp

set_option maxRecDepth 12000 in
private lemma five_options (u : Col 5 4) (hu : u ∈ injCols 5 4) :
    (options 0 1 u).card = if 0 ∈ univ.image u ∧ 4 ∈ univ.image u then 7 else 9 := by
  have hi : Function.Injective u := fun _ _ => (mem_filter.mp hu).2 _ _
  have hc : (univ.image u).card = 4 := by rw [card_image_of_injective _ hi]; simp
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image u).card < (univ : Finset (Fin 5)).card by simp [hc])
  have sub : univ.image u = univ.erase j :=
    eq_of_subset_of_card_le (fun i h => mem_erase.mpr ⟨by rintro rfl; exact hj h, mem_univ _⟩)
      (by simp [hc])
  have he : univ.image u = univ.image j.succAbove := by
    rw [sub]
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i h
      obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨Fin.succAbove_ne j y, mem_univ _⟩
    · rw [card_image_of_injective _ Fin.succAbove_right_injective]; simp
  have ht : ∀ j : Fin 5, (options 0 1 j.succAbove).card =
      if 0 ∈ univ.image j.succAbove ∧ 4 ∈ univ.image j.succAbove then 7 else 9 := by
    intro t
    fin_cases t <;> decide +kernel
  rw [option_card 0 1 (by decide) hi (Fin.succAbove_right_injective (p:=j)) he, he, ht]

set_option maxRecDepth 12000 in
private lemma sum_five (n : ℕ) :
    (∑ u ∈ injCols 5 4, (options 0 1 u).card ^ n) = 72 * 7^n + 48 * 9^n := by
  let p := fun u : Col 5 4 => 0 ∈ univ.image u ∧ 4 ∈ univ.image u
  have he (u : Col 5 4) (hu : u ∈ injCols 5 4) :
      (options 0 1 u).card ^ n = if p u then 7^n else 9^n := by
    rw [five_options u hu]
    unfold p
    split <;> simp
  rw [sum_congr rfl he, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have h7 : ((injCols 5 4).filter p).card = 72 := by decide +kernel
  have h9 : ((injCols 5 4).filter fun u => ¬p u).card = 48 := by decide +kernel
  rw [h7,h9]

open scoped Classical

private noncomputable def E (m k n : ℕ) : Finset (Pts m k n) :=
  univ.filter good

private lemma memE (G : Pts m k n) : G ∈ E m k n ↔ good G := by simp [E]

private lemma recurrence (m n : ℕ) (a b : Fin k) (ab : a ≠ b) :
    (E m k (n+1)).card = m * (E m k n).card +
      ∑ u ∈ injCols m k, (options a b u).card ^ n := by
  let C : Finset (Col m k) := univ.filter fun u => ∀ i, u i = u a
  have hC : C.card = m := by
    have he : C = univ.image (fun t : Fin m => fun _ : Fin k => t) := by
      ext u
      simp only [C, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨u a,funext fun i => (h i).symm⟩, by rintro ⟨t,rfl⟩; simp⟩
    rw [he, card_image_of_injective _ (fun _ _ h => congrFun h a)]
    simp
  let head := fun G : Pts m k (n+1) => G 0
  have he (u : Col m k) : ((E m k (n+1)).filter fun G => head G = u).card =
      (if u ∈ C then (E m k n).card else 0) +
      (if u ∈ injCols m k then (options a b u).card ^ n else 0) := by
    let I := Fintype.piFinset (fun _ : Fin n => options a b u)
    let T := if u ∈ C then E m k n else if u ∈ injCols m k then I else ∅
    have ht (G : Pts m k n) : G ∈ T ↔ good (Fin.cons u G : Pts m k (n+1)) := by
      rw [good_cons a b ab]
      have hc : u ∈ C ↔ ∀ i, u i = u a := by simp [C]
      have hi : u ∈ injCols m k ↔ Function.Injective u := by
        simp [injCols, Function.Injective]
      simp only [T, hc, hi]
      split_ifs <;> simp_all only [memE, I, Fintype.mem_piFinset, notMem_empty, true_and, false_and]
    have he : ((E m k (n+1)).filter fun G => head G = u).card = T.card := by
      symm
      refine card_bij' (fun G _ => Fin.cons u G) (fun G _ => Fin.tail G) ?_ ?_ ?_ ?_
      · intro G h
        exact mem_filter.mpr ⟨(memE _).mpr ((ht G).mp h), rfl⟩
      · intro G h
        obtain ⟨h0, rfl⟩ := mem_filter.mp h
        rw [ht]
        unfold head
        rw [Fin.cons_self_tail]
        exact (memE _).mp h0
      · intro G _
        exact Fin.tail_cons (α := fun _ : Fin (n+1) => Col m k) u G
      · intro G h
        obtain ⟨_, rfl⟩ := mem_filter.mp h
        exact Fin.cons_self_tail _
    rw [he]
    have dis : u ∈ C → u ∉ injCols m k := by
      intro hc hi
      exact ab ((mem_filter.mp hi).2 a b ((mem_filter.mp hc).2 b).symm)
    unfold T
    split_ifs <;> simp [I]
    grind
  rw [card_eq_sum_card_fiberwise (show (↑(E m k (n+1)) : Set _).MapsTo head
    (↑(univ : Finset (Col m k)) : Set _) from fun _ _ => mem_univ _)]
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  simp [hC]

private def display (G : Pts m k n) : Finset (Fin n → Fin m) :=
  univ.image fun i j => G j i

private def realPt (x : Fin n → Fin m) : Fin n → ℝ := fun j => ((x j).val : ℝ)

private lemma mem_good (G : Pts m k n) :
    G ∈ E m k n ↔ Function.Injective (fun i j => G j i) ∧
      Collinear ℝ (realPt '' (display G : Set (Fin n → Fin m))) := by
  rw [memE, good, collinear_iff_exists_forall_eq_smul_vadd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr⟩
    choose p v e using hr
    refine ⟨p,v,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨r i, funext fun j => e j i⟩
  · rintro ⟨p,v,h⟩
    have hr (i : Fin k) : ∃ r : ℝ, realPt (fun j => G j i) = r • v +ᵥ p :=
      h _ ⟨_, mem_image_of_mem _ (mem_univ i), rfl⟩
    choose r e using hr
    exact ⟨r, fun j => ⟨p j,v j, fun i => congrFun (e i) j⟩⟩

private theorem ordered (m k n : ℕ) :
    (E m k n).card = k.factorial *
      {s : Finset (Fin n → Fin m) | s.card = k ∧
        Collinear ℝ (realPt '' (s : Set (Fin n → Fin m)))}.ncard := by
  let C : Finset (Finset (Fin n → Fin m)) := univ.filter fun s =>
    s.card = k ∧ Collinear ℝ (realPt '' (s : Set (Fin n → Fin m)))
  have ht : {s : Finset (Fin n → Fin m) | s.card = k ∧
      Collinear ℝ (realPt '' (s : Set (Fin n → Fin m)))} = (C : Set _) := by ext; simp [C]
  have hm : (E m k n : Set (Pts m k n)).MapsTo (display (m:=m) (k:=k) (n:=n)) (C : Set (Finset (Fin n → Fin m))) := by
    intro G h
    obtain ⟨hi,hc⟩ := (mem_good G).mp h
    exact mem_filter.mpr ⟨mem_univ _, by rw [display, card_image_of_injective _ hi]; simp, hc⟩
  rw [ht, Set.ncard_coe_finset, card_eq_sum_card_fiberwise hm]
  have hf (s) (hs : s ∈ C) :
      ((E m k n).filter fun G => display G = s).card = k.factorial := by
    obtain ⟨hc,hl⟩ := (mem_filter.mp hs).2
    suffices he : ((E m k n).filter fun G => display G = s).card =
        (univ : Finset (Fin k ↪ s)).card by
      rw [he, card_univ, Fintype.card_embedding_eq]
      simp [hc, Nat.descFactorial_self]
    refine card_bij' (fun G h => ⟨fun i => ⟨fun j => G j i,?_⟩, ?_⟩)
      (fun g _ j i => (g i).val j) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · rw [← (mem_filter.mp h).2]
      exact mem_image_of_mem _ (mem_univ i)
    · exact fun i j e => ((mem_good _).mp (mem_filter.mp h).1).1 (congrArg Subtype.val e)
    · intro g _
      have hi : Function.Injective (fun i => (g i).val) := fun _ _ h => g.injective (Subtype.ext h)
      have hg : display (m := m) (n := n) (k := k) (fun j i => (g i).val j) = s := by
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact (g i).property
        · rw [hc,display,card_image_of_injective _ hi]; simp
      rw [mem_filter, mem_good, hg]
      exact ⟨⟨hi,hl⟩,rfl⟩
    · intros; rfl
    · intros; rfl
  rw [sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm]

end OMA.GridCount

open OMA.GridCount OMA.S_oeis_a178295 in
theorem OMA.solution : type_of% @OMA.S_oeis_a178295.main := by
  have eq (n : ℕ) : (E 5 4 n).card = 24 * a n := ordered 5 4 n
  intro n
  induction n with
  | zero =>
    have he : E 5 4 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro G h
      exact (show (0 : Fin 4) ≠ 1 by decide)
        (((memE G).mp h).1 (funext fun i => Fin.elim0 i))
    have h := eq 0
    rw [he, Finset.card_empty] at h
    norm_num
    omega
  | succ n ih =>
    have h := recurrence 5 n (0 : Fin 4) 1 (by decide)
    rw [eq, eq, sum_five] at h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    simp only [pow_succ]
    linarith
