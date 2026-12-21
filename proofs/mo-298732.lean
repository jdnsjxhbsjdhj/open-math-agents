import OMAStatements.S_mo_298732

open OMA.S_mo_298732

namespace OMA.P_mo_298732

lemma simplex_convex (N : ℕ) : Convex ℝ (probSimplex N) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 at hx
  change (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1 at hy
  constructor
  · intro i
    change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i, (a * x i + b * y i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    linarith

lemma between {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : InClassF f)
    {x y : Fin N → ℝ} (hx : x ∈ probSimplex N) (hy : y ∈ probSimplex N)
    {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (f x = f y ∧ f (a • x + (1-a) • y) = f x) ∨
    (f x < f (a • x + (1-a) • y) ∧ f (a • x + (1-a) • y) < f y) ∨
    (f y < f (a • x + (1-a) • y) ∧ f (a • x + (1-a) • y) < f x) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · right
    left
    have hh := hf.2.2.1 y hy x hx h (1-a) (by linarith) (by linarith)
    rw [show 1 - (1-a) = a by ring, add_comm] at hh
    exact hh
  · exact Or.inl ⟨h, hf.2.1 x hx y hy h a ha hb⟩
  · exact Or.inr (Or.inr (hf.2.2.1 x hx y hy h a ha hb))

lemma levels {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : InClassF f) (t : ℝ) :
    Convex ℝ {x ∈ probSimplex N | t ≤ f x} ∧
    Convex ℝ {x ∈ probSimplex N | f x ≤ t} := by
  constructor <;> rw [convex_iff_forall_pos] <;> intro x hx y hy a b ha hb hab
  all_goals
    have hmem := simplex_convex N hx.1 hy.1 (le_of_lt ha) (le_of_lt hb) hab
    have e : b = 1-a := by linarith
    refine ⟨hmem, ?_⟩
    rw [e]
    have h := between hf hx.1 hy.1 ha (by linarith : a < 1)
    have h1 := hx.2
    have h2 := hy.2
    rcases h with ⟨_, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

def aff {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, c i * x i) + d

lemma aff_combo {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (x y : Fin N → ℝ)
    (a b : ℝ) (hab : a+b=1) :
    aff c d (a • x + b • y) = a * aff c d x + b * aff c d y := by
  unfold aff
  change (∑ i, c i * (a * x i + b * y i)) + d =
    a * ((∑ i, c i * x i) + d) + b * ((∑ i, c i * y i) + d)
  have hs : (∑ i, c i * (a * x i + b * y i)) =
      ∑ i, (a * (c i * x i) + b * (c i * y i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination -d * hab

lemma aff_class {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (hc : ∃ i, c i ≠ 0) :
    InClassF (aff c d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aff
    fun_prop
  · intro x hx y hy h a ha hb
    rw [aff_combo c d x y a (1-a) (by ring), h]
    ring
  · intro x hx y hy h a ha hb
    rw [aff_combo c d x y a (1-a) (by ring)]
    have h1 := mul_pos ha (sub_pos.mpr h)
    have h2 := mul_pos (sub_pos.mpr hb) (sub_pos.mpr h)
    constructor <;> nlinarith
  · obtain ⟨i, hi⟩ := hc
    let e : Fin N → ℝ := fun j => if j = i then 1 else 0
    have he : e ∈ probSimplex N := by
      constructor
      · intro j
        dsimp [e]
        split <;> norm_num
      · change (∑ j, e j) ≤ 1
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj
          simp [e, hj]
        · simp
    refine ⟨e, he, 0, ?_, ?_⟩
    · constructor <;> simp
    · unfold aff
      have hs : (∑ j, c j * e j) = c i := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj
          simp [e, hj]
        · simp
      simp [hs, hi]

lemma choose_aff {N : ℕ} {x y : Fin N → ℝ} (hxy : x ≠ y) :
    ∃ c : Fin N → ℝ, (∃ i, c i ≠ 0) ∧ aff c 0 y < aff c 0 x := by
  classical
  have h : ∃ i, x i ≠ y i := by
    by_contra hn
    push Not at hn
    exact hxy (funext hn)
  obtain ⟨i, hi⟩ := h
  let c : Fin N → ℝ := fun j => if j = i then x i - y i else 0
  have hval (z : Fin N → ℝ) : aff c 0 z = (x i - y i) * z i := by
    unfold aff
    rw [add_zero, Finset.sum_eq_single i]
    · simp [c]
    · intro j _ hj
      simp [c, hj]
    · simp
  refine ⟨c, ⟨i, ?_⟩, ?_⟩
  · simpa [c] using sub_ne_zero.mpr hi
  · rw [hval, hval]
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    nlinarith

end OMA.P_mo_298732

open OMA.P_mo_298732

theorem OMA.solution : type_of% @OMA.S_mo_298732.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N f hf t
    exact levels hf t
  · intro N c d hc
    exact aff_class c d hc
  · intro N f hf A hA x u v hu hv a ha hb hx hm
    have h1 := hm u hu
    have h2 := hm v hv
    have h := between hf (hA hu) (hA hv) ha hb
    rw [← hx] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith
  · intro N x y hx hy hxy
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      exact (not_lt_of_ge (le_of_lt (h2.2 x h1.1 hxy))) (h1.2 y h2.1 hxy.symm)
    · obtain ⟨c, hc, hlt⟩ := choose_aff hxy
      refine ⟨aff c 0, aff_class c 0 hc, left_mem_segment ℝ x y, ?_⟩
      intro z hz hne
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hb' : 0 < b := by
        by_contra h
        have e : b = 0 := by linarith
        have e' : a = 1 := by linarith
        exact hne (by simp [e, e'])
      rw [aff_combo c 0 x y a b hab]
      have hpos := mul_pos hb' (sub_pos.mpr hlt)
      have he : a = 1-b := by linarith
      rw [he]
      nlinarith

namespace OMA.S_mo_298732.Faces

variable {N : ℕ} {I : Type*} {f : (Fin N → ℝ) → ℝ}

private noncomputable def vertex (i : Option (Fin N)) (j : Fin N) : ℝ :=
  if i = some j then 1 else 0

private theorem vert_mem (i : Option (Fin N)) : vertex i ∈ probSimplex N := by
  cases i <;> simp [probSimplex, vertex]
  intro j
  split <;> norm_num

private theorem vert_mass (S : Finset (Option (Fin N))) (i : Option (Fin N)) :
    mass S (vertex i) = if i ∈ S then 1 else 0 := by
  have hw (j : Option (Fin N)) : weight (vertex i) j = if i = j then 1 else 0 := by
    cases i <;> cases j <;> simp [weight, vertex]
  simp [mass, hw]

private theorem total (x : Fin N → ℝ) : ∑ j, weight x j = 1 := by
  simp [Fintype.sum_option, weight]

private theorem nonneg {x : Fin N → ℝ} (hx : x ∈ probSimplex N) (i : Option (Fin N)) :
    0 ≤ weight x i := by
  cases i with
  | none => exact sub_nonneg.mpr hx.2
  | some i => exact hx.1 i

private theorem bound (S : Finset (Option (Fin N))) {x : Fin N → ℝ}
    (hx : x ∈ probSimplex N) : mass S x ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun j _ _ => nonneg hx j)).trans_eq (total x)

private theorem hull {x : Fin N → ℝ} (hx : x ∈ probSimplex N) :
    x ∈ convexHull ℝ (Set.range (vertex (N := N))) := by
  have he : ∑ i, weight x i • vertex i = x := by
    funext j
    simp [Finset.sum_apply, vertex, weight, mul_ite]
  have h := Finset.univ.centerMass_mem_convexHull (fun i _ => nonneg hx i)
    ((total x).symm ▸ zero_lt_one : 0 < ∑ i, weight x i) (fun i _ => Set.mem_range_self (f := vertex) i)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ (total x), he] at h

private theorem affine_mass (S : Finset (Option (Fin N))) (x y : Fin N → ℝ)
    (a b : ℝ) (hab : a+b = 1) :
    mass S (a • x + b • y) = a * mass S x + b * mass S y := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | some i => rfl
  | none =>
    simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linear_combination -hab

private theorem continuous_mass (S : Finset (Option (Fin N))) : Continuous (mass S) := by
  unfold mass
  apply continuous_finsetSum
  intro j _
  cases j <;> simp only [weight] <;> fun_prop

private theorem top_mix (hf : Admissible f) {x y : Fin N → ℝ} (hx : x ∈ probSimplex N)
    (hy : y ∈ probSimplex N) {m a b : ℝ} (hxm : f x ≤ m) (hym : f y ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    f (a • x + b • y) ≤ m ∧ (f (a • x + b • y) = m ↔ f x = m ∧ f y = m) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · have ht := hf.2.2.1 y hy x hx h b hb (by linarith)
    rw [show 1-b = a by linarith, add_comm] at ht
    exact ⟨ht.le.trans hym, iff_of_false (ht.trans_le hym).ne (fun e => h.ne (e.1.trans e.2.symm))⟩
  · rw [show b = 1-a by linarith, hf.2.1 x hx y hy h a ha (by linarith)]
    exact ⟨hxm, by simp [h]⟩
  · have ht := hf.2.2.1 x hx y hy h a ha (by linarith)
    rw [show 1-a = b by linarith] at ht
    exact ⟨ht.le.trans hxm, iff_of_false (ht.trans_le hxm).ne (fun e => h.ne (e.2.trans e.1.symm))⟩

/-- The maximum set is precisely the face spanned by the maximizing vertices. -/
theorem top_face (hf : Admissible f) :
    ∃ S : Finset (Option (Fin N)), S.Nonempty ∧ S ≠ Finset.univ ∧
      ∃ m : ℝ, ∀ x ∈ probSimplex N, f x ≤ m ∧ (f x = m ↔ mass S x = 1) := by
  classical
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image (fun j => f (vertex j))
    ⟨none, Finset.mem_univ _⟩
  let m := f (vertex j)
  let S := Finset.univ.filter (fun i => f (vertex i) = m)
  let D := {x ∈ probSimplex N | f x ≤ m ∧ (f x = m ↔ mass S x = 1)}
  have hv : Set.range vertex ⊆ D := by
    rintro _ ⟨i, rfl⟩
    exact ⟨vert_mem i, hmax _ (Finset.mem_univ i), by simp [vert_mass, S]⟩
  have hc : Convex ℝ D := by
    rintro x ⟨hx, hxm, he⟩ y ⟨hy, hym, he'⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · simp only [zero_add] at hab
      simpa [hab, D] using (show y ∈ D from ⟨hy, hym, he'⟩)
    rcases hb.eq_or_lt with rfl | hb
    · simp only [add_zero] at hab
      simpa [hab, D] using (show x ∈ D from ⟨hx, hxm, he⟩)
    obtain ⟨h1,h2⟩ := top_mix hf hx hy hxm hym ha hb hab
    refine ⟨simplex_convex N hx hy ha.le hb.le hab, h1, ?_⟩
    rw [h2, he, he', affine_mass S x y a b hab]
    have ux := bound S hx
    have uy := bound S hy
    constructor
    · rintro ⟨e,g⟩
      simpa [e,g] using hab
    intro heq
    constructor
    · exact ux.eq_of_not_lt fun h => by
        nlinarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left uy hb.le]
    · exact uy.eq_of_not_lt fun h => by
        nlinarith [mul_lt_mul_of_pos_left h hb, mul_le_mul_of_nonneg_left ux ha.le]
  have hall : ∀ x ∈ probSimplex N, f x ≤ m ∧ (f x = m ↔ mass S x = 1) :=
    fun _ hx => (show _ ∈ D from convexHull_min hv hc (hull hx)).2
  refine ⟨S, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, ?_, m, hall⟩
  intro h
  obtain ⟨x,hx,y,hy,hne⟩ := hf.2.2.2
  rw [h] at hall
  exact hne (((hall x hx).2.mpr (total x)).trans ((hall y hy).2.mpr (total y)).symm)

private theorem plateau (S : Finset (Option (Fin N))) (hS : S.Nonempty)
    (hproper : S ≠ Finset.univ) {s : ℝ} (hs : s < 1) :
    Admissible (fun x => max s (mass S x)) := by
  refine ⟨(continuous_const.max (continuous_mass S)).continuousOn, ?_, ?_, ?_⟩
  · intro x _ y _ he a ha hb
    dsimp only at he ⊢
    rw [affine_mass S x y a (1-a) (by ring)]
    have hb' : 0 < 1-a := sub_pos.mpr hb
    by_cases h : mass S x ≤ s
    · rw [max_eq_left h] at he ⊢
      have h' := (le_max_right s (mass S y)).trans_eq he.symm
      exact max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h ha.le,
        mul_le_mul_of_nonneg_left h' hb'.le])
    have h' : s < mass S x := lt_of_not_ge h
    rw [max_eq_right h'.le] at he
    have heq := he.trans (max_eq_right (lt_of_not_ge (fun hy =>
      h (he.trans_le (max_le le_rfl hy)))).le)
    rw [← heq, show a * mass S x + (1-a) * mass S x = mass S x by ring]
  · intro x _ y _ h a ha hb
    dsimp only at h ⊢
    rw [affine_mass S x y a (1-a) (by ring)]
    apply max_lt ((le_max_left _ _).trans_lt h)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right s (mass S x)) ha.le
    have h₂ := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt h) (sub_pos.mpr hb)
    nlinarith
  · obtain ⟨i,hi⟩ := hS
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
      by_contra! h
      exact hproper (Finset.eq_univ_of_forall h)
    refine ⟨vertex i, vert_mem i, vertex j, vert_mem j, ?_⟩
    dsimp only
    rw [vert_mass, vert_mass, if_pos hi, if_neg hj, max_eq_right hs.le]
    exact (max_lt hs zero_lt_one).ne'

variable {x : I → Fin N → ℝ} {A : I → Set (Fin N → ℝ)}

private theorem threshold (hA : ∀ i, IsCompact (A i)) (hx : ∀ i, x i ∈ A i)
    (hsub : ∀ i, A i ⊆ probSimplex N) (S : Finset (Option (Fin N))) (T : Finset I) :
    ∃ s : ℝ, s < 1 ∧ ∀ i ∈ T, (¬ ∃ y ∈ A i, mass S y = 1) → ∀ y ∈ A i, mass S y ≤ s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨z,hz,hm⟩ := (hA i).exists_isMaxOn ⟨_, hx i⟩ (continuous_mass S).continuousOn
    by_cases hit : ∃ y ∈ A i, mass S y = 1
    · refine ⟨s,hs,?_⟩
      intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hn hit).elim
      exact h j hj hn
    have hz' := (bound S (hsub i hz)).lt_of_ne (fun he => hit ⟨z,hz,he⟩)
    refine ⟨max s (mass S z), max_lt hs hz', ?_⟩
    intro j hj hn y hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hm hy).trans (le_max_right _ _)
    exact (h j hj hn y hy).trans (le_max_left _ _)

/-- Exact simultaneous support criterion. Compact sets suffice; the marks need
not be extreme. The face test involves only subsets of the N+1 vertices. -/
theorem supports_iff (hA : ∀ i, IsCompact (A i)) (hx : ∀ i, x i ∈ A i)
    (hsub : ∀ i, A i ⊆ probSimplex N) (T : Finset I) :
    (∃ f, Admissible f ∧ Supports x A T f) ↔ ∃ S, Passes x A T S := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨S,hS,hp,m,ht⟩ := top_face hf
    refine ⟨S,hS,hp,?_⟩
    rintro i hi ⟨y,hy,he⟩
    have hm := ht (x i) (hsub i (hx i))
    exact hm.2.mp (le_antisymm hm.1 (((ht y (hsub i hy)).2.mpr he).symm.trans_le (h i hi y hy)))
  · rintro ⟨S,hS,hp,h⟩
    obtain ⟨s,hs,ht⟩ := threshold hA hx hsub S T
    refine ⟨_, plateau S hS hp hs, ?_⟩
    intro i hi y hy
    dsimp only
    by_cases hit : ∃ z ∈ A i, mass S z = 1
    · rw [h i hi hit]
      exact max_le_max le_rfl (bound S (hsub i hy))
    exact max_le (le_max_left _ _) ((ht i hi hit y hy).trans (le_max_left _ _))

/-- Face incidence for a polytope reduces to its finite generating set. -/
theorem hit_iff (S : Finset (Option (Fin N))) (V : Set (Fin N → ℝ))
    (hv : V ⊆ probSimplex N) :
    (∃ z ∈ convexHull ℝ V, mass S z = 1) ↔ ∃ z ∈ V, mass S z = 1 := by
  constructor
  · rintro ⟨z,hz,he⟩
    by_contra! hn
    have hc : Convex ℝ {y | mass S y < 1} := by
      intro u hu v hv' a b ha hb hab
      change mass S u < 1 at hu
      change mass S v < 1 at hv'
      change mass S _ < 1
      rw [affine_mass S u v a b hab]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        simpa [hab] using hv'
      nlinarith [mul_lt_mul_of_pos_left hu ha, mul_le_mul_of_nonneg_left hv'.le hb]
    exact (show mass S z < 1 from convexHull_min
      (fun y hy => (bound S (hv hy)).lt_of_ne (hn y hy)) hc hz).ne he
  · rintro ⟨z,hz,he⟩
    exact ⟨z, subset_convexHull ℝ V hz, he⟩

open Classical in
/-- Comparing the two optima at every threshold, with ties counting as successes. -/
theorem count_iff [Fintype I] (hA : ∀ i, IsCompact (A i)) (hx : ∀ i, x i ∈ A i)
    (hsub : ∀ i, A i ⊆ probSimplex N) (k : ℕ) :
    (∃ f, Admissible f ∧ k ≤ (Finset.univ.filter fun i => ∀ y ∈ A i, f y ≤ f (x i)).card) ↔
    ∃ S : Finset (Option (Fin N)), S.Nonempty ∧ S ≠ Finset.univ ∧
      k ≤ (Finset.univ.filter fun i => (∃ y ∈ A i, mass S y = 1) → mass S (x i) = 1).card := by
  constructor
  · rintro ⟨f,hf,hk⟩
    obtain ⟨S,hS,hp,h⟩ := (supports_iff hA hx hsub
      (Finset.univ.filter fun i => ∀ y ∈ A i, f y ≤ f (x i))).mp
      ⟨f,hf,fun _ hi => (Finset.mem_filter.mp hi).2⟩
    exact ⟨S,hS,hp,hk.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩)⟩
  · rintro ⟨S,hS,hp,hk⟩
    obtain ⟨f,hf,h⟩ := (supports_iff hA hx hsub
      (Finset.univ.filter fun i => (∃ y ∈ A i, mass S y = 1) → mass S (x i) = 1)).mpr
      ⟨S,hS,hp,fun _ hi => (Finset.mem_filter.mp hi).2⟩
    exact ⟨f,hf,hk.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩)⟩

end OMA.S_mo_298732.Faces
