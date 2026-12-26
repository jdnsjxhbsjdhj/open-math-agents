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
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    refine Continuous.add ?_ ih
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

/-! Ordered supporting cuts (second part of #184330). The ambient polytope is the
convex hull of W. For a simplex take W to be its vertices. -/
noncomputable section
namespace OMA.S_mo_298732.Cuts

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine forms, specified by their affine-combination law. -/
structure Form (E : Type*) [AddCommGroup E] [Module ℝ E] where
  val : E → ℝ
  mix : ∀ (x y : E) (a b : ℝ), a + b = 1 →
    val (a • x + b • y) = a * val x + b * val y

instance : CoeFun (Form E) (fun _ => E → ℝ) := ⟨Form.val⟩

def scale (c : ℝ) (p : Form E) : Form E where
  val x := c * p x
  mix x y a b h := by rw [p.mix x y a b h]; ring

def Ordered (D : Set E) (p q : Form E) :=
  (∀ x ∈ D, p x = 0 → q x < 0) ∧ (∀ x ∈ D, q x = 0 → 0 < p x)

private lemma uniform {I : Type*} (s : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, hd, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min d (f i), lt_min hd (h i (by simp)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (he j hj)

private lemma above {I : Type*} (s : Finset I) (f : I → ℝ) (l : ℝ)
    (h : ∀ i ∈ s, l < f i) : ∃ t, l < t ∧ ∀ i ∈ s, t < f i := by
  obtain ⟨d, hd, he⟩ := uniform s (fun i => f i - l)
    (fun i hi => sub_pos.mpr (h i hi))
  exact ⟨l + d/2, by linarith, fun i hi => by linarith [he i hi]⟩

omit [AddCommGroup E] [Module ℝ E] in
private lemma between (s u : Finset E) (f : E → ℝ)
    (hu : ∀ y ∈ u, 0 < f y)
    (h : ∀ x ∈ s, ∀ y ∈ u, f x < f y) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ s, f x < t) ∧ ∀ y ∈ u, t < f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht, he⟩ := above u f 0 hu
    exact ⟨t, ht, by simp, he⟩
  | @insert i s _ ih =>
    obtain ⟨t, ht, hl, hr⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨v, hv, hw⟩ := above u f (f i) (h i (by simp))
    refine ⟨max t v, ht.trans_le (le_max_left _ _), ?_, fun y hy => max_lt (hr y hy) (hw y hy)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv.trans_le (le_max_right _ _)
    · exact (hl x hx).trans_le (le_max_left _ _)

variable (W : Finset E)
def hull (S : Finset E) := convexHull ℝ (S : Set E)

private lemma cross {p q : Form E} (o : Ordered (hull W) p q)
    {x y : E} (hx : x ∈ hull W) (hy : y ∈ hull W)
    (a : q x < 0) (b : 0 < q y) :
    0 < q y * p x - q x * p y := by
  have d : 0 < q y - q x := by linarith
  let u := q y / (q y - q x)
  let v := -q x / (q y - q x)
  have e : u + v = 1 := by
    dsimp [u,v]
    rw [← add_div, ← sub_eq_add_neg, div_self d.ne']
  have hz : u • x + v • y ∈ hull W :=
    convex_convexHull ℝ (W : Set E) hx hy
      (div_nonneg b.le d.le) (div_nonneg (neg_nonneg.mpr a.le) d.le) e
  have z := o.2 _ hz (by rw [q.mix x y u v e]; dsimp [u,v]; ring)
  rw [p.mix x y u v e] at z
  have eq : u * p x + v * p y = (q y * p x - q x * p y) / (q y - q x) := by
    dsimp [u,v]; ring
  rw [eq] at z
  exact (div_pos_iff_of_pos_right d).mp z

theorem separate {p q : Form E} (o : Ordered (hull W) p q)
    {z : E} (hz : z ∈ hull W) (hp : p z = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ W, t * q x < p x := by
  classical
  have mem : ∀ x ∈ W, x ∈ hull W := fun _ h => subset_convexHull ℝ _ h
  let L := W.filter (fun x => q x < 0)
  let U := W.filter (fun x => 0 < q x)
  have hu : ∀ y ∈ U, 0 < p y / q y := by
    intro y hy
    obtain ⟨h,b⟩ := Finset.mem_filter.mp hy
    have a := o.1 z hz hp
    have c := cross W o hz (mem y h) a b
    rw [hp, mul_zero, zero_sub] at c
    exact div_pos (pos_of_mul_pos_right (by rw [neg_mul]; exact c : 0 < -q z * p y)
      (neg_nonneg.mpr a.le)) b
  have hl : ∀ x ∈ L, ∀ y ∈ U, p x / q x < p y / q y := by
    intro x hx y hy
    obtain ⟨h,a⟩ := Finset.mem_filter.mp hx
    obtain ⟨g,b⟩ := Finset.mem_filter.mp hy
    rw [div_lt_iff_of_neg a, div_mul_eq_mul_div, div_lt_iff₀ b]
    linarith [cross W o (mem x h) (mem y g) a b]
  obtain ⟨t,ht,h1,h2⟩ := between L U (fun x => p x / q x) hu hl
  refine ⟨t,ht,?_⟩
  intro x hx
  rcases lt_trichotomy (q x) 0 with a | a | a
  · exact (div_lt_iff_of_neg a).mp (h1 x (Finset.mem_filter.mpr ⟨hx,a⟩))
  · rw [a,mul_zero]; exact o.2 x (mem x hx) a
  · exact (lt_div_iff₀ a).mp (h2 x (Finset.mem_filter.mpr ⟨hx,a⟩))

/-- A tuple is indexed by the first k naturals. Entries beyond k are ignored. -/
theorem normalize (k : ℕ) (p : ℕ → Form E)
    (zero : ∀ i < k, ∃ x ∈ hull W, p i x = 0)
    (ord : ∀ i, i+1 < k → Ordered (hull W) (p i) (p (i+1))) :
    ∃ c : ℕ → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, i+1 < k → ∀ x ∈ W, 1 ≤ c i * p i x - c (i+1) * p (i+1) x := by
  classical
  have step : ∀ i : ℕ, ∃ t : ℝ, 0 < t ∧
      (i+1 < k → ∀ x ∈ W, t * p (i+1) x < p i x) := by
    intro i
    by_cases hi : i+1 < k
    · obtain ⟨x,hx,e⟩ := zero i (by omega)
      obtain ⟨t,ht,h⟩ := separate W (ord i hi) hx e
      exact ⟨t,ht,fun _ => h⟩
    · exact ⟨1,one_pos,fun h => (hi h).elim⟩
  choose t ht he using step
  let a : ℕ → ℝ := Nat.rec 1 (fun i r => r * t i)
  have ha : ∀ i, 0 < a i := by
    intro i
    induction i with
    | zero => exact one_pos
    | succ i ih => exact mul_pos ih (ht i)
  let s := Finset.range (k-1) ×ˢ W
  let gap := fun z : ℕ × E => a z.1 * p z.1 z.2 - a (z.1+1) * p (z.1+1) z.2
  have hg : ∀ z ∈ s, 0 < gap z := by
    rintro ⟨i,x⟩ h
    obtain ⟨hi,hx⟩ := Finset.mem_product.mp h
    have hi' := Finset.mem_range.mp hi
    change 0 < a i * p i x - a i * t i * p (i+1) x
    rw [mul_assoc (a i) (t i)]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (he i (by omega) x hx) (ha i))
  obtain ⟨d,hd,h⟩ := uniform s gap hg
  refine ⟨fun i => a i / d, fun i => div_pos (ha i) hd, ?_⟩
  intro i hi x hx
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, le_div_iff₀ hd, one_mul]
  exact h (i,x) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),hx⟩)

theorem gap_iff (p q : Form E) :
    (∀ x ∈ W, 1 ≤ p x - q x) ↔ ∀ x ∈ hull W, 1 ≤ p x - q x := by
  refine ⟨fun h => ?_, fun h x hx => h x (subset_convexHull ℝ _ hx)⟩
  suffices hull W ⊆ {x | 1 ≤ p x - q x} from fun _ hx => this hx
  apply convexHull_min (fun x hx => h x hx)
  intro x hx y hy a b ha hb hab
  change 1 ≤ p x - q x at hx
  change 1 ≤ p y - q y at hy
  change 1 ≤ p _ - q _
  rw [p.mix x y a b hab,q.mix x y a b hab]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem support_iff (p : Form E) :
    (∀ x ∈ W, p x ≤ 0) ↔ ∀ x ∈ hull W, p x ≤ 0 := by
  refine ⟨fun h => ?_, fun h x hx => h x (subset_convexHull ℝ _ hx)⟩
  suffices hull W ⊆ {x | p x ≤ 0} from fun _ hx => this hx
  apply convexHull_min (fun x hx => h x hx)
  intro x hx y hy a b ha hb hab
  change p (a • x + b • y) ≤ 0
  rw [p.mix x y a b hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy)

variable (k : ℕ) (A : ℕ → Finset E) (x : ℕ → E)

def Geometric :=
  ∃ p : ℕ → Form E,
    (∀ i < k, p i (x i) = 0 ∧ (∀ y ∈ hull (A i), p i y ≤ 0) ∧
      ∃ y ∈ hull W, p i y ≠ 0) ∧
    ∀ i, i+1 < k → Ordered (hull W) (p i) (p (i+1))

def Test (p : ℕ → Form E) :=
  (∀ i < k, p i (x i) = 0 ∧ ∀ y ∈ A i, p i y ≤ 0) ∧
  ∀ i, i+1 < k → ∀ y ∈ W, 1 ≤ p i y - p (i+1) y

theorem vertex_witness (p : Form E) :
    (∃ y ∈ hull W, p y ≠ 0) ↔ ∃ y ∈ W, p y ≠ 0 := by
  constructor
  · rintro ⟨y,hy,hn⟩
    by_contra h
    have z : ∀ v ∈ W, p v = 0 := fun v hv => by
      by_contra he
      exact h ⟨v,hv,he⟩
    have a := (support_iff W p).mp (fun v hv => (z v hv).le) y hy
    have b := (support_iff W (scale (-1) p)).mp (fun v hv => by
      change -1 * p v ≤ 0
      rw [z v hv,mul_zero]) y hy
    change -1 * p y ≤ 0 at b
    exact hn (by linarith)
  · rintro ⟨v,hv,he⟩
    exact ⟨v,subset_convexHull ℝ _ hv,he⟩

theorem criterion (mem : ∀ i < k, x i ∈ hull W) :
    Geometric W k A x ↔
      ∃ p, Test W k A x p ∧ (k = 1 → ∃ y ∈ W, p 0 y ≠ 0) := by
  constructor
  · rintro ⟨p,h,o⟩
    obtain ⟨c,hc,g⟩ := normalize W k p
      (fun i hi => ⟨x i,mem i hi,(h i hi).1⟩) o
    refine ⟨fun i => scale (c i) (p i), ⟨?_,g⟩,?_⟩
    · intro i hi
      obtain ⟨e,s,_⟩ := h i hi
      exact ⟨by change c i * p i (x i) = 0; rw [e,mul_zero],
        fun y hy => mul_nonpos_of_nonneg_of_nonpos (hc i).le
          ((support_iff _ _).mpr s y hy)⟩
    · intro hk
      obtain ⟨y,hy,hn⟩ := (h 0 (by omega)).2.2
      apply (vertex_witness W _).mp
      exact ⟨y,hy,mul_ne_zero (hc 0).ne' hn⟩
  · rintro ⟨p,⟨h,g⟩,one⟩
    have o : ∀ i, i+1 < k → Ordered (hull W) (p i) (p (i+1)) := by
      intro i hi
      have hh := (gap_iff W _ _).mp (g i hi)
      constructor <;> intro y hy e <;> linarith [hh y hy]
    refine ⟨p,?_,o⟩
    intro i hi
    refine ⟨(h i hi).1,(support_iff _ _).mp (h i hi).2,?_⟩
    cases i with
    | zero =>
      by_cases hk : k = 1
      · exact (vertex_witness W _).mpr (one hk)
      · have h1 : 1 < k := by omega
        exact ⟨x 1,mem 1 h1,((o 0 h1).2 _ (mem 1 h1) (h 1 h1).1).ne'⟩
    | succ i =>
      have h0 : i < k := by omega
      exact ⟨x i,mem i h0,((o i hi).1 _ (mem i h0) (h i h0).1).ne⟩

theorem linear_test (mem : ∀ i < k, x i ∈ hull W) (hk : k ≠ 1) :
    Geometric W k A x ↔ ∃ p, Test W k A x p := by
  rw [criterion W k A x mem]
  simp [hk]

theorem all_pairs {p : ℕ → Form E} (h : Test W k A x p)
    {i j : ℕ} (ij : i < j) (jk : j < k) (y : E) (hy : y ∈ hull W) :
    p j y < p i y := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := (gap_iff W _ _).mp (h.2 j jk) y hy
    have step : p (j+1) y < p j y := by linarith
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ij) with rfl | lt
    · exact step
    · exact step.trans (ih lt (by omega))

theorem disjoint_cuts {p : ℕ → Form E} (h : Test W k A x p)
    {i j : ℕ} (ij : i < j) (jk : j < k) (y : E) (hy : y ∈ hull W)
    (hi : p i y = 0) : p j y ≠ 0 :=
  ((all_pairs W k A x h ij jk y hy).trans_eq hi).ne

namespace Example
def f (z : ℝ) := max 0 (z - 3/4)

theorem plateau : Continuous f ∧ f 0 < f 1 ∧
    (∀ z ∈ Set.Icc (1/4 : ℝ) (1/2), f z ≤ f (1/4)) ∧
    (∀ z ∈ Set.Icc (1/2 : ℝ) (3/4), f z ≤ f (3/4)) := by
  refine ⟨continuous_const.max (continuous_id.sub continuous_const), ?_, ?_, ?_⟩
  · norm_num [f, max_def]
  · intro z hz
    exact max_le (le_max_left _ _) ((show z - 3/4 ≤ 0 by linarith [hz.2]).trans (le_max_left _ _))
  · intro z hz
    exact max_le (le_max_left _ _) ((sub_nonpos.mpr hz.2).trans (le_max_left _ _))

theorem segments (u v a b : ℝ) (ha : 0 < a) (hb : 0 < b) (e : a+b=1) :
    (f u = f v → f (a*u+b*v) = f u) ∧
    (f u < f v → f (a*u+b*v) < f v) := by
  have hu : u - 3/4 ≤ f u := le_max_right _ _
  have hv : v - 3/4 ≤ f v := le_max_right _ _
  have h0 : 0 ≤ f u := le_max_left _ _
  have h : a*u+b*v-3/4 ≤ a*f u+b*f v := by
    linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hv hb.le]
  constructor
  · intro he
    rw [← he, ← add_mul, e, one_mul] at h
    refine le_antisymm (max_le h0 h) ?_
    by_cases hz : f u ≤ 0
    · exact hz.trans (le_max_left _ _)
    have eu : f u = u - 3/4 := max_eq_right (by
      by_contra hn
      exact hz (max_le le_rfl (by linarith)))
    have ev : f v = v - 3/4 := max_eq_right (by
      by_contra hn
      exact hz (he.le.trans (max_le le_rfl (by linarith))))
    apply le_trans _ (le_max_right _ _)
    linarith [congrArg (fun z => a*z) eu, congrArg (fun z => b*z) ev,
      congrArg (fun z => b*z) he, congrArg (fun z => z*f u) e]
  · intro he
    apply max_lt (h0.trans_lt he)
    linarith [mul_lt_mul_of_pos_left he ha, congrArg (fun z => z*f v) e]

def Supports (p : Form ℝ) (z l r : ℝ) :=
  p z = 0 ∧ ∀ y ∈ Set.Icc l r, p y ≤ 0

theorem one : ∃ p : Form ℝ, Supports p (1/4) (1/4) (1/2) ∧ p 0 ≠ 0 := by
  let p : Form ℝ := ⟨fun z => 1/4-z, by
    intro u v a b h
    simp only [smul_eq_mul]
    linarith⟩
  exact ⟨p,⟨sub_self _,fun _ hy => sub_nonpos.mpr hy.1⟩,by norm_num [p]⟩

theorem no_pair (p q : Form ℝ) (hp : Supports p (1/4) (1/4) (1/2))
    (hq : Supports q (3/4) (1/2) (3/4)) :
    ¬ Ordered (Set.Icc 0 1) p q ∧ ¬ Ordered (Set.Icc 0 1) q p := by
  have mid (r : Form ℝ) : r (1/2) = 1/2*r (1/4)+1/2*r (3/4) := by
    have h := r.mix (1/4) (3/4) (1/2) (1/2) (by norm_num)
    rw [show (1/2 : ℝ) • (1/4 : ℝ) + (1/2 : ℝ) • (3/4 : ℝ) = 1/2 by
      norm_num [smul_eq_mul]] at h
    exact h
  constructor
  · intro h
    linarith [mid p,hp.1,hp.2 (1/2) (by norm_num),h.2 _ (by norm_num) hq.1]
  · intro h
    linarith [mid q,hq.1,hq.2 (1/2) (by norm_num),h.2 _ (by norm_num) hp.1]
end Example
end OMA.S_mo_298732.Cuts

end
