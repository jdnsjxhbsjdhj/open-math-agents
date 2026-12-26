import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1

/-! Almost regular induced subgraphs via maximal power density and degree pruning. -/
open SimpleGraph Finset
open scoped Classical

namespace Regularize147
open OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1

variable {V : Type} (G : SimpleGraph V)

noncomputable def deg (s : Finset V) (x : V) : ℝ :=
  ∑ y ∈ s, if G.Adj x y then (1 : ℝ) else 0

noncomputable def count (s t : Finset V) := ∑ x ∈ s, deg G t x

lemma posD (s : Finset V) (x : V) : 0 ≤ deg G s x := by
  unfold deg
  positivity

lemma monoD {s t : Finset V} (h : s ⊆ t) (x : V) : deg G s x ≤ deg G t x := by
  exact sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

lemma monoC {s t u : Finset V} (h : s ⊆ u) (k : t ⊆ u) :
    count G s t ≤ count G u u :=
  (sum_le_sum (fun x _ => monoD G k x)).trans
    (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => posD G u x))

lemma sym (s t : Finset V) : count G s t = count G t s := by
  unfold count deg
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [adj_comm (v := x)]

lemma loss {s t : Finset V} (h : t ⊆ s) :
    count G s s ≤ count G (s \ t) (s \ t) + 2 * count G t s := by
  have split (u : Finset V) : count G (s \ t) u + count G t u = count G s u :=
    sum_sdiff h
  have le : count G t (s \ t) ≤ count G t s :=
    sum_le_sum fun x _ => monoD G sdiff_subset x
  linarith [split s, split (s \ t), sym G s (s \ t)]

lemma degree (s : Finset V) (x : ↥s) :
    ((G.induce (s : Set V)).degree x : ℝ) = deg G s x := by
  rw [degree_eq_sum_if_adj, deg, ← sum_attach s]
  apply sum_congr rfl
  intro y _
  simp

lemma edges (s : Finset V) :
    count G s s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  refine Eq.trans ?_ (handshake (G.induce (s : Set V)))
  rw [count, ← sum_attach s]
  exact sum_congr rfl fun x _ => (degree G s x).symm

lemma batches (f : V → ℝ) (m : ℕ) (hm : 0 < m) (b : ℝ) (hb : 0 ≤ b)
    (small : ∀ t : Finset V, t.card ≤ m → ∑ x ∈ t, f x ≤ m * b)
    (s : Finset V) : ∑ x ∈ s, f x ≤ (s.card + (m : ℝ)) * b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.card ≤ m
    · exact (small s h).trans (mul_le_mul_of_nonneg_right (by simp) hb)
    obtain ⟨t, ht, he⟩ := exists_subset_card_eq (le_of_not_ge h)
    have hc := card_sdiff_add_card_eq_card ht
    have lt : s \ t ⊂ s := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨x, hx⟩ := card_pos.mp (he.symm ▸ hm : 0 < t.card)
      exact ⟨x, ht hx, fun hh => (mem_sdiff.mp hh).2 hx⟩)
    have eq : ((s \ t).card : ℝ) + m = s.card := by exact_mod_cast (he ▸ hc : (s \ t).card + m = s.card)
    rw [← sum_sdiff ht, add_mul]
    have hi := ih _ lt
    rw [eq] at hi
    exact add_le_add hi (small t he.le)


lemma discard (a δ D d : ℝ) (ha : 0 < a) (hD : 0 < D) (hd : 0 < d)
    (s : Finset V) (_eq : count G s s = s.card * d)
    (scale : D * (δ * s.card) ^ a = d / 16)
    (bound : ∀ u : Finset V, count G u u ≤ D * (u.card : ℝ) ^ (a + 1))
    (t : Finset V) (ht : t ⊆ s) (tiny : 2 * (t.card : ℝ) ≤ δ * s.card) :
    count G t s ≤ s.card * d / 4 := by
  rcases t.eq_empty_or_nonempty with rfl | h
  · simp only [count, sum_empty]; positivity
  have small (v : Finset V) (hv : v.card ≤ t.card) :
      ∑ x ∈ v, deg G t x ≤ t.card * (d / 8) := by
    let u := v ∪ t
    have hu : (u.card : ℝ) ≤ 2 * t.card := by
      have := card_union_le v t
      exact_mod_cast (show u.card ≤ 2 * t.card by unfold u; omega)
    have hp : 0 < (u.card : ℝ) := by
      exact_mod_cast card_pos.mpr (h.mono subset_union_right)
    have he := bound u
    rw [Real.rpow_add hp, Real.rpow_one, ← mul_assoc] at he
    have hh : D * (u.card : ℝ) ^ a ≤ d / 16 := scale ▸
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le (hu.trans tiny) ha.le) hD.le
    calc
      _ ≤ count G u u := monoC G subset_union_left subset_union_right
      _ ≤ _ := he
      _ ≤ d / 16 * (2 * t.card) := mul_le_mul hh hu hp.le (by positivity)
      _ = _ := by ring
  rw [sym]
  have hs : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card ht
  exact (batches _ _ (card_pos.mpr h) _ (by positivity) small s).trans
    (by nlinarith)


lemma prune (s : Finset V) (d : ℝ) (_hd : 0 < d)
    (hs : 0 < count G s s - s.card * (d / 4)) :
    ∃ u ⊆ s, u.Nonempty ∧ (∀ x ∈ u, d / 8 ≤ deg G u x) ∧
      u.card * (d / 4) ≤ count G u u := by
  obtain ⟨u, hu, mx⟩ := exists_max_image s.powerset
    (fun v => count G v v - v.card * (d / 4)) ⟨s, mem_powerset.mpr (Subset.refl _)⟩
  have h := hs.trans_le (mx s (by simp))
  have sub := mem_powerset.mp hu
  refine ⟨u, sub, ?_, ?_, by linarith⟩
  · by_contra! e
    simp [e, count] at h
  intro x hx
  have ht : ({x} : Finset V) ⊆ u := singleton_subset_iff.mpr hx
  have l := loss G ht
  have m := mx (u \ {x}) (mem_powerset.mpr (sdiff_subset.trans sub))
  have eq : ((u \ {x}).card : ℝ) + 1 = u.card := by
    exact_mod_cast (by simpa using card_sdiff_add_card_eq_card ht :
      (u \ {x}).card + 1 = u.card)
  simp only [show count G {x} u = deg G u x by simp [count]] at l
  rw [← eq] at m
  linarith


lemma dense [Fintype V] (a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A)
    (h : A * (Fintype.card V : ℝ) ^ (a + 1) < G.edgeFinset.card) :
    ∃ (s : Finset V) (D : ℝ), 0 < (s.card : ℝ) ∧ A ≤ D ∧
      count G s s = D * (s.card : ℝ) ^ (a + 1) ∧
      ∀ u : Finset V, count G u u ≤ D * (u.card : ℝ) ^ (a + 1) := by
  let f (u : Finset V) := count G u u / (u.card : ℝ) ^ (a + 1)
  obtain ⟨s, _, mx⟩ := exists_max_image univ f univ_nonempty
  have eq : count G univ univ = 2 * G.edgeFinset.card := by
    refine Eq.trans ?_ (handshake G)
    exact sum_congr rfl fun x _ => (degree_eq_sum_if_adj G x).symm
  have hp : 0 < (Fintype.card V : ℝ) := by
    by_contra! hz
    have hz' : (univ : Finset V) = ∅ :=
      card_eq_zero.mp (by rw [card_univ]; exact_mod_cast le_antisymm hz (by positivity))
    rw [hz'] at eq
    simp only [count, sum_empty] at eq
    have : 0 ≤ A * (Fintype.card V : ℝ) ^ (a + 1) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have lower : A ≤ f s := by
    apply le_trans _ (mx univ (mem_univ _))
    unfold f
    rw [eq, card_univ, le_div_iff₀ (by positivity)]
    linarith
  have hs : 0 < (s.card : ℝ) := by
    by_contra! hz
    have : s = ∅ := card_eq_zero.mp (by exact_mod_cast le_antisymm hz (by positivity))
    simp [this, f, count] at lower
    linarith
  refine ⟨s, f s, hs, lower, (div_mul_cancel₀ _ (by positivity)).symm, ?_⟩
  intro u
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp [count, Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
  have : 0 < u.card := card_pos.mpr hu
  exact (div_le_iff₀ (by positivity)).mp (mx u (mem_univ _))

end Regularize147
open Regularize147


theorem OMA.solution :
    OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1.H1 := by
  intro a ha _
  let δ := ((1 : ℝ) / 16) ^ a⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨16 / δ, 1 / 8, (le_div_iff₀ hp).2 (by linarith), by norm_num, ?_⟩
  intro A hA V inst G hb h
  obtain ⟨s, D, hs, hD, eq, bound⟩ := Regularize147.dense G a A ha hA h
  have hDp : 0 < D := by linarith
  let d := D * (s.card : ℝ) ^ a
  have hd : 0 < d := by unfold d; positivity
  rw [Real.rpow_add hs, Real.rpow_one] at eq
  have e : count G s s = s.card * d := by rw [eq]; unfold d; ring
  let t := s.filter fun x => 2 * d / δ ≤ deg G s x
  have ht : t ⊆ s := filter_subset _ _
  have tiny : 2 * (t.card : ℝ) ≤ δ * s.card := by
    have l := sum_le_sum (s := t) (f := fun _ => 2 * d / δ)
      (g := deg G s) (fun x hx => (mem_filter.mp hx).2)
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hp] at l
    have r : count G t s ≤ s.card * d := (monoC G ht (Subset.refl _)).trans e.le
    change _ ≤ count G t s * δ at l
    apply le_of_mul_le_mul_right _ hd
    linarith [mul_le_mul_of_nonneg_right r hp.le]
  have scale : D * (δ * s.card) ^ a = d / 16 := by
    rw [Real.mul_rpow hp.le hs.le]
    unfold δ d
    rw [Real.rpow_inv_rpow (by norm_num) ha.ne']
    ring
  have l := discard G a δ D d ha hDp hd s e scale bound t ht tiny
  have hc : ((s \ t).card : ℝ) ≤ s.card := by exact_mod_cast card_le_card sdiff_subset
  obtain ⟨u, hu, hn, low, many⟩ := prune G (s \ t) d hd (by
    linarith [loss G ht, mul_le_mul_of_nonneg_right hc hd.le, mul_pos hs hd])
  let emb : G.induce (u : Set V) ↪g G := Embedding.induce _
  refine ⟨↥u, inferInstance, hn.to_subtype, G.induce (u : Set V),
    emb.isContained, Colorable.of_hom emb.toHom hb, ?_, ?_⟩
  · intro x y
    erw [Regularize147.degree G u x, Regularize147.degree G u y]
    have hx := mem_sdiff.mp (hu x.property)
    have upper : deg G s x < 2 * d / δ :=
      lt_of_not_ge fun hh => hx.2 (mem_filter.mpr ⟨hx.1, hh⟩)
    calc
      _ ≤ deg G s x := monoD G (hu.trans sdiff_subset) _
      _ ≤ 2 * d / δ := upper.le
      _ = 16 / δ * (d / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (low y y.property) (by positivity)
  · have huc : (u.card : ℝ) ≤ s.card := by
      exact_mod_cast card_le_card (hu.trans sdiff_subset)
    have hu0 : 0 < (u.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    have lower : A * (u.card : ℝ) ^ a ≤ d :=
      mul_le_mul hD (Real.rpow_le_rpow hu0.le huc ha.le) (by positivity) hDp.le
    rw [Fintype.card_coe, Real.rpow_add hu0, Real.rpow_one]
    apply le_trans _ (show count G u u / 2 ≤ ((G.induce (u : Set V)).edgeFinset.card : ℝ) by
      rw [edges]; linarith)
    linarith [mul_le_mul_of_nonneg_right lower hu0.le]

