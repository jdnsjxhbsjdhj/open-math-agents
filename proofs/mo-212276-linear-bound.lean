import OMAStatements.S_mo_212276_linear_bound
import Mathlib

-- Problem: mo-212276-linear-bound
-- Upstream: https://mathoverflow.net/questions/212276-linear-bound
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.LB

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℕ)

/-- degree of `x` in colour `a` -/
def d (x : V) (a : ℕ) : ℕ := (univ.filter fun y => y ≠ x ∧ f x y = a).card

/-- light edges -/
def L (x y : V) : Prop := x ≠ y ∧ d f x (f x y) ≤ 9 ∧ d f y (f y x) ≤ 9

instance (x y : V) : Decidable (L f x y) := by unfold L; infer_instance

lemma L_symm {x y : V} (h : L f x y) : L f y x := ⟨h.1.symm, h.2.2, h.2.1⟩

def N (a : ℕ) (x : V) : Finset V := univ.filter fun y => L f x y ∧ f x y = a

lemma N_card (a : ℕ) (x : V) : (N f a x).card ≤ 9 := by
  rcases (N f a x).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  simp [N] at hy
  exact (card_le_card fun z hz => by simp [N] at hz ⊢; exact ⟨hz.1.1.symm, hz.2⟩).trans
    (hy.2 ▸ hy.1.2.1 : d f x a ≤ 9)

/-- light cherries -/
def S : Finset (Σ _ : V, V × V) :=
  univ.sigma fun v => (univ.filter fun y => L f v y).offDiag

lemma S_card (h4 : ∀ x x' y z : V, [x, y, x', z].Nodup → f x y = f x z → f x' y = f x' z → False)
    (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 3 ≤ 4 * (S f).card + 4 * Fintype.card V ^ 2 := by
  set H := univ.filter fun p : V × V => p.1 ≠ p.2 ∧ 9 < d f p.1 (f p.1 p.2) with hH
  set l : V → ℕ := fun x => (univ.filter fun y => L f x y).card
  have h0 : 9 * H.card ≤ Fintype.card V * Fintype.card V := by
    have h1 : 9 * H.card ≤ (H.sigma fun p =>
        (univ.filter fun y => y ≠ p.1 ∧ f p.1 y = f p.1 p.2).erase p.2).card := by
      rw [card_sigma, mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun p hp =>
        (Nat.le_sub_one_of_lt (mem_filter.1 hp).2.2).trans pred_card_le_card_erase
    refine h1.trans ?_
    rw [← Fintype.card_prod, ← card_univ]
    apply card_le_card_of_injOn (fun q => (q.1.2, q.2)) (fun _ _ => by simp)
    rintro ⟨⟨x, y⟩, z⟩ hq ⟨⟨x', y'⟩, z'⟩ hq' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [hH] at hq hq'
    rcases eq_or_ne x x' with rfl | hx
    · rfl
    exact (h4 x x' y z (by simp; grind) (by grind) (by grind)).elim
  have h1 : 7 * (Fintype.card V * Fintype.card V) ≤ 9 * ∑ x, l x + 9 * Fintype.card V := by
    have h2 : (univ : Finset V).offDiag ⊆
        (univ.filter fun p : V × V => L f p.1 p.2) ∪ (H ∪ H.image Prod.swap) := by
      rintro ⟨x, y⟩ h
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, hH, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      simp at h
      by_cases ha : 9 < d f x (f x y)
      · exact .inr (.inl ⟨h, ha⟩)
      by_cases hb : 9 < d f y (f y x)
      · exact .inr (.inr ⟨y, x, ⟨Ne.symm h, hb⟩, rfl, rfl⟩)
      exact .inl ⟨h, by omega, by omega⟩
    have h3 := card_le_card h2
    grw [card_union_le, card_union_le, card_image_le] at h3
    have : (univ.filter fun p : V × V => L f p.1 p.2).card = ∑ x, l x := by
      simp only [l, card_filter]; rw [Fintype.sum_prod_type]
    rw [offDiag_card, card_univ] at h3
    omega
  have h2 : (S f).card + ∑ x, l x = ∑ x, l x ^ 2 := by
    rw [S, card_sigma, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by
      rw [offDiag_card, sq]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have h3 : (∑ x, l x) ^ 2 ≤ Fintype.card V * ∑ x, l x ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := l)
  have h5 : ∑ x, l x ≤ Fintype.card V * Fintype.card V := by
    simpa using sum_le_card_nsmul univ l _ fun x _ => card_le_univ _
  generalize ∑ x, l x = A at *
  generalize ∑ x, l x ^ 2 = B at *
  generalize (S f).card = s at *
  generalize Fintype.card V = n at *
  have r7 : n * n ≤ 2 * A := by nlinarith
  have := Nat.le_of_mul_le_mul_left
    (by nlinarith [Nat.mul_le_mul r7 r7] : n * (n * n * n) ≤ n * (4 * B)) (by omega)
  exact_mod_cast (by nlinarith : n ^ 3 ≤ 4 * s + 4 * n ^ 2)

lemma avoid (hf : ∀ x y, f x y = f y x) (a b : ℕ)
    (hP : 13851 < ((S f).filter fun p => (f p.1 p.2.1, f p.1 p.2.2) = (a, b)).card)
    (F : Finset V) (hF : F.card ≤ 9) :
    ∃ u v w : V, u ∉ F ∧ v ∉ F ∧ w ∉ F ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ f u v = a ∧ f v w = b := by
  by_contra hcon
  refine absurd hP (not_lt.2 ((card_le_card (t := (F.biUnion fun x =>
    insert x (N f a x ∪ N f b x)).sigma fun v => N f a v ×ˢ N f b v) fun p hp => ?_).trans ?_))
  · obtain ⟨v, u, w⟩ := p
    simp only [S, mem_filter, mem_sigma, mem_univ, true_and, mem_offDiag, Prod.mk.injEq] at hp
    obtain ⟨⟨h1, h2, h3⟩, h5, h6⟩ := hp
    simp only [mem_sigma, mem_biUnion, mem_insert, mem_union, mem_product]
    refine ⟨?_, by simp [N, h1, h5], by simp [N, h2, h6]⟩
    by_cases hu : u ∈ F
    · exact ⟨u, hu, .inr (.inl (by simp [N, L_symm f h1, hf u v, h5]))⟩
    by_cases hw : w ∈ F
    · exact ⟨w, hw, .inr (.inr (by simp [N, L_symm f h2, hf w v, h6]))⟩
    by_cases hv : v ∈ F
    · exact ⟨v, hv, .inl rfl⟩
    exact (hcon ⟨u, v, w, hu, hv, hw, h1.1.symm, h2.1, h3, hf u v ▸ h5, h6⟩).elim
  rw [card_sigma]
  refine (sum_le_card_nsmul _ _ 81 fun v _ => ?_).trans ?_
  · rw [card_product]; exact Nat.mul_le_mul (N_card f a v) (N_card f b v)
  have := card_biUnion_le_card_mul F (fun x => insert x (N f a x ∪ N f b x)) 19 fun x _ =>
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (add_le_add (N_card f a x) (N_card f b x))) 1)
  rw [smul_eq_mul]
  omega

end OMA.LB

open Finset OMA.LB OMA.S_mo_212276_linear_bound in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212276_linear_bound.main) := by
  rintro ⟨β, hβ, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (13851 * β ^ 2 + 1))
  obtain ⟨c, hc, hcyc⟩ := h (m + 4) (by omega)
  let f : Fin (m + 4) → Fin (m + 4) → ℕ := fun x y => c s(x, y)
  have hf : ∀ x y, f x y = f y x := fun x y => by simp only [f, Sym2.eq_swap]
  have hS := S_card f (fun x x' y z h e1 e2 => by
    have := (hcyc 2 le_rfl ![x, y, x', z] (List.nodup_ofFn.1 h)).trans
      ((card_le_card (t := {f x y, f x' y}) (image_subset_iff.2 fun i _ => by
        simp only [mem_insert, mem_singleton]
        fin_cases i
        exacts [.inl rfl, .inr (hf y x'), .inr e2.symm, .inl ((hf z x).trans e1.symm)])).trans
        card_le_two)
    omega) (by simp)
  obtain ⟨C, hCc, hfC⟩ : ∃ C : Finset ℕ, (C.card : ℝ) ≤ β * ↑(m + 4) ∧ ∀ x y, x ≠ y → f x y ∈ C :=
    ⟨_, hc, fun x y h => mem_image.2 ⟨s(x, y), by simp [h], rfl⟩⟩
  have hlt : (C ×ˢ C).card * 13851 < (S f).card := by
    rw [card_product]
    push_cast [Fintype.card_fin] at hS hCc
    have := mul_le_mul hCc hCc (by positivity) (by positivity)
    have := mul_lt_mul_of_pos_left (by linarith : 4 * (13851 * β ^ 2 + 1) < (m : ℝ) + 4)
      (by positivity : (0 : ℝ) < (m + 4) ^ 2)
    exact_mod_cast (by linarith : (C.card : ℝ) * C.card * 13851 < (S f).card)
  obtain ⟨⟨a, b⟩, -, hP⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun p : (Σ _ : Fin (m + 4), Fin (m + 4) × Fin (m + 4)) => (f p.1 p.2.1, f p.1 p.2.2))
    (by
      rintro ⟨v, u, w⟩ hp
      simp only [S, mem_sigma, mem_univ, true_and, mem_offDiag, mem_filter] at hp
      exact mem_product.2 ⟨hfC _ _ hp.1.1, hfC _ _ hp.2.1.1⟩) hlt
  have key := avoid f hf a b hP
  obtain ⟨u1, v1, w1, -, -, -, a1, a2, a3, a4, a5⟩ := key ∅ (by simp)
  obtain ⟨u2, v2, w2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := key {u1, v1, w1}
    (card_le_three.trans (by omega))
  obtain ⟨u3, v3, w3, c1, c2, c3, c4, c5, c6, c7, c8⟩ := key {u1, v1, w1, u2, v2, w2}
    (card_le_six.trans (by omega))
  obtain ⟨u4, v4, w4, d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
    key [u1, v1, w1, u2, v2, w2, u3, v3, w3].toFinset (List.toFinset_card_le _)
  have := (hcyc 6 (by omega) ![u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4]
    (List.nodup_ofFn.1 (by simp at b1 b2 b3 c1 c2 c3 d1 d2 d3 ⊢; grind :
      [u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4].Nodup))).trans
    ((card_le_card (t := {a, b, f w1 u2, f w2 u3, f w3 u4, f w4 u1})
      (image_subset_iff.2 fun i _ => by
        simp only [mem_insert, mem_singleton]
        fin_cases i <;> (repeat (first | exact .inl ‹_› | exact .inl rfl | right))
        rfl)).trans
      card_le_six)
  omega
