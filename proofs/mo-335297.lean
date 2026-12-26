import OMAStatements.S_mo_335297
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset

-- Credit: @pankajarm

open OMA.S_mo_335297 Finset
open scoped BigOperators

namespace OMA.P_mo_335297

variable {n : Nat} {K : Finset (Finset (Fin n))} {f : Finset (Fin n) → Int}

lemma up_unique (hm : IsDiscreteMorse K f) {s t u : Finset (Fin n)}
    (p : FormanPair K f s t) (q : FormanPair K f s u) : t = u :=
  card_le_one.mp (hm s p.1).1 t (mem_filter.mpr p.2) u (mem_filter.mpr q.2)

lemma down_unique (hm : IsDiscreteMorse K f) {s t u : Finset (Fin n)}
    (p : FormanPair K f s u) (q : FormanPair K f t u) : s = t :=
  card_le_one.mp (hm u p.2.1).2 s (mem_filter.mpr ⟨p.1, p.2.2⟩)
    t (mem_filter.mpr ⟨q.1, q.2.2⟩)

lemma excludes (hk : IsSimplicialComplex K) (hm : IsDiscreteMorse K f)
    {r s t : Finset (Fin n)} (p : FormanPair K f r s) (q : FormanPair K f s t) : False := by
  obtain ⟨a, ha, hat⟩ := exists_eq_insert_iff.mpr ⟨q.2.2.1.1, q.2.2.1.2.symm⟩
  have hr : a ∉ r := fun h => ha (p.2.2.1.1 h)
  have hsub : insert a r ⊆ t := hat ▸ insert_subset_insert a p.2.2.1.1
  have hk' := hk.2 t q.2.1 (insert a r) hsub ⟨a, mem_insert_self a r⟩
  have hcard := card_insert_of_notMem hr
  have hs := p.2.2.1.2
  have ht := q.2.2.1.2
  have hd : insert a r ≠ s := fun h => ha (h ▸ mem_insert_self a r)
  by_cases h : f t ≤ f (insert a r)
  · exact hd (down_unique hm ⟨hk', q.2.1, ⟨hsub, by omega⟩, h⟩ q)
  · exact hd (up_unique hm ⟨p.1, hk', ⟨subset_insert a r, hcard⟩, by
      have hp := p.2.2.2
      have hq := q.2.2.2
      omega⟩ p)

lemma descent (hm : IsDiscreteMorse K f) {s t : Finset (Fin n)}
    (h : VStep K f s t) : f t < f s := by
  obtain ⟨u, p, ht, htu, hne⟩ := h
  exact lt_of_lt_of_le (lt_of_not_ge (fun h => hne (down_unique hm ⟨ht, p.2.1, htu, h⟩ p)))
    p.2.2.2

def sign {n : Nat} (s : Finset (Fin n)) : Int :=
  (if s.card % 2 = 1 then 1 else 0) - (if s.card % 2 = 0 then 1 else 0)

lemma euler_sum (S : Finset (Finset (Fin n))) : eulerChar S = ∑ s ∈ S, sign s := by
  simp [eulerChar, sign, sum_sub_distrib, sum_ite]

lemma euler (hk : IsSimplicialComplex K) (hm : IsDiscreteMorse K f) :
    eulerChar (criticalSimplices K f) = eulerChar K := by
  classical
  let U := K.filter (fun s => ∃ t, FormanPair K f s t)
  let D := K.filter (fun t => ∃ s, FormanPair K f s t)
  have up : ∀ s ∈ U, ∃ t, FormanPair K f s t := fun _ h => (mem_filter.mp h).2
  choose partner hp using up
  have hsum : (∑ s ∈ U, sign s) = ∑ t ∈ D, -sign t := by
    refine sum_bij partner (fun s hs => mem_filter.mpr ⟨(hp s hs).2.1, s, hp s hs⟩) ?_ ?_ ?_
    · intro s hs r hr e
      exact down_unique hm (hp s hs) (e.symm ▸ hp r hr)
    · intro t ht
      obtain ⟨s, p⟩ := (mem_filter.mp ht).2
      have hs : s ∈ U := mem_filter.mpr ⟨p.1, t, p⟩
      exact ⟨s, hs, up_unique hm (hp s hs) p⟩
    · intro s hs
      have h := (hp s hs).2.2.1.2
      unfold sign
      split <;> split <;> split <;> split <;> omega
  rw [sum_neg_distrib] at hsum
  have hpart : (∑ s ∈ criticalSimplices K f, sign s) + (∑ s ∈ U, sign s) +
      (∑ s ∈ D, sign s) = ∑ s ∈ K, sign s := by
    unfold criticalSimplices U D
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have hu : (cofaceExceptions K f s).card ≠ 0 ↔ ∃ t, FormanPair K f s t := by
      rw [← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, hs, mem_filter.mp ht⟩,
        fun ⟨t, ht⟩ => ⟨t, mem_filter.mpr ht.2⟩⟩
    have hd : (faceExceptions K f s).card ≠ 0 ↔ ∃ r, FormanPair K f r s := by
      rw [← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨fun ⟨r, hr⟩ => ⟨r, (mem_filter.mp hr).1, hs, (mem_filter.mp hr).2⟩,
        fun ⟨r, hr⟩ => ⟨r, mem_filter.mpr ⟨hr.1, hr.2.2⟩⟩⟩
    by_cases u : ∃ t, FormanPair K f s t <;> by_cases d : ∃ r, FormanPair K f r s
    · exact (excludes hk hm d.choose_spec u.choose_spec).elim
    · simp [u, d, hu.mpr u]
    · simp [u, d, hd.mpr d]
    · simp [u, d, not_not.mp (mt hu.mp u), not_not.mp (mt hd.mp d)]
  rw [euler_sum, euler_sum]
  omega

lemma mono_subset (hk : IsSimplicialComplex K) (hf : IsMonotoneFiltration K f)
    {t s : Finset (Fin n)} (ht : t ∈ K) (hs : s.Nonempty) (hst : s ⊆ t) : f s ≤ f t := by
  generalize h : t.card - s.card = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases e : s = t
    · simp [e]
    have hlt : s.card < t.card := card_lt_card (ssubset_of_subset_of_ne hst e)
    obtain ⟨a, ha, has⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hsub : insert a s ⊆ t := insert_subset_iff.mpr ⟨ha, hst⟩
    have hc := card_insert_of_notMem has
    exact (hf s (hk.2 t ht s hst hs) _ (hk.2 t ht _ hsub ⟨a, mem_insert_self a s⟩)
      ⟨subset_insert a s, hc⟩).trans (ih _ (by omega) ⟨a, mem_insert_self a s⟩ hsub rfl)

lemma strict (hf : IsStrictlyMonotone K f) : IsDiscreteMorse K f ∧ criticalSimplices K f = K := by
  have h s (hs : s ∈ K) : cofaceExceptions K f s = ∅ ∧ faceExceptions K f s = ∅ := by
    constructor
    · apply filter_eq_empty_iff.mpr
      exact fun t ht h => (hf s hs t ht h.1).not_ge h.2
    · apply filter_eq_empty_iff.mpr
      exact fun r hr h => (hf r hr s hs h.1).not_ge h.2
  exact ⟨fun s hs => by simp [(h s hs).1, (h s hs).2], filter_true_of_mem (by
    intro s hs
    simp [(h s hs).1, (h s hs).2])⟩

lemma fold_le {α : Type} (l : List α) (g h : Int → α → Int)
    (H : ∀ a b x, a ≤ b → g a x ≤ h b x) {a b : Int} (hab : a ≤ b) :
    l.foldl g a ≤ l.foldl h b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x l ih => exact ih (H a b x hab)

lemma weight_le (w : Fin n → Fin n → Int) (base : Int)
    {s t : Finset (Fin n)} (hst : s ⊆ t) : cliqueWeight w base s ≤ cliqueWeight w base t := by
  unfold cliqueWeight
  apply fold_le
  · intro a b u hab
    by_cases hu : u ∈ s
    · simp only [if_pos hu, if_pos (hst hu)]
      apply fold_le _ _ _ _ hab
      intro x y v hxy
      by_cases hv : v ∈ s
      · simp [hv, hst hv, max_le_max_right _ hxy]
      · by_cases hv' : v ∈ t <;> simp [hv, hv', hxy, hxy.trans (le_max_left y (w u v))]
    · by_cases hu' : u ∈ t
      · simp only [if_neg hu, if_pos hu']
        rw [← List.foldl_fixed (List.finRange n) (a := a)]
        apply fold_le _ (fun x _ => x) _ _ hab
        intro x y v hxy
        by_cases hv : v ∈ t <;> simp [hv, hxy, hxy.trans (le_max_left y (w u v))]
      · simpa [hu, hu'] using hab
  · exact le_rfl

def triangle : Finset (Finset (Fin 3)) :=
  (List.finRange 3).toFinset.powerset.filter Finset.Nonempty

def rising (s : Finset (Fin 3)) : Int := s.card

def collapsing (s : Finset (Fin 3)) : Int := (s.card : Int) - (if 0 ∈ s then 1 else 0)

end OMA.P_mo_335297

open OMA.P_mo_335297

theorem OMA.solution : type_of% @OMA.S_mo_335297.main := by
  classical
  refine ⟨?_, ?_, fun _ _ _ => euler, ?_, ?_, ?_⟩
  · intro n K f hk hm
    refine ⟨?_, fun _ _ _ => up_unique hm, fun _ _ _ => down_unique hm⟩
    intro s hs
    by_cases h : ∃ t, FormanPair K f s t
    · exact Or.inr (fun r p => excludes hk hm p h.choose_spec)
    · exact Or.inl (fun t p => h ⟨t, p⟩)
  · intro n K f _ hm s t h
    have hd : f t < f s := by
      induction h with
      | single h => exact descent hm h
      | step h _ ih => exact ih.trans (descent hm h)
    exact ⟨hd, fun e => hd.ne (congrArg f e)⟩
  · intro n K f hk
    refine ⟨?_, strict⟩
    intro hf t
    exact ⟨fun _ hs => hk.1 _ (mem_filter.mp hs).1, fun u hu s hsu hs => mem_filter.mpr
      ⟨hk.2 u (mem_filter.mp hu).1 s hsu hs,
        (mono_subset hk hf (mem_filter.mp hu).1 hs hsu).trans (mem_filter.mp hu).2⟩⟩
  · intro n adj w base
    refine ⟨⟨?_, ?_⟩, fun _ _ _ _ h => weight_le w base h.1⟩
    · intro s hs
      exact (mem_filter.mp hs).2.1
    · intro t ht s hst hs
      obtain ⟨ht, _, hadj⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (hst.trans (mem_powerset.mp ht)), hs,
        fun u hu v hv h => hadj u (hst hu) v (hst hv) h⟩
  · refine ⟨triangle, rising, collapsing, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSimplicialComplex
      decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold IsDiscreteMorse
      decide +kernel
    · unfold IsDiscreteMorse
      decide +kernel
    · decide +kernel
    · decide +kernel
