import OMAStatements.S_mo_179366
import Mathlib

namespace OMA_Helpers

def ct (x : ℕ → ℕ) (k : ℕ) : ℕ := (∑ i ∈ Finset.range (k + 1), x i) + k

lemma ct_zero (x : ℕ → ℕ) : ct x 0 = x 0 := by simp [ct]

lemma ct_succ (x : ℕ → ℕ) (k : ℕ) : ct x (k + 1) = ct x k + x (k + 1) + 1 := by
  unfold ct
  rw [Finset.sum_range_succ _ (k + 1)]
  omega

lemma le_ct (x : ℕ → ℕ) (k : ℕ) : k ≤ ct x k := by unfold ct; omega

lemma exists_rec (G : ℕ → (ℕ → ℕ) → ℕ)
    (hG : ∀ n z w, (∀ i < n, z i = w i) → G n z = G n w) :
    ∃ x : ℕ → ℕ, ∀ n, x n = G n x := by
  let L : ℕ → List ℕ := fun n => Nat.rec [] (fun _ l => l ++ [G l.length (fun i => l.getD i 0)]) n
  let x : ℕ → ℕ := fun n => G (L n).length (fun i => (L n).getD i 0)
  have hL : ∀ n, L n = (List.range n).map x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  refine ⟨x, fun n => ?_⟩
  have h1 : (L n).length = n := by rw [hL]; simp
  change G (L n).length (fun i => (L n).getD i 0) = G n x
  rw [h1]
  apply hG
  intro i hi
  rw [hL]
  simp [List.getD, hi]

lemma count_eq (x y : ℕ → ℕ) (m : ℕ) (h0 : ct x 0 ≤ m)
    (h : ∀ k, ct y k ≤ m ↔ ct x (k + 1) ≤ m) :
    ((Finset.range (m + 1)).filter (fun k => ct x k ≤ m)).card =
    ((Finset.range (m + 1)).filter (fun k => ct y k ≤ m)).card + 1 := by
  have h1 := Finset.sum_range_succ (fun k => if ct x k ≤ m then 1 else 0) (m + 1)
  have h2 := Finset.sum_range_succ' (fun k => if ct x k ≤ m then 1 else 0) (m + 1)
  have h3 : ¬ ct x (m + 1) ≤ m := by have := le_ct x (m + 1); omega
  rw [if_neg h3] at h1
  rw [if_pos h0] at h2
  rw [Finset.card_filter, Finset.card_filter]
  simp only [h]
  omega

lemma no_I (U : Ultrafilter ℕ) (σ : List ℕ → ℕ)
    (hσ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) →
      {m : ℕ | Even ((Finset.range (m + 1)).filter (fun k => ct x k ≤ m)).card} ∈ U) :
    ∃ a : ℕ, U = pure a := by
  let Y : (ℕ → ℕ) → ℕ → ℕ := fun z n =>
    if n = 0 then z 0 else if n = 1 then z 1 + z 2 + 1 else z (n + 1)
  obtain ⟨x, hx⟩ := exists_rec (fun n z => if n = 1 then 0 else
      if n % 2 = 0 then σ ((List.range n).map z) else σ ((List.range (n - 1)).map (Y z))) (by
    intro n z w h
    have e1 : (List.range n).map z = (List.range n).map w :=
      List.map_congr_left (fun i hi => h i (List.mem_range.1 hi))
    by_cases h1 : n = 1
    · simp [h1]
    by_cases h2 : n % 2 = 0
    · simp only [h1, h2, if_true, if_false, e1]
    have e2 : (List.range (n - 1)).map (Y z) = (List.range (n - 1)).map (Y w) := by
      refine List.map_congr_left (fun i hi => ?_)
      have hi := List.mem_range.1 hi
      simp only [Y]
      rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h (i + 1) (by omega)]
    simp only [h1, h2, if_false, e2])
  have x1 : x 1 = 0 := by rw [hx]; simp
  have hxA := hσ x (fun n => by
    have := hx (2 * n)
    rwa [if_neg (by omega), if_pos (by omega)] at this)
  have hyA := hσ (Y x) (fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := hx 0
      simpa [Y] using this
    · have := hx (2 * n + 1)
      rw [if_neg (by omega), if_neg (by omega)] at this
      have e : Y x (2 * n) = x (2 * n + 1) := by
        simp only [Y]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e, this]
      rfl)
  have hc : ∀ k, ct (Y x) (k + 1) = ct x (k + 2) := by
    intro k
    induction k with
    | zero => simp only [ct_succ, ct_zero, Y]; simp; omega
    | succ k ih =>
      rw [ct_succ, ih, ct_succ x (k + 2)]
      simp [Y]
  have hfin := Filter.inter_mem hxA hyA
  obtain ⟨a, -, ha⟩ := Ultrafilter.eq_pure_of_finite_mem
    ((Set.finite_Iic (x 0)).subset (fun m hm => by
      by_contra hlt
      have hlt : x 0 < m := by simpa using hlt
      have := count_eq x (Y x) m (by rw [ct_zero]; omega) (by
        intro k
        cases k with
        | zero =>
          rw [ct_succ, ct_zero, ct_zero, zero_add, x1]
          simp only [Y, if_true]
          omega
        | succ k => rw [hc])
      obtain ⟨h1, h2⟩ := hm
      simp only [Set.mem_setOf_eq] at h1 h2
      rw [this] at h1
      rw [Nat.even_iff] at h1 h2
      omega)) hfin
  exact ⟨a, ha⟩

lemma no_II (U : Ultrafilter ℕ) (τ : List ℕ → ℕ)
    (hτ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) →
      {m : ℕ | Even ((Finset.range (m + 1)).filter (fun k => ct x k ≤ m)).card} ∉ U) :
    False := by
  let Y : (ℕ → ℕ) → ℕ → ℕ := fun z n => if n = 0 then z 0 + z 1 + 1 else z (n + 1)
  obtain ⟨x, hx⟩ := exists_rec (fun n z => if n = 0 then 0 else
      if n % 2 = 1 then τ ((List.range n).map z) else τ ((List.range (n - 1)).map (Y z))) (by
    intro n z w h
    have e1 : (List.range n).map z = (List.range n).map w :=
      List.map_congr_left (fun i hi => h i (List.mem_range.1 hi))
    by_cases h1 : n = 0
    · simp [h1]
    by_cases h2 : n % 2 = 1
    · simp only [h1, h2, if_true, if_false, e1]
    have e2 : (List.range (n - 1)).map (Y z) = (List.range (n - 1)).map (Y w) := by
      refine List.map_congr_left (fun i hi => ?_)
      have hi := List.mem_range.1 hi
      simp only [Y]
      rw [h 0 (by omega), h 1 (by omega), h (i + 1) (by omega)]
    simp only [h1, h2, if_false, e2])
  have x0 : x 0 = 0 := by rw [hx]; simp
  have hxA := hτ x (fun n => by
    have := hx (2 * n + 1)
    rwa [if_neg (by omega), if_pos (by omega)] at this)
  have hyA := hτ (Y x) (fun n => by
    have := hx (2 * n + 1 + 1)
    rw [if_neg (by omega), if_neg (by omega)] at this
    have e : Y x (2 * n + 1) = x (2 * n + 1 + 1) := by
      simp only [Y]
      rw [if_neg (by omega)]
    rw [e, this]
    rfl)
  have hc : ∀ k, ct (Y x) k = ct x (k + 1) := by
    intro k
    induction k with
    | zero => simp [ct_succ, ct_zero, Y]
    | succ k ih =>
      rw [ct_succ, ih, ct_succ x (k + 1)]
      simp [Y]
  rw [← Ultrafilter.compl_mem_iff_notMem] at hxA
  apply hyA
  refine Filter.mem_of_superset hxA (fun m hm => ?_)
  have := count_eq x (Y x) m (by rw [ct_zero]; omega) (fun k => by rw [hc])
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hm ⊢
  rw [this] at hm
  rw [Nat.even_iff] at hm ⊢
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_179366.main := by
  intro U cut A
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
    · exact OMA_Helpers.no_I U σ hσ
    · exact (OMA_Helpers.no_II U τ hτ).elim
  · rintro ⟨a, rfl⟩
    refine Or.inl ⟨fun _ => a + 1, fun x hx => ?_⟩
    have h0 : x 0 = a + 1 := hx 0
    change a ∈ {m : ℕ | Even ((Finset.range (m + 1)).filter (fun k => cut x k ≤ m)).card}
    have : (Finset.range (a + 1)).filter (fun k => cut x k ≤ a) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k _
      have : x 0 ≤ ∑ i ∈ Finset.range (k + 1), x i :=
        Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (by simp)
      simp only [cut]
      omega
    rw [Set.mem_setOf_eq, this]
    simp
