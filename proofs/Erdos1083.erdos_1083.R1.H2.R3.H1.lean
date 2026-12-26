import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R3

open Finset
open scoped Classical

private lemma sampling {α : Type} (W : Finset α) (p : ℝ) (hp : 0 < p) (hq : p ≤ 1) :
    ∃ E : (Finset α → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : Finset α → ℝ, ∃ S ⊆ W, f S ≤ E f) ∧
      E (fun S => S.card) = p * W.card ∧
      ∀ (P : α → Prop) (a : ℝ),
        E (fun S => (((S.filter P).card : ℝ) - a)^2) =
          (p * (W.filter P).card - a)^2 + p * (1-p) * (W.filter P).card := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj ∅, fun f => ⟨∅, by simp, le_rfl⟩, ?_, ?_⟩
    · simp
    · intro P a
      simp
  | @insert x W hx ih =>
    obtain ⟨E, hE, hcard, hm⟩ := ih
    -- Insertion only increases the size by one on subsets of W.
    have eqOn (f g : Finset α → ℝ) (h : ∀ S ⊆ W, f S = g S) : E f = E g := by
      obtain ⟨S,hS,hs⟩ := hE (f-g)
      obtain ⟨T,hT,ht⟩ := hE (g-f)
      rw [Pi.sub_apply, h S hS, map_sub] at hs
      rw [Pi.sub_apply, h T hT, map_sub] at ht
      linarith
    let I : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) :=
      { toFun := fun f S => f (insert x S)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine ⟨(1-p) • E + p • E.comp I, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨S,hS,hs⟩ := hE f
      obtain ⟨T,hT,ht⟩ := hE (I f)
      change f (insert x T) ≤ E (I f) at ht
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
      by_cases h : E f ≤ E (I f)
      · exact ⟨S, hS.trans (subset_insert _ _), hs.trans (by nlinarith)⟩
      · exact ⟨insert x T, insert_subset_insert x hT, ht.trans (by nlinarith)⟩
    · have one : E (fun _ => 1) = 1 := by
        simpa using hm (fun _ => False) 1
      have hi : E (I (fun S => S.card)) = E ((fun S => (S.card : ℝ)) + fun _ => 1) := by
        apply eqOn
        intro S hS
        change ((insert x S).card : ℝ) = S.card + 1
        rw [card_insert_of_notMem (fun h => hx (hS h))]
        push_cast
        rfl
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
        hi, map_add, one, hcard, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      ring
    · intro P a
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
      by_cases h : P x
      · have hi : E (I (fun S => (((S.filter P).card : ℝ) - a)^2)) =
            E (fun S => (((S.filter P).card : ℝ) - (a-1))^2) := by
          apply eqOn
          intro S hS
          have hn : x ∉ S.filter P := fun m => hx (hS (mem_filter.mp m).1)
          simp [I, filter_insert, h, card_insert_of_notMem hn]
          <;> ring
        have hn : x ∉ W.filter P := fun m => hx (mem_filter.mp m).1
        rw [hi, hm, hm, filter_insert, if_pos h, card_insert_of_notMem hn]
        push_cast
        ring
      · have hi : I (fun S => (((S.filter P).card : ℝ) - a)^2) =
            (fun S => (((S.filter P).card : ℝ) - a)^2) := by
          ext S
          simp [I, filter_insert, h]
        rw [hi, hm, filter_insert, if_neg h]
        ring

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R3.H1 := by
  intro α W R C t hw hc ht hd
  let p : ℝ := 1 / (2 * (C : ℝ))
  have hc1 : (1 : ℝ) ≤ C := by exact_mod_cast hc
  have hp : 0 < p := by unfold p; positivity
  have hq : p ≤ 1 := by unfold p; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨E,hE,he,hm⟩ := sampling W p hp hq
  let μ (v : α) := p * (W.filter (R v)).card
  have hμ (v : α) (hv : v ∈ W) : 2*t < μ v := by
    unfold μ p
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith [hd v hv]
  let cost (v : α) : Finset α → ℝ :=
    (4 / μ v ^ 2) • (fun S => (((S.filter (R v)).card : ℝ) - μ v)^2)
  have small (v : α) (hv : v ∈ W) : E (cost v) < p := by
    have h : 8 * (C : ℝ) < μ v := by linarith [hμ v hv]
    have pos : 0 < μ v := by linarith
    unfold cost
    rw [map_smul, smul_eq_mul, hm]
    calc
      _ = 4 / μ v ^ 2 * ((1-p) * μ v) := by unfold μ; ring
      _ ≤ 4 / μ v ^ 2 * μ v := by gcongr; nlinarith
      _ = 4 / μ v := by field_simp
      _ < p := by unfold p; rw [div_lt_div_iff₀ pos (by positivity)]; linarith
  obtain ⟨S,hS,hs⟩ := hE ((fun S => (S.card : ℝ)) + ∑ v ∈ W, cost v)
  rw [Pi.add_apply, Finset.sum_apply, map_add, he, map_sum] at hs
  let B := W.filter fun v => ((S.filter (R v)).card : ℝ) ≤ t
  have hb : (B.card : ℝ) ≤ ∑ v ∈ W, cost v S := by
    calc
      _ = ∑ _v ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ B, cost v S := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hv,hle⟩ := mem_filter.mp hv
        have pos : 0 < μ v := by linarith [hμ v hv]
        simp only [cost, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h : μ v ≤ 2 * (μ v - ((S.filter (R v)).card : ℝ)) := by
          linarith [hμ v hv]
        nlinarith [pow_le_pow_left₀ pos.le h 2]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro v _ _
        simp only [cost, Pi.smul_apply, smul_eq_mul]
        positivity
  refine ⟨S ∪ B, union_subset hS (filter_subset _ _), ?_, ?_⟩
  · have hsum := sum_lt_sum_of_nonempty hw small
    rw [sum_const, nsmul_eq_mul] at hsum
    have hu : ((S ∪ B).card : ℝ) ≤ S.card + (B.card : ℝ) := by
      exact_mod_cast card_union_le S B
    have hlt : ((S ∪ B).card : ℝ) < 2 * p * W.card := by linarith
    have hfinal : (C : ℝ) * (S ∪ B).card < W.card := by
      apply (mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < C)).trans_eq
      unfold p
      field_simp
    exact_mod_cast hfinal
  · intro v hv hout
    have h : t < ((S.filter (R v)).card : ℝ) := by
      by_contra! hbad
      exact hout (mem_union_right _ (mem_filter.mpr ⟨hv,hbad⟩))
    exact h.trans_le (by exact_mod_cast card_le_card (filter_subset_filter (R v) (subset_union_left)))
