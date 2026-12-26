import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R3

-- Reduction opg-simultaneous-partition-of-hypergraphs.R3.H2.R1 of step opg-simultaneous-partition-of-hypergraphs.R3.H2
-- Credit: @huynd2210

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R3_H2_R1

open OMA.S_opg_simultaneous_partition_of_hypergraphs
open Finset Filter Asymptotics
open scoped Classical

/- A coloring on an arbitrary set S may be prescribed for free when every
edge meets S in at most one vertex. For each edge, translate the colors
outside S by the discrepancy at its unique fixed vertex. This permutation
of the sample space recovers the unconditional rainbow count. -/

-- First moment adapted from @zxcipo753, with the indicator inlined.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/280292
lemma numMeetingAll_eq_sum_ind {V : Type*} {r : ℕ} (c : V → Fin r)
    (H : Finset (Finset V)) :
    (numMeetingAll c H : ℝ) = ∑ e ∈ H, (if ∀ j : Fin r, ∃ v ∈ e, c v = j then (1 : ℝ) else 0) := by
  unfold numMeetingAll
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∀ j : Fin r, ∃ v ∈ e, c v = j <;> simp [h]

lemma sum_ind_single {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (e : Finset V) (he : e.card = r) :
    ∑ c : V → Fin r, (if ∀ j : Fin r, ∃ v ∈ e, c v = j then (1 : ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) := by
  have : NeZero r := ⟨by omega⟩
  let a : ↥e ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have hok : ∀ c : V → Fin r, (∀ j : Fin r, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    intro c
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v, hv, hcv⟩ := h j
      refine ⟨a ⟨v, hv⟩, ?_⟩
      change c (a.symm (a ⟨v, hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t, ht⟩ := h j
      exact ⟨(a.symm t).val, (a.symm t).property, ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) :=
    { toFun := fun f => Equiv.ofBijective f.1 f.2
      invFun := fun g => ⟨g, g.bijective⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  have hBcard : (Finset.univ.filter fun f : Fin r → Fin r => Function.Bijective f).card =
      r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have hsum : ∑ c : V → Fin r, (if ∀ j : Fin r, ∃ v ∈ e, c v = j then (1 : ℝ) else 0) =
      ∑ t : (Fin r → Fin r) × Y, if Function.Bijective t.1 then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv E (fun c => (if ∀ j : Fin r, ∃ v ∈ e, c v = j then (1 : ℝ) else 0))
      (fun t => if Function.Bijective t.1 then (1 : ℝ) else 0) fun c => ?_
    simp only [hok c]
  rw [hsum, Fintype.sum_prod_type, Fintype.card_congr E, Fintype.card_prod, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole, hBcard,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  field_simp

lemma sum_numMeetingAll {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    ∑ c : V → Fin r, (numMeetingAll c H : ℝ) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) * H.card / (r : ℝ) ^ r) := by
  simp_rw [numMeetingAll_eq_sum_ind]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ H, ∑ c : V → Fin r, (if ∀ j : Fin r, ∃ v ∈ e, c v = j then (1 : ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) :=
    fun e he => sum_ind_single hr e (hunif e he)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

lemma exists_first_moment {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ) ^ r ≤ numMeetingAll c H := by
  have : NeZero r := ⟨by omega⟩
  set N : ℝ := (Fintype.card (V → Fin r) : ℝ)
  set μ : ℝ := (r.factorial : ℝ) * H.card / (r : ℝ) ^ r
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ c : V → Fin r, (numMeetingAll c H : ℝ) < ∑ _c : V → Fin r, μ := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hlt c
  have hsum_eq : ∑ c : V → Fin r, (numMeetingAll c H : ℝ) = N * μ := sum_numMeetingAll hr H hunif
  have hconst : ∑ _c : V → Fin r, μ = N * μ := by
    simp [N, Finset.sum_const, nsmul_eq_mul]
  linarith

lemma extend_average {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset V)) (hu : ∀ e ∈ H, e.card = r)
    (S : Finset V) (hs : S.Nonempty) (b : V → Fin r)
    (thin : ∀ e ∈ H, (e ∩ S).card ≤ 1) :
    ∃ c : V → Fin r, (∀ v ∈ S, c v = b v) ∧
      (r.factorial : ℝ) * H.card / (r : ℝ) ^ r ≤ numMeetingAll c H := by
  have : NeZero r := ⟨by omega⟩
  let patch := fun (c : V → Fin r) (v : V) => if v ∈ S then b v else c v
  have heq : ∑ c : V → Fin r, (numMeetingAll (patch c) H : ℝ) =
      ∑ c : V → Fin r, (numMeetingAll c H : ℝ) := by
    simp_rw [numMeetingAll_eq_sum_ind]
    rw [sum_comm, sum_comm (s := univ) (t := H)]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨a, ha, honly⟩ : ∃ a ∈ S, ∀ v ∈ e ∩ S, v = a := by
      by_cases h : (e ∩ S).Nonempty
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, (mem_inter.mp ha).2, fun v hv => card_le_one.mp (thin e he) v hv a ha⟩
      · obtain ⟨a,ha⟩ := hs
        exact ⟨a,ha,fun v hv => (h ⟨v,hv⟩).elim⟩
    let E : (V → Fin r) ≃ (V → Fin r) :=
      { toFun := fun c v => if v ∈ S then c v else c v + (c a - b a)
        invFun := fun c v => if v ∈ S then c v else c v - (c a - b a)
        left_inv := by
          intro c
          funext v
          by_cases hv : v ∈ S <;> simp [hv, ha]
        right_inv := by
          intro c
          funext v
          by_cases hv : v ∈ S <;> simp [hv, ha] }
    refine Fintype.sum_equiv E _ _ fun c => ?_
    let t := b a - c a
    have ht (v : V) (hv : v ∈ e) : patch c v = E c v + t := by
      change (if v ∈ S then b v else c v) =
        (if v ∈ S then c v else c v + (c a - b a)) + (b a - c a)
      by_cases h : v ∈ S
      · have hv' := honly v (mem_inter.mpr ⟨hv,h⟩)
        rw [if_pos h, if_pos h, hv']
        abel
      · rw [if_neg h, if_neg h]
        abel
    have iff' : (∀ j : Fin r, ∃ v ∈ e, patch c v = j) ↔
        (∀ j : Fin r, ∃ v ∈ e, E c v = j) := by
      constructor
      · intro h j
        obtain ⟨v,hv,hj⟩ := h (j+t)
        exact ⟨v,hv,add_right_cancel ((ht v hv).symm.trans hj)⟩
      · intro h j
        obtain ⟨v,hv,hj⟩ := h (j-t)
        exact ⟨v,hv,by rw [ht v hv,hj,sub_add_cancel]⟩
    simp only [iff']
  let μ := (r.factorial : ℝ) * H.card / (r : ℝ) ^ r
  by_contra h
  have hlt : ∑ c : V → Fin r, (numMeetingAll (patch c) H : ℝ) <
      ∑ _c : V → Fin r, μ := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun c _ => lt_of_not_ge fun hc => ?_
    exact h ⟨patch c, fun v hv => if_pos hv, hc⟩
  rw [heq, sum_numMeetingAll hr H hu, sum_const, card_univ, nsmul_eq_mul] at hlt
  exact (lt_irrefl ((Fintype.card (V → Fin r) : ℝ) * μ)) hlt

lemma one_side {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H J : Finset (Finset V)) (hu : ∀ e ∈ H, e.card = r) (ju : ∀ e ∈ J, e.card = r)
    (jne : J.Nonempty) (thin : ∀ e ∈ H, (e ∩ J.biUnion id).card ≤ 1) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ) ^ r ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * J.card / (r : ℝ) ^ r ≤ numMeetingAll c J := by
  obtain ⟨b,hb⟩ := exists_first_moment hr J ju
  obtain ⟨e,he⟩ := jne
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < e.card by rw [ju e he]; omega)
  obtain ⟨c,hc,h⟩ := extend_average hr H hu (J.biUnion id)
    ⟨w,mem_biUnion.mpr ⟨e,he,hw⟩⟩ b thin
  have eq : numMeetingAll c J = numMeetingAll b J := by
    unfold numMeetingAll
    congr 1
    refine filter_congr fun f hf => ?_
    refine forall_congr' fun j => exists_congr fun v => and_congr_right fun hv => ?_
    rw [hc v (mem_biUnion.mpr ⟨f,hf,hv⟩)]
  exact ⟨c,h,by rw [eq]; exact hb⟩


def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
      H₁.Nonempty → H₂.Nonempty → H₁ ≠ H₂ →
      ¬ Disjoint (H₁.biUnion id) (H₂.biUnion id) →
      (H₁.card ^ 3 < ((H₁ ×ˢ H₁).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2 ∨
       H₂.card ^ 3 < ((H₂ ×ˢ H₂).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2) →
      (∃ e ∈ H₁, 2 ≤ (e ∩ H₂.biUnion id).card) →
      (∃ f ∈ H₂, 2 ≤ (f ∩ H₁.biUnion id).card) →
      (∀ e ∈ H₁, ∀ f ∈ H₂, (e ∩ f).card ≤ 1) →
        ∃ c : V → Fin r,
          (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
          (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂

def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
      H₁.Nonempty → H₂.Nonempty → H₁ ≠ H₂ →
      ¬ Disjoint (H₁.biUnion id) (H₂.biUnion id) →
      (H₁.card ^ 3 < ((H₁ ×ˢ H₁).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2 ∨
       H₂.card ^ 3 < ((H₂ ×ˢ H₂).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2) →
      (∃ e ∈ H₁, 2 ≤ (e ∩ H₂.biUnion id).card) →
      (∃ f ∈ H₂, 2 ≤ (f ∩ H₁.biUnion id).card) →
      (∃ e ∈ H₁, ∃ f ∈ H₂, 2 ≤ (e ∩ f).card) →
        ∃ c : V → Fin r,
          (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
          (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂

theorem main : H1 → H2 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R3.H2 := by
  intro h₁ h₂ r hr
  obtain ⟨g,hg,hg'⟩ := h₁ r hr
  obtain ⟨f,hf,hf'⟩ := h₂ r hr
  let k := fun n => max 0 (max (g n) (f n))
  have hk : k =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    rw [isLittleO_iff] at hg hf ⊢
    intro ε hε
    filter_upwards [hg hε,hf hε] with n hn hm
    change ‖max (0:ℝ) (max (g n) (f n))‖ ≤ ε * ‖(n:ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    rw [Real.norm_eq_abs] at hn hm
    exact max_le (by positivity) (max_le ((le_abs_self _).trans hn) ((le_abs_self _).trans hm))
  refine ⟨k,hk,?_⟩
  intro V _ _ H J hu ju hne jne hne' hd ho
  have relax (u : ℕ → ℝ) (hle : ∀ m, u m ≤ k m)
      (h : ∃ c : V → Fin r,
        (r.factorial : ℝ) * H.card / (r : ℝ) ^ r - u H.card ≤ numMeetingAll c H ∧
        (r.factorial : ℝ) * J.card / (r : ℝ) ^ r - u J.card ≤ numMeetingAll c J) :
      ∃ c : V → Fin r,
        (r.factorial : ℝ) * H.card / (r : ℝ) ^ r - k H.card ≤ numMeetingAll c H ∧
        (r.factorial : ℝ) * J.card / (r : ℝ) ^ r - k J.card ≤ numMeetingAll c J := by
    obtain ⟨c,hc,hc'⟩ := h
    exact ⟨c,(sub_le_sub_left (hle _) _).trans hc,(sub_le_sub_left (hle _) _).trans hc'⟩
  by_cases a : ∃ e ∈ H, 2 ≤ (e ∩ J.biUnion id).card
  · by_cases b : ∃ e ∈ J, 2 ≤ (e ∩ H.biUnion id).card
    · by_cases h : ∃ e ∈ H, ∃ d ∈ J, 2 ≤ (e ∩ d).card
      · exact relax f (fun m => le_trans (le_max_right _ _) (le_max_right _ _))
          (hf' V H J hu ju hne jne hne' hd ho a b h)
      · push Not at h
        exact relax g (fun m => le_trans (le_max_left _ _) (le_max_right _ _))
          (hg' V H J hu ju hne jne hne' hd ho a b (fun e he d hd' => by
            have := h e he d hd'; omega))
    · push Not at b
      obtain ⟨c,hj,hh⟩ := one_side (by omega : 1 ≤ r) J H ju hu hne
        (fun e he => by have := b e he; omega)
      exact relax (fun _ => 0) (fun _ => le_max_left _ _) ⟨c,by simpa using And.intro hh hj⟩
  · push Not at a
    apply relax (fun _ => 0) (fun _ => le_max_left _ _)
    simpa using one_side (by omega : 1 ≤ r) H J hu ju jne (fun e he => by have := a e he; omega)

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R3_H2_R1
