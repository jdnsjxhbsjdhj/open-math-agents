import OMAReductions.R_opg_4_flow_conjecture_R3

-- Reduction opg-4-flow-conjecture.R3.H1.R2 of step opg-4-flow-conjecture.R3.H1
-- Credit: @erubboli

/-!
Small-cut induction for the cubic case. A shore is encoded by its
incidences in a smaller graph, independently of all color choices.
A Tait coloring of each smaller graph then supplies a coloring at the
vertices of that shore. The boundary parity lemma forces the two color
patterns on at most three cut edges to agree after a permutation.
The glued coloring gives an integer flow by the parent orientation lemma.

This leaves two different tasks: a structural compression preserving
Petersen exclusion, and a coloring theorem only for graphs in which every
cut with at least two vertices on each side has size at least four.
-/

namespace OMA.R_opg_4_flow_conjecture_R3_H1_R2

open Finset OMA.S_opg_4_flow_conjecture
open private orient cons_iff from OMAReductions.R_opg_4_flow_conjecture_R3

/-- One-shore reduction. The incidence of every subset of the new edges
pulls back to the same count at each vertex of the retained shore.
At a two-edge cut the two boundary edges may map to a single edge. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V),
    Bridgeless s t → ¬ HasMinor s t petersen →
    (∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3) →
    ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
    (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card ≤ 3 →
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (a b : F → W) (j : V → W) (q : E → F),
      Fintype.card W < Fintype.card V ∧ Bridgeless a b ∧ ¬ HasMinor a b petersen ∧
      (∀ w, (univ.filter (fun e => a e = w)).card + (univ.filter (fun e => b e = w)).card = 3) ∧
      ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
        ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
        ((univ.filter D).filter (fun e => a e = j v)).card +
        ((univ.filter D).filter (fun e => b e = j v)).card

/-- Only internally four-edge-connected cubic graphs remain. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V),
    Bridgeless s t → ¬ HasMinor s t petersen →
    (∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      4 ≤ (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card) →
    ∃ c : E → Fin 3, ∀ v i,
      ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card = 1

section Gluing

variable {V E : Type} [Fintype E] [DecidableEq V] (s t : E → V)

lemma boundary_parity (S : Finset V) (c : E → Fin 3)
    (hc : ∀ v ∈ S, ∀ i,
      ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card = 1)
    (i : Fin 3) :
    ((univ.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)).filter fun e => c e = i).card % 2 =
      S.card % 2 := by
  let D := univ.filter fun e => c e = i
  have hcount : (∑ e ∈ D, ((if s e ∈ S then 1 else 0) + (if t e ∈ S then 1 else 0) : ℕ)) =
      S.card := by
    calc
      _ = ∑ e ∈ D, ∑ v ∈ S, ((if s e = v then 1 else 0) + (if t e = v then 1 else 0) : ℕ) := by
        simp only [sum_add_distrib, sum_ite_eq]
      _ = ∑ _v ∈ S, (1 : ℕ) := by
        rw [sum_comm]
        refine sum_congr rfl fun v hv => ?_
        rw [sum_add_distrib, ← card_filter, ← card_filter]
        exact hc v hv i
      _ = _ := by simp
  have eq : S.card = (D.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)).card +
      2 * (D.filter fun e => s e ∈ S ∧ t e ∈ S).card := by
    rw [← hcount, card_filter,card_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : s e ∈ S <;> by_cases g : t e ∈ S <;> simp [h,g]
  have swap : ((univ.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)).filter fun e => c e = i) =
      D.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S) := by
    ext e; simp [D,and_comm]
  rw [swap]; omega

lemma boundary_shape {E : Type} (D : Finset E) (hd : D.card ≤ 3) (c : E → Fin 3) (N : ℕ)
    (hp : ∀ i, (D.filter (fun e => c e = i)).card % 2 = N % 2) :
    (D.card = 0) ∨ (D.card = 2 ∧ ∀ e ∈ D, ∀ f ∈ D, c e = c f) ∨
      (D.card = 3 ∧ Function.Bijective (fun e : D => c e.val)) := by
  let n (i : Fin 3) := (D.filter (fun e => c e = i)).card
  have hsum : n 0 + n 1 + n 2 = D.card := by
    have h := sum_card_fiberwise_eq_card_filter D univ c
    rw [Fin.sum_univ_three] at h
    simpa [n] using h
  have h0 : n 0 % 2 = N % 2 := hp 0
  have h1 : n 1 % 2 = N % 2 := hp 1
  have h2 : n 2 % 2 = N % 2 := hp 2
  rcases (show D.card = 0 ∨ D.card = 2 ∨ D.card = 3 by omega) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    intro e he f hf
    have hn : 0 < n (c e) := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    have hm : n (c e) % 2 = N % 2 := hp _
    have eq : D.filter (fun f => c f = c e) = D :=
      eq_of_subset_of_card_le (filter_subset _ _) (show D.card ≤ n (c e) by omega)
    exact (mem_filter.mp (show f ∈ D.filter (fun f => c f = c e) by rw [eq]; exact hf)).2.symm
  · refine Or.inr (Or.inr ⟨h,(Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by simp [h]⟩⟩)
    intro i
    have hn : 0 < n i := by have := hp i; unfold n at *; omega
    obtain ⟨e,he⟩ := card_pos.mp hn
    exact ⟨⟨e,(mem_filter.mp he).1⟩,(mem_filter.mp he).2⟩

lemma perm_boundary {E : Type} (D : Finset E) (hd : D.card ≤ 3) (c d : E → Fin 3) (N M : ℕ)
    (hp : ∀ i, (D.filter (fun e => c e = i)).card % 2 = N % 2)
    (hq : ∀ i, (D.filter (fun e => d e = i)).card % 2 = M % 2) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ e ∈ D, σ (d e) = c e := by
  rcases boundary_shape D hd c N hp with h | ⟨h,hc⟩ | ⟨h,hc⟩
  · rw [card_eq_zero.mp h]
    exact ⟨Equiv.refl _, by simp⟩
  · rcases boundary_shape D hd d M hq with h' | ⟨_,hd'⟩ | ⟨h',_⟩
    · omega
    · obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < D.card)
      refine ⟨Equiv.swap (d e) (c e),fun f hf => ?_⟩
      rw [hd' f hf e he, hc f hf e he, Equiv.swap_apply_left]
    · omega
  · rcases boundary_shape D hd d M hq with h' | ⟨h',_⟩ | ⟨_,hd'⟩
    · omega
    · omega
    · let a : D ≃ Fin 3 := Equiv.ofBijective _ hc
      let b : D ≃ Fin 3 := Equiv.ofBijective _ hd'
      refine ⟨b.symm.trans a, fun e he => ?_⟩
      exact congrArg a (b.symm_apply_apply ⟨e,he⟩)

lemma incident_congr (v : V) (c d : E → Fin 3)
    (he : ∀ e, s e = v ∨ t e = v → c e = d e) (i : Fin 3) :
    ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card =
    ((univ.filter (fun e => d e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => d e = i)).filter (fun e => t e = v)).card := by
  congr 2 <;> ext e <;> simp only [mem_filter, mem_univ, true_and] <;> grind

lemma cut_compl (S : Finset V) [Fintype V] :
    (univ.filter fun e => ¬ (s e ∈ Sᶜ ↔ t e ∈ Sᶜ)) =
      (univ.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
  ext e; simp; tauto

lemma glue [Fintype V] (S : Finset V)
    (hs : (univ.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)).card ≤ 3)
    (c d : E → Fin 3)
    (hc : ∀ v ∈ S, ∀ i,
      ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card = 1)
    (hd : ∀ v ∈ Sᶜ, ∀ i,
      ((univ.filter (fun e => d e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => d e = i)).filter (fun e => t e = v)).card = 1) :
    ∃ f : E → Fin 3, ∀ v i,
      ((univ.filter (fun e => f e = i)).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => f e = i)).filter (fun e => t e = v)).card = 1 := by
  have hq := boundary_parity s t Sᶜ d hd
  rw [cut_compl] at hq
  obtain ⟨σ,hσ⟩ := perm_boundary _ hs c d _ _ (boundary_parity s t S c hc) hq
  let f := fun e => if s e ∈ S then c e else σ (d e)
  refine ⟨f, fun v i => ?_⟩
  have agree (e : E) (h : ¬ (s e ∈ S ↔ t e ∈ S)) : σ (d e) = c e :=
    hσ e (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases hv : v ∈ S
  · refine (incident_congr s t v f c ?_ i).trans (hc v hv i)
    intro e he
    unfold f
    split
    · rfl
    · exact agree e (by grind)
  · refine (incident_congr s t v f (fun e => σ (d e)) ?_ i).trans ?_
    · intro e he
      unfold f
      split
      · exact (agree e (by grind)).symm
      · rfl
    simpa only [Equiv.eq_symm_apply] using hd v (mem_compl.mpr hv) (σ.symm i)

end Gluing

lemma induction_step (compress : H1) (core : H2) (N : ℕ) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (s t : E → V),
      Fintype.card V = N → Bridgeless s t → ¬ HasMinor s t petersen →
      (∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3) →
      ∃ c : E → Fin 3, ∀ v i,
        ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card = 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V E _ _ _ s t hN hb hm h3
    by_cases h : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
        4 ≤ (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card
    · exact core V E s t hb hm h3 h
    obtain ⟨S,h⟩ := not_forall.mp h
    obtain ⟨hS,h⟩ := Classical.not_imp.mp h
    obtain ⟨hSc,h⟩ := Classical.not_imp.mp h
    have hcut := Nat.le_of_lt_succ (lt_of_not_ge h)
    have shore (A : Finset V) (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card)
        (hsmall : (univ.filter fun e => ¬ (s e ∈ A ↔ t e ∈ A)).card ≤ 3) :
        ∃ c : E → Fin 3, ∀ v ∈ A, ∀ i,
          ((univ.filter (fun e => c e = i)).filter (fun e => s e = v)).card +
          ((univ.filter (fun e => c e = i)).filter (fun e => t e = v)).card = 1 := by
      obtain ⟨W,F,fw,ff,dw,a,b,j,q,hlt,hb',hm',h3',hp⟩ := compress V E s t hb hm h3 A hA hAc hsmall
      obtain ⟨c,hc⟩ := ih _ (hlt.trans_eq hN) W F a b rfl hb' hm' h3'
      refine ⟨fun e => c (q e), fun v hv i => ?_⟩
      exact (hp v hv (fun e => c e = i) inferInstance).trans (hc (j v) i)
    obtain ⟨c,hc⟩ := shore S hS hSc hcut
    obtain ⟨d,hd⟩ := shore Sᶜ hSc (by simpa using hS) (by rw [cut_compl]; exact hcut)
    exact glue s t S hcut c d hc hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebdf3da2dfc86c65ed6c4b1e7c3f2d4b9384427d/reductions/opg-4-flow-conjecture.R3.H1.R1.lean#L52-L94 (via LTS Wiki)
-- Credit: @TheBeems
lemma flow_of_two_matchings {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (s t : E → V) (A B : Finset E) (hd : Disjoint A B)
    (hc : ∀ v, (univ.filter (fun e => s e = v)).card +
      (univ.filter (fun e => t e = v)).card = 3)
    (ha : ∀ v, (A.filter (fun e => s e = v)).card + (A.filter (fun e => t e = v)).card = 1)
    (hb : ∀ v, (B.filter (fun e => s e = v)).card + (B.filter (fun e => t e = v)).card = 1) :
    ∃ f : E → ℤ, IsNowhereZeroFlow s t 4 f := by
  have even_compl (M : Finset E)
      (hm : ∀ v, (M.filter (fun e => s e = v)).card +
        (M.filter (fun e => t e = v)).card = 1) (v : V) :
      Even (∑ e ∈ univ \ M, ((if s e = v then 1 else 0) +
        (if t e = v then 1 else 0) : ℤ)) := by
    let w (e : E) : ℤ := (if s e = v then 1 else 0) + (if t e = v then 1 else 0)
    have all : ∑ e, w e = 3 := by
      dsimp only [w]
      rw [sum_add_distrib, sum_boole, sum_boole]
      exact_mod_cast hc v
    have one : ∑ e ∈ M, w e = 1 := by
      dsimp only [w]
      rw [sum_add_distrib, sum_boole, sum_boole]
      exact_mod_cast hm v
    have eq : (∑ e ∈ univ \ M, w e) + ∑ e ∈ M, w e = ∑ e, w e :=
      Finset.sum_sdiff (Finset.subset_univ M)
    rw [one, all] at eq
    change Even (∑ e ∈ univ \ M, w e)
    exact ⟨1, by omega⟩
  obtain ⟨g, hg, gz, gc⟩ := orient t _ s (univ \ A) rfl (even_compl A ha)
  obtain ⟨h, hh, hz, hcons⟩ := orient t _ s (univ \ B) rfl (even_compl B hb)
  refine ⟨fun e => g e + 2 * h e, fun e => ?_, fun v => ?_⟩
  · by_cases h₁ : e ∈ univ \ A
    · by_cases h₂ : e ∈ univ \ B
      · rcases hg e h₁ with eq | eq <;> rcases hh e h₂ with eh | eh <;>
          simp only [eq, eh] <;> norm_num
      · rcases hg e h₁ with eq | eq <;> simp only [eq, hz e h₂] <;> norm_num
    · have he : e ∈ A := by simpa using h₁
      have h₂ : e ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hd he⟩
      rcases hh e h₂ with eh | eh <;> simp only [gz e h₁, eh] <;> norm_num
  · have hgc := cons_iff s t g v
    have hhc := cons_iff s t h v
    rw [gc v] at hgc
    rw [hcons v] at hhc
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R3.H1 := by
  intro compress core V E _ _ _ s t hb hm _ h3
  classical
  obtain ⟨c,hc⟩ := induction_step compress core _ V E s t rfl hb hm h3
  refine flow_of_two_matchings s t (univ.filter fun e => c e = 0)
    (univ.filter fun e => c e = 1) ?_ h3 (fun v => hc v 0) (fun v => hc v 1)
  exact disjoint_left.mpr fun e he hf =>
    (by decide : (0 : Fin 3) ≠ 1) ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)

end OMA.R_opg_4_flow_conjecture_R3_H1_R2
