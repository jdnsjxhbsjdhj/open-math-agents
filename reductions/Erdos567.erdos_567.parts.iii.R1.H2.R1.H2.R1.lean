import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1_H2_R1

/-!
The cycle bound lets us demand any fixed sparsity factor k in the red host.
For maximum red degree D, delete vertices of current degree d whenever
n + d D < N. Reinsertion then costs at most d D forbidden red neighbors
and at most n occupied positions. Only the residual dense core needs
a new embedding argument.
-/

namespace OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical
open OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1

/-- Known cycle case, allowing any finite host with sufficiently many vertices. -/
def H1 : Prop := ∃ B : ℕ, 1 ≤ B ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
  (∀ v, ∃ w, H.Adj v w) →
  ∀ (V : Type) [Fintype V] (C : SimpleGraph V),
    B * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ Fintype.card V →
    (¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0)) →
    ∃ g : Fin n → V, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)

/-- It suffices to find one sparsity factor for which the residual core embeds. -/
def H2 : Prop := ∃ k B : ℕ, 8 ≤ k ∧ 1 ≤ B ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
  (∀ v, ∃ w, H.Adj v w) →
  ∀ (N : ℕ) (C : SimpleGraph (Fin N)), 0 < N →
    B * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ N →
    (¬ ∃ v : Fin 5 → Fin N, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) →
    ∀ D : ℕ, k * D ≤ N →
    (∀ v : Fin N, (Finset.univ.filter (C.Adj v)).card ≤ D) →
    (∃ w : Fin N, (Finset.univ.filter (C.Adj w)).card = D) →
    ∀ S : Finset (Fin n), (∀ u ∈ S, N ≤ n + (S.filter (H.Adj u)).card * D) →
      ∃ g : Fin n → Fin N, Set.InjOn g S ∧
        ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v)

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA,ha⟩ ⟨k,B,hk,hB,hb⟩
  refine ⟨k*A+B,by omega,?_⟩
  intro n H hH N C hN hbudget hr _ S₀ _
  let m := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  change (k*A+B)*m ≤ N at hbudget
  rw [add_mul, mul_assoc] at hbudget
  let deg := fun v : Fin N => (Finset.univ.filter (C.Adj v)).card
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ deg
    ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  let D := deg w
  by_cases hd : A*m ≤ D
  · let W := {v : Fin N // C.Adj w v}
    have hW : A*m ≤ Fintype.card W := by
      simpa [W,Fintype.card_subtype,D,deg] using hd
    obtain ⟨g,hgi,hgp⟩ := ha n H hH W (C.comap Subtype.val) hW
      (neighborhood_C4_free C hr w)
    exact ⟨fun u => (g u).val,fun _ _ _ _ h => hgi (Subtype.ext h),
      fun u _ v _ h => hgp u v h⟩
  have hdeg (v : Fin N) : (Finset.univ.filter (C.Adj v)).card ≤ D :=
    hw v (Finset.mem_univ _)
  have hcore := hb n H hH N C hN (show B*m ≤ N by omega) hr D
    ((Nat.mul_le_mul_left k (le_of_not_ge hd)).trans (by omega)) hdeg ⟨w,rfl⟩
  have allS (S : Finset (Fin n)) : ∃ g : Fin n → Fin N, Set.InjOn g S ∧
         ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases h : ∀ u ∈ S, N ≤ n + (S.filter (H.Adj u)).card * D
      · exact hcore S h
      · push Not at h
        obtain ⟨u,hu,hlt⟩ := h
        let U := S.erase u
        obtain ⟨g,hgi,hgp⟩ := ih U (Finset.erase_ssubset hu)
        let B := U.filter (H.Adj u)
        have hsmall : n + B.card * D < N :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right D
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset u S)))) n) hlt
        let F : Finset (Fin N) := U.image g ∪ B.biUnion (fun v => Finset.univ.filter (C.Adj (g v)))
        have hF : F.card < N := by
          have hcard1 : (U.image g).card ≤ n := Finset.card_image_le.trans (by simpa using U.card_le_univ)
          have hcard2 : (B.biUnion (fun v => Finset.univ.filter (C.Adj (g v)))).card ≤ B.card * D := by
            refine Finset.card_biUnion_le.trans ?_
            exact (Finset.sum_le_sum (fun v _ => hdeg (g v))).trans (by simp)
          have := Finset.card_union_le (U.image g) (B.biUnion (fun v => Finset.univ.filter (C.Adj (g v))))
          change F.card ≤ _ at this
          omega
        obtain ⟨x,hx⟩ : ∃ x : Fin N, x ∉ F := by
          by_contra! bad
          have hFu : F = Finset.univ := Finset.eq_univ_of_forall bad
          simp [hFu] at hF
        have hU (v : Fin n) (hv : v ∈ S) (hvu : v ≠ u) : v ∈ U := Finset.mem_erase.mpr ⟨hvu,hv⟩
        have hx1 (v : Fin n) (hv : v ∈ U) : x ≠ g v := by
          intro heq; apply hx
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,heq.symm⟩)
        have hx2 (v : Fin n) (hv : v ∈ U) (ha : H.Adj u v) : ¬ C.Adj (g v) x := by
          intro hc; apply hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩,by simp [hc]⟩)
        let g' : Fin n → Fin N := fun v => if v=u then x else g v
        refine ⟨g', ?_, ?_⟩
        · intro a ha b hb eq
          change a ∈ S at ha
          change b ∈ S at hb
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · exact h₁.trans h₂.symm
          · exact False.elim (hx1 b (hU b hb h₂) (by simpa [g',h₁,h₂] using eq))
          · exact False.elim (hx1 a (hU a ha h₁) (by simpa [g',h₁,h₂] using eq.symm))
          · exact hgi (hU a ha h₁) (hU b hb h₂) (by simpa [g',h₁,h₂] using eq)
        · intro a ha b hb hab
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · subst a; subst b; exact False.elim (H.irrefl hab)
          · subst a
            simpa [g',h₂,C.adj_comm] using hx2 b (hU b hb h₂) hab
          · subst b
            simpa [g',h₁] using hx2 a (hU a ha h₁) hab.symm
          · simpa [g',h₁,h₂] using hgp a (hU a ha h₁) b (hU b hb h₂) hab
  exact allS S₀

end OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1_H2_R1
