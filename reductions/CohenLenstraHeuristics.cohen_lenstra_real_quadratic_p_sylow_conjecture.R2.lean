import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.Algebra.Group.Shrink

-- Reduction CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R2
-- Credit: @TheBeems

/-!
One-sided arithmetic estimates suffice. An excess frequency of a given
isomorphism class would leave too little room for a finite collection
of other classes. The lower estimates need no uniform error term.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2

open Filter CohenLenstraHeuristics
open scoped Classical

lemma mass_bound {n : ℕ} (A : Finset ℤ) (P : ℤ → Prop) (Q : Fin n → ℤ → Prop)
    (hp : ∀ i d, P d → Q i d → False)
    (hq : ∀ i j, i ≠ j → ∀ d, Q i d → Q j d → False) :
    ((A.filter P).card : ℝ) / A.card +
      (∑ i, ((A.filter (Q i)).card : ℝ) / A.card) ≤ 1 := by
  let U := fun i => A.filter (Q i)
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint U := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro d hi hj
    exact hq i j hij d (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have he : Disjoint (A.filter P) (Finset.univ.biUnion U) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hP hU
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
    exact hp i d (Finset.mem_filter.mp hP).2 (Finset.mem_filter.mp hi).2
  have sub : A.filter P ∪ Finset.univ.biUnion U ⊆ A := by
    intro d hd'
    rcases Finset.mem_union.mp hd' with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hi).1
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint he, Finset.card_biUnion hd] at hc
  have hr : ((A.filter P).card : ℝ) + (∑ i, ((U i).card : ℝ)) ≤ (A.card : ℝ) := by
    exact_mod_cast hc
  rw [← Finset.sum_div, ← add_div]
  by_cases h : (A.card : ℝ) = 0
  · rw [h, div_zero]
    exact zero_le_one
  · exact (div_le_div_of_nonneg_right hr (Nat.cast_nonneg A.card)).trans_eq (div_self h)

lemma sylow_eq_of_comm {p : ℕ} {A : Type*} [CommGroup A] (P Q : Sylow p A) : P = Q := by
  apply Sylow.ext
  exact le_antisymm
    (IsPGroup.le_sylow_of_normal (N := P.toSubgroup) P.isPGroup' Q)
    (IsPGroup.le_sylow_of_normal (N := Q.toSubgroup) Q.isPGroup' P)

lemma overlap_iso {p : ℕ} {G B : Type*} [CommGroup G] [CommGroup B] {d : ℤ}
    (hG : HasQuadPSylowIso p G d) (hB : HasQuadPSylowIso p B d) :
    Nonempty (G ≃* B) := by
  obtain ⟨hsf, hne, P, ⟨eG⟩⟩ := hG
  obtain ⟨_, _, Q, ⟨eB⟩⟩ := hB
  letI : Fact (Squarefree d) := ⟨hsf⟩
  letI : Fact (d ≠ 1) := ⟨hne⟩
  have hPQ : P = Q := sylow_eq_of_comm P Q
  subst Q
  exact ⟨eG.symm.trans eB⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c45c308b93e580b8ce0abfb2792b7b7fe7094ec7/reductions/CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R1.lean#L57-L79 (via LTS Wiki)
-- The transport lemma and the final passage through Shrink are adapted from R1.
lemma transIso {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (f : A ≃* B)
    (d : ℤ) (h : HasQuadPSylowIso p A d) : HasQuadPSylowIso p B d := by
  obtain ⟨hs, hn, P, ⟨i⟩⟩ := h
  exact ⟨hs, hn, P, ⟨i.trans f⟩⟩

/-- Pointwise lower bounds only, with an arbitrary strict slack. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      ∀ c : ℝ, c < cohenLenstraWeight p 1 G →
        ∀ᶠ X : ℕ in atTop, c <
          (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
            ((realQuadRadicandsUpTo X).card : ℝ)

/-- Finite exhaustion of the complementary model mass. No number fields occur here. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      ∀ b : ℝ, cohenLenstraWeight p 1 G < b →
        ∃ (n : ℕ) (B : Fin n → Type) (grp : ∀ i, CommGroup (B i))
          (fin : ∀ i, Fintype (B i)) (c : Fin n → ℝ),
          letI : ∀ i, CommGroup (B i) := grp
          letI : ∀ i, Fintype (B i) := fin
          (∀ i, IsPGroup p (B i)) ∧
          (∀ i, ¬ Nonempty (G ≃* B i)) ∧
          (∀ i j, i ≠ j → ¬ Nonempty (B i ≃* B j)) ∧
          (∀ i, c i < cohenLenstraWeight p 1 (B i)) ∧
          1 - b < ∑ i, c i

theorem main : H1 → H2 → type_of% @CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture := by
  intro h1 h2 p hpPrime hp G instG instFin hG
  let T := Shrink.{0} G
  let e : T ≃* G := Shrink.mulEquiv
  let _ : Fintype T := Fintype.ofEquiv G e.symm.toEquiv
  have hT : IsPGroup p T := hG.of_equiv e.symm
  have hm : Tendsto (fun X : ℕ =>
      (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p T)).card : ℝ) /
        ((realQuadRadicandsUpTo X).card : ℝ)) atTop (nhds (cohenLenstraWeight p 1 T)) := by
    apply tendsto_order.2
    constructor
    · intro c hc
      exact h1 p hp T hT c hc
    · intro b hb
      obtain ⟨n, B, grp, fin, c, hB, hmiss, hdiff, hc, hsum⟩ := h2 p hp T hT b hb
      letI : ∀ i, CommGroup (B i) := grp
      letI : ∀ i, Fintype (B i) := fin
      let Q := fun i => HasQuadPSylowIso p (B i)
      have ev : ∀ᶠ X : ℕ in atTop, ∀ i,
          c i < (((realQuadRadicandsUpTo X).filter (Q i)).card : ℝ) /
            ((realQuadRadicandsUpTo X).card : ℝ) :=
        eventually_all.mpr fun i => h1 p hp (B i) (hB i) (c i) (hc i)
      filter_upwards [ev] with X hX
      have hcap := mass_bound (realQuadRadicandsUpTo X) (HasQuadPSylowIso p T) Q
        (fun i _ h k => hmiss i (overlap_iso h k))
        (fun i j hij _ h k => hdiff i j hij (overlap_iso h k))
      have hlo : (∑ i, c i) ≤ ∑ i,
          (((realQuadRadicandsUpTo X).filter (Q i)).card : ℝ) /
            ((realQuadRadicandsUpTo X).card : ℝ) :=
        Finset.sum_le_sum fun i _ => (hX i).le
      linarith only [hcap, hlo, hsum]
  have he : HasQuadPSylowIso p T = HasQuadPSylowIso p G := by
    funext d
    exact propext ⟨transIso e d, transIso e.symm d⟩
  let ae : (T ≃* T) ≃ (G ≃* G) :=
    { toFun := fun f => (e.symm.trans f).trans e
      invFun := fun f => (e.trans f).trans e.symm
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  simpa only [he, cohenLenstraWeight, Nat.card_congr e.toEquiv, Nat.card_congr ae] using hm

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2
