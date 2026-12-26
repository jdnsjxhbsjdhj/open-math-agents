import OMAStatements.S_arxiv_2611_29726

/-
Reduction of arxiv-2611.29726 to four steps. About the reduction and its four steps together:
This proves the formal statement as written (Schrijver's bound, Conjecture B of arXiv 2611.29726, proved by J. Wang,
Zenodo 10.5281/zenodo.25162974, CC BY 4.0). It does not address the c_d conjecture described in the site's problem text.

The split follows the proof in the Lean 4 archive "Schrijver" by Jianfeng Wang, version 1.0.0,
https://doi.org/10.5281/zenodo.25162974,
https://github.com/yukiiqwq245/Math/tree/29ad0b81f62f2312db6718788caa52daaf7c6e17/Schrijver
Licence: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Changes: its slack function and its case split are restated here without new definitions, and the
descent that joins the four steps is written for this file.
-/

namespace OMA.R_arxiv_2611_29726_R3
open OMA.S_arxiv_2611_29726
open Real Finset
open scoped Classical

/-- Near-regular counts of tournaments, and the bound for graphs close to complete. -/
def H1 : Prop :=
  (∀ d : ℕ, Even d → 12 < d → let m : ℝ := d+1
    (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1)) ∧
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), G.Preconnected → (∀ v, Even (degree G v)) →
    20 ≤ d ∧ Fintype.card V = d+1 ∧ 10 ≤ ∑ i, (d-degree G i) ∧ 3*∑ i, (d-degree G i) ≤ 2*d ∧
    (∀ i, 9*(d-degree G i) ≤ 2*d) ∧ (∃ i, degree G i = d) ∧ 5 ≤ #{i | degree G i < d} →
    (orientationCount G : ℝ) ≤ ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1))

/-- Two configurations of a vertex set `S` from which the slack `l` descends to a smaller set. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S B W : Finset V) (d : ℕ),
  let D := degree G
  let s (T : Finset V) i := #{j ∈ T | G.Adj i j}
  let L (d : ℕ) : ℝ := log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1)
  let P d := L d-log ((∫ t in (0:ℝ)..π, sin t^d)/π)
  let M := {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}
  let l T := ∑ i ∈ T, (if s T i = D i then P (D i) else
    (∑ j ∈ range (s T i), -log (1-(j+1)*j/((D i-1)^2*(D i-j))))/(2*(s T i+1)))-
    log (Nat.card {q : M × SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
      (q.2.Adj i x → i ∈ T)}/Nat.card M)
  G.Preconnected → (∀ i, Even (D i)) → (∀ d : ℕ, Even d → 12 < d → let m : ℝ := d+1
    (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ L d) →
  B.Nonempty ∧ 3 ≤ #W ∧ (∀ i ∈ B, i ∈ S ∧ s S i = d ∧ D i = d ∧ (∀ j ∈ B, i ≠ j → G.Adj i j) ∧
    ∀ j, j ∈ W ↔ j ∈ S ∧ G.Adj i j ∧ j ∉ B) ∧ (∀ j ∈ W, s S j = D j ∧ D j < d) ∧
    (#W ≤ 4 ∧ 4 ≤ d ∧ P d < P (d-2) ∨ 20 ≤ d ∧ (∀ i ∈ S, s S i ≤ d) ∧ 3*#W ≤ d ∧
    3*∑ i ∈ W, (d-D i) ≤ 2*d ∧ (∀ i ∈ W, #{j | G.Adj i j ∧ j ∉ B ∪ W} ≤ d-D i) ∧
    ∃ i ∈ W, ∃ j ∉ B ∪ W, G.Adj i j) →
  ∃ T, #T < #S ∧ l T ≤ l S ∧ (S = univ → l T < l S)

/-- Every other nonempty set descends, or is in one of those configurations. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V),
  let D := degree G
  let s (T : Finset V) i := #{j ∈ T | G.Adj i j}
  let L (d : ℕ) : ℝ := log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1)
  let P d := L d-log ((∫ t in (0:ℝ)..π, sin t^d)/π)
  let M := {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}
  let l T := ∑ i ∈ T, (if s T i = D i then P (D i) else
    (∑ j ∈ range (s T i), -log (1-(j+1)*j/((D i-1)^2*(D i-j))))/(2*(s T i+1)))-
    log (Nat.card {q : M × SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
      (q.2.Adj i x → i ∈ T)}/Nat.card M)
  G.Preconnected → (∀ i, Even (D i)) → (∀ d : ℕ, Even d → 12 < d → let m : ℝ := d+1
    (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ L d) →
  (∃ i j, i ≠ j ∧ ¬G.Adj i j) → (∀ d, ¬(20 ≤ d ∧ Fintype.card V = d+1 ∧ 10 ≤ ∑ i, (d-degree G i) ∧ 3*∑ i, (d-degree G i) ≤ 2*d ∧
    (∀ i, 9*(d-degree G i) ≤ 2*d) ∧ (∃ i, degree G i = d) ∧ 5 ≤ #{i | degree G i < d})) → S.Nonempty →
  (∃ T, #T < #S ∧ l T ≤ l S ∧ (S = univ → l T < l S)) ∨
  ∃ (B W : Finset V) (d : ℕ), B.Nonempty ∧ 3 ≤ #W ∧ (∀ i ∈ B, i ∈ S ∧ s S i = d ∧ D i = d ∧ (∀ j ∈ B, i ≠ j → G.Adj i j) ∧
    ∀ j, j ∈ W ↔ j ∈ S ∧ G.Adj i j ∧ j ∉ B) ∧ (∀ j ∈ W, s S j = D j ∧ D j < d) ∧
    (#W ≤ 4 ∧ 4 ≤ d ∧ P d < P (d-2) ∨ 20 ≤ d ∧ (∀ i ∈ S, s S i ≤ d) ∧ 3*#W ≤ d ∧
    3*∑ i ∈ W, (d-D i) ≤ 2*d ∧ (∀ i ∈ W, #{j | G.Adj i j ∧ j ∉ B ∪ W} ≤ d-D i) ∧
    ∃ i ∈ W, ∃ j ∉ B ∪ W, G.Adj i j)

/-- The slack of the empty set is zero, and positive slack of the whole graph gives the bound. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let D := degree G
  let s (T : Finset V) i := #{j ∈ T | G.Adj i j}
  let L (d : ℕ) : ℝ := log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1)
  let P d := L d-log ((∫ t in (0:ℝ)..π, sin t^d)/π)
  let M := {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}
  let l T := ∑ i ∈ T, (if s T i = D i then P (D i) else
    (∑ j ∈ range (s T i), -log (1-(j+1)*j/((D i-1)^2*(D i-j))))/(2*(s T i+1)))-
    log (Nat.card {q : M × SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
      (q.2.Adj i x → i ∈ T)}/Nat.card M)
  (∀ i, Even (D i)) → l ∅ = 0 ∧ (0 < l univ →
  (orientationCount G : ℝ) ≤ ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1)))

theorem descend {V : Type} [Fintype V] [Nonempty V] (l : Finset V → ℝ) (h0 : l ∅ = 0)
    (h : ∀ S : Finset V, S.Nonempty →
      ∃ T, #T < #S ∧ l T ≤ l S ∧ (S = univ → l T < l S)) : 0 < l univ := by
  have key : ∀ n, ∀ S : Finset V, #S = n → 0 ≤ l S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hn
      · exact h0.ge
      · obtain ⟨T, h1, h2, -⟩ := h S hn
        exact (ih _ (hS ▸ h1) T rfl).trans h2
  obtain ⟨T, -, -, h3⟩ := h univ univ_nonempty
  exact (key _ T rfl).trans_lt (h3 rfl)

theorem count_top {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n) :
    orientationCount (⊤ : SimpleGraph V) = orientationCount (⊤ : SimpleGraph (Fin n)) := by
  refine Nat.card_congr ((e.arrowCongr (e.arrowCongr (Equiv.refl Bool))).subtypeEquiv ?_)
  intro D
  have hc : ∀ (F : V → Bool), Nat.card {w // F w = true} =
      Nat.card {w : Fin n // F (e.symm w) = true} := fun F =>
    Nat.card_congr (e.subtypeEquiv fun a => by simp)
  simp only [IsEulerianOrientation, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.coe_refl,
    id_eq, SimpleGraph.top_adj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v w => by simpa using h1 (e.symm v) (e.symm w), fun v => ?_⟩
    have := h2 (e.symm v)
    rwa [hc, hc (fun w => D w (e.symm v))] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun v w => by simpa using h1 (e v) (e w), fun v => ?_⟩
    have := h2 (e v)
    rw [hc, hc (fun w => D w v)]
    simpa using this

theorem complete {V : Type} [Fintype V] [Nonempty V] :
    (orientationCount (⊤ : SimpleGraph V) : ℝ) ≤
      ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree (⊤ : SimpleGraph V) v+1))) : ℝ)^
        (1/((degree (⊤ : SimpleGraph V) v:ℝ)+1)) := by
  have hp : 0 < Fintype.card V := Fintype.card_pos
  have hd (v : V) : degree (⊤ : SimpleGraph V) v + 1 = Fintype.card V := by
    have : degree (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
      rw [degree, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
        SimpleGraph.complete_graph_degree]
    omega
  have hr (v : V) : (degree (⊤ : SimpleGraph V) v : ℝ) + 1 = Fintype.card V := by
    exact_mod_cast hd v
  have he : ∀ v : V, (orientationCount (⊤ : SimpleGraph (Fin (degree (⊤ : SimpleGraph V) v+1))) : ℝ)^
      (1/((degree (⊤ : SimpleGraph V) v:ℝ)+1)) =
      (orientationCount (⊤ : SimpleGraph V) : ℝ)^(1/(Fintype.card V : ℝ)) := by
    intro v
    rw [hr, hd, count_top (Fintype.equivFin V)]
  rw [prod_congr rfl fun v _ => he v, prod_const, card_univ, ← rpow_natCast, ← rpow_mul (by positivity),
    one_div, inv_mul_cancel₀ (by positivity), rpow_one]

theorem degree_part {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Prop)
    (hp : ∀ i j, G.Adj i j → p i → p j) (v : {x // p x}) :
    degree (G.comap (Subtype.val : {x // p x} → V)) v = degree G v := by
  refine Nat.card_congr ⟨fun w => ⟨w.1.1, w.2⟩, fun w => ⟨⟨w.1, hp _ _ w.2 v.2⟩, w.2⟩, ?_, ?_⟩
  · intro w; rfl
  · intro w; rfl

theorem count_part {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Prop)
    (hp : ∀ i j, G.Adj i j → (p i ↔ p j)) :
    orientationCount G = orientationCount (G.comap (Subtype.val : {x // p x} → V)) *
      orientationCount (G.comap (Subtype.val : {x // ¬p x} → V)) := by
  have hs (q : V → Prop) (D : V → V → Bool) (h1 : ∀ v w, D v w = true → (q v ↔ q w))
      (v : {x // q x}) : Nat.card {w // D v w = true} = Nat.card {w : {x // q x} // D v w = true} :=
    Nat.card_congr ⟨fun w => ⟨⟨w.1, (h1 _ _ w.2).mp v.2⟩, w.2⟩, fun w => ⟨w.1.1, w.2⟩,
      fun w => rfl, fun w => rfl⟩
  have hr (q : V → Prop) (hq : ∀ i j, G.Adj i j → (q i ↔ q j)) (D : V → V → Bool)
      (h : IsEulerianOrientation G D) : IsEulerianOrientation
        (G.comap (Subtype.val : {x // q x} → V)) (fun v w => D v w) := by
    have h1 : ∀ v w, D v w = true → (q v ↔ q w) := fun v w hv => hq _ _ ((h.1 v w).mp hv).1
    refine ⟨fun v w => h.1 v w, fun v => ?_⟩
    rw [← hs q D h1 v, ← hs q (fun v w => D w v) (fun v w hv => (h1 w v hv).symm) v]
    exact h.2 v
  rw [orientationCount, orientationCount, orientationCount, ← Nat.card_prod]
  refine Nat.card_congr ⟨fun D => (⟨_, hr p hp D.1 D.2⟩,
    ⟨_, hr (fun x => ¬p x) (fun i j h => not_congr (hp i j h)) D.1 D.2⟩),
    fun E => ⟨fun v w => if hv : p v then (if hw : p w then E.1.1 ⟨v, hv⟩ ⟨w, hw⟩ else false) else
      (if hw : p w then false else E.2.1 ⟨v, hv⟩ ⟨w, hw⟩), ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨A, ha⟩, ⟨B, hb⟩⟩ := E
    set F : V → V → Bool := fun v w => if hv : p v then (if hw : p w then A ⟨v, hv⟩ ⟨w, hw⟩ else false)
      else (if hw : p w then false else B ⟨v, hv⟩ ⟨w, hw⟩) with hF
    have h1 : ∀ v w, F v w = true → (p v ↔ p w) := by
      intro v w h
      by_cases hv : p v <;> by_cases hw : p w <;> simp_all
    have hA (v w : {x // p x}) : F v w = A v w := by simp [hF, v.2, w.2]
    have hB (v w : {x // ¬p x}) : F v w = B v w := by simp [hF, v.2, w.2]
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · by_cases hv : p v <;> by_cases hw : p w
      · have := ha.1 ⟨v, hv⟩ ⟨w, hw⟩
        rw [← hA, ← hA] at this
        exact this
      · simp only [hF, hv, hw, dite_true, dite_false]
        simp only [Bool.false_eq_true, false_iff, not_and]
        exact fun h => (hw ((hp _ _ h).mp hv)).elim
      · simp only [hF, hv, hw, dite_true, dite_false]
        simp only [Bool.false_eq_true, false_iff, not_and]
        exact fun h => (hv ((hp _ _ h).mpr hw)).elim
      · have := hb.1 ⟨v, hv⟩ ⟨w, hw⟩
        rw [← hB, ← hB] at this
        exact this
    · by_cases hv : p v
      · have := ha.2 ⟨v, hv⟩
        simp only [← hA] at this
        rw [← hs p F h1 ⟨v, hv⟩, ← hs p (fun v w => F w v) (fun v w h => (h1 w v h).symm) ⟨v, hv⟩]
          at this
        exact this
      · have := hb.2 ⟨v, hv⟩
        simp only [← hB] at this
        rw [← hs (fun x => ¬p x) F (fun v w h => not_congr (h1 v w h)) ⟨v, hv⟩,
          ← hs (fun x => ¬p x) (fun v w => F w v) (fun v w h => not_congr (h1 w v h).symm) ⟨v, hv⟩]
          at this
        exact this
  · intro D
    ext v w
    have h1 := fun h => hp v w ((D.2.1 v w).mp h).1
    by_cases hv : p v <;> by_cases hw : p w <;> simp_all
  · intro E
    ext v w
    · simp [v.2, w.2]
    · simp [v.2, w.2]

theorem connected (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Preconnected) (he : ∀ v, Even (degree G v)) :
    (orientationCount G : ℝ) ≤
      ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : Subsingleton { D : V → V → Bool // IsEulerianOrientation G D } :=
      ⟨fun a b => Subtype.ext (funext fun v => (IsEmpty.false v).elim)⟩
    have h : orientationCount G ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr this
    simpa using h
  by_cases ht : ∃ i j, i ≠ j ∧ ¬G.Adj i j
  · by_cases hn : ∃ d : ℕ, 20 ≤ d ∧ Fintype.card V = d+1 ∧ 10 ≤ ∑ i, (d-degree G i) ∧
        3*∑ i, (d-degree G i) ≤ 2*d ∧ (∀ i, 9*(d-degree G i) ≤ 2*d) ∧ (∃ i, degree G i = d) ∧
        5 ≤ #{i | degree G i < d}
    · obtain ⟨d, hd⟩ := hn
      exact h1.2 V G d hc he hd
    · have h5 := h4 V G
      extract_lets D s L P M l at h5
      refine (h5 he).2 (descend l (h5 he).1 fun S hS => ?_)
      rcases h3 V G S hc he h1.1 ht (not_exists.mp hn) hS with h | ⟨B, W, d, h⟩
      · exact h
      · exact h2 V G S B W d hc he h1.1 h
  · obtain rfl : G = ⊤ := by
      ext i j
      rw [SimpleGraph.top_adj]
      exact ⟨fun h => h.ne, fun h => by_contra fun hh => ht ⟨i, j, h, hh⟩⟩
    exact complete

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_29726.main := by
  intro h1 h2 h3 h4 n G he
  suffices key : ∀ m, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = m →
      (∀ v, Even (degree G v)) → (orientationCount G : ℝ) ≤
        ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1)) by
    exact key _ (Fin n) G rfl he
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ G hm he
    by_cases hc : G.Preconnected
    · exact connected h1 h2 h3 h4 G hc he
    unfold SimpleGraph.Preconnected at hc
    push Not at hc
    obtain ⟨i, j, hij⟩ := hc
    have hp : ∀ a b, G.Adj a b → G.Reachable i a → G.Reachable i b :=
      fun a b h hx => hx.trans h.reachable
    have hq : ∀ a b, G.Adj a b → ¬G.Reachable i a → ¬G.Reachable i b :=
      fun a b h hx hb => hx (hb.trans h.symm.reachable)
    let f (d : ℕ) : ℝ := (orientationCount (⊤ : SimpleGraph (Fin (d+1))) : ℝ)^(1/((d:ℝ)+1))
    have ha : _ ≤ ∏ v, f (degree (G.comap (Subtype.val : {x // G.Reachable i x} → V)) v) :=
      ih _ (hm ▸ Fintype.card_subtype_lt (p := fun x => G.Reachable i x) (x := j) hij) _ _ rfl
        (fun v => by rw [degree_part G _ hp]; exact he v)
    have hb : _ ≤ ∏ v, f (degree (G.comap (Subtype.val : {x // ¬G.Reachable i x} → V)) v) :=
      ih _ (hm ▸ Fintype.card_subtype_lt (p := fun x => ¬G.Reachable i x) (x := i)
        (not_not.mpr (SimpleGraph.Reachable.refl i))) _ _ rfl
        (fun v => by rw [degree_part G (fun x => ¬G.Reachable i x) hq]; exact he v)
    simp only [degree_part G _ hp] at ha
    simp only [degree_part G (fun x => ¬G.Reachable i x) hq] at hb
    change _ ≤ ∏ v, f (degree G v)
    rw [count_part G (fun x => G.Reachable i x) (fun a b h => ⟨hp a b h, hp b a h.symm⟩), Nat.cast_mul,
      ← Fintype.prod_subtype_mul_prod_subtype (fun x => G.Reachable i x)]
    exact mul_le_mul ha hb (by positivity) (prod_nonneg fun _ _ => by positivity)

end OMA.R_arxiv_2611_29726_R3
