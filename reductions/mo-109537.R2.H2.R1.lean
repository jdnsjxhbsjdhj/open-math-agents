import OMAReductions.R_mo_109537_R2

-- Reduction mo-109537.R2.H2.R1 of step mo-109537.R2.H2
-- Credit: @kumagi

namespace OMA.R_mo_109537_R2_H2_R1

open OMA.S_mo_109537 Filter Finset
open scoped Classical

/-!
For a fixed set of eastward pins, fair orientations of all remaining bonds
give the same crossing count as fair open/closed states. This is the
finite directional marginal principle for reachability, cf.
https://www.statslab.cam.ac.uk/~grg1000/papers/rol.pdf .
We prove it by switching a single bond at a time with arbitrary fixed arcs.

With independent pins at rate p the resulting arrows point east with
probability (1+p)/2 on horizontal bonds, and north with probability 1/2
on vertical bonds. An exact first moment calculation extracts a nonempty
sparse layer with a fixed gain from the two proposed estimates.
There is no monotonicity assumption in the set of arrows: replacing an
open edge by an arrow also deletes its westward direction.
-/

/-- Ordinary critical crossings are bounded away from certainty in long rectangles. -/
def H1 : Prop := by
  classical
  exact ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
    let states := (grid ⌊a * (n : ℝ)⌋₊ n).edgeFinset.powerset
    ((states.filter Crosses).card : ℝ) ≤ 3 / 4 * states.card

/-- Biased orientation estimate. Unpinned bonds have fair random
orientations and pins point east. For each aspect ratio, some fixed positive
margin above 3/4 is attainable at arbitrarily low independent pin rates.
The rate is chosen before the size, and the margin before the rate. -/
def H2 : Prop := by
  classical
  exact ∀ a : ℝ, 1 ≤ a → ∃ d : ℝ, 0 < d ∧ ∀ η : ℝ, 0 < η →
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ p ≤ η ∧ ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n : ℝ)⌋₊
      let states := (grid w n).edgeFinset.powerset
      let east := (univ ×ˢ univ : Finset (Vertex w n × Vertex w n)).filter
        (fun e => (grid w n).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
      let hit := fun (ω : Configuration w n) (S : Finset (Vertex w n × Vertex w n)) =>
        ∃ l r : Vertex w n, l.1.val = 0 ∧ r.1.val = w ∧
          Relation.ReflTransGen (fun u v =>
            ((grid w n).Adj u v ∧
              (s(u,v) ∈ ω ↔ u.1.val + u.2.val ≤ v.1.val + v.2.val) ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
      (3 / 4 + d) * states.card ≤
        ∑ S ∈ east.powerset, p ^ S.card * (1-p) ^ (east.card - S.card) *
          ((states.filter fun ω => hit ω S).card : ℝ)

lemma mass (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m+1), p^k * (1-p)^(m-k) * (m.choose k : ℝ) = 1 := by
  rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

lemma moment (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m+1), p^k * (1-p)^(m-k) * (m.choose k : ℝ) * k = p * m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = p * (↑(n+1 : ℕ) : ℝ) *
            ∑ k ∈ range (n+1), p^k * (1-p)^(n-k) * (n.choose k : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_assoc (_ * _) (↑((n+1).choose (k+1)) : ℝ), ← Nat.cast_mul,
          ← Nat.add_one_mul_choose_eq, Nat.cast_mul, Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
      _ = _ := by rw [mass, mul_one]

/-- Group independent pinning by cardinality, allowing the outcome to depend
on the entire chosen subset. -/
lemma layers {α : Type} (E : Finset α) (p : ℝ) (f : Finset α → ℝ) :
    ∑ S ∈ E.powerset, p ^ S.card * (1-p) ^ (E.card - S.card) * f S =
    ∑ k ∈ range (E.card+1), p^k * (1-p)^(E.card-k) *
      ∑ S ∈ E.powersetCard k, f S := by
  rw [sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]

/-- Average an affine upper bound on layer means under independent pinning. -/
lemma envelope {α : Type} (E : Finset α) (p D R T : ℝ) (f : Finset α → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hb : ∀ k ≤ E.card, D * (∑ S ∈ E.powersetCard k, f S) ≤
      (E.card.choose k : ℝ) * (D * R + k * T)) :
    D * (∑ S ∈ E.powerset, p ^ S.card * (1-p) ^ (E.card - S.card) * f S) ≤
      D * R + p * E.card * T := by
  rw [layers, mul_sum]
  let b := fun k : ℕ => p^k * (1-p)^(E.card-k) * (E.card.choose k : ℝ)
  calc
    _ ≤ ∑ k ∈ range (E.card+1), (b k * (D * R) + b k * k * T) := by
      refine sum_le_sum fun k hk => ?_
      have hn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have h := mul_le_mul_of_nonneg_left (hb k (Nat.le_of_lt_succ (mem_range.mp hk)))
        (show 0 ≤ p^k * (1-p)^(E.card-k) by positivity)
      unfold b
      convert h using 1 <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      unfold b
      rw [mass, moment, one_mul]

/-- Finite transfer. If all nonempty sparse layers failed, their contribution
would be bounded by R, with an additional linear penalty for dense layers.
This uses only the first moment of the number of arrows. -/
lemma extract_layer {α : Type} (E : Finset α) (f : Finset α → ℝ)
    {p ε d W T : ℝ} (hd : 0 < d) (he : 0 < ε)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hsmall : p ≤ ε * d / 4)
    (hW : 0 < W) (hbase : W ≤ 3 / 4 * T)
    (hzero : f ∅ = W) (hmax : ∀ S, f S ≤ T)
    (high : (3 / 4 + d) * T ≤
      ∑ S ∈ E.powerset, p ^ S.card * (1-p) ^ (E.card - S.card) * f S) :
    ∃ k : ℕ, 0 < k ∧ k ≤ E.card ∧ (k : ℝ) ≤ ε * E.card ∧
      1 + d / 2 ≤ (∑ S ∈ E.powersetCard k, f S) /
        (((E.powersetCard k).card : ℝ) * W) := by
  have hT : 0 < T := by linarith
  have hm : 0 < (E.card : ℝ) := by
    by_cases h : E = ∅
    · subst E
      simp [hzero] at high
      nlinarith
    · exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  let D := ε * E.card
  let R := (3 / 4 + d / 2) * T
  have hD : 0 < D := mul_pos he hm
  have hR : W ≤ R := by unfold R; nlinarith
  have hR0 : 0 < R := hW.trans_le hR
  by_contra! bad
  have bound (k : ℕ) (hk : k ≤ E.card) :
      D * (∑ S ∈ E.powersetCard k, f S) ≤
        (E.card.choose k : ℝ) * (D * R + k * T) := by
    rw [← card_powersetCard]
    by_cases sparse : (k : ℝ) ≤ D
    · have low : (∑ S ∈ E.powersetCard k, f S) ≤
          ((E.powersetCard k).card : ℝ) * R := by
        rcases Nat.eq_zero_or_pos k with rfl | pos
        · simpa [hzero] using hR
        have hc : 0 < ((E.powersetCard k).card : ℝ) := by
          rw [card_powersetCard]
          exact_mod_cast Nat.choose_pos hk
        have raw := (div_lt_iff₀ (mul_pos hc hW)).mp (bad k pos hk sparse)
        have scale : (1 + d / 2) * W ≤ R := by
          unfold R
          nlinarith [mul_le_mul_of_nonneg_left hbase hd.le]
        exact raw.le.trans (by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left scale hc.le)
      refine (mul_le_mul_of_nonneg_left low hD.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have big : D ≤ k := (not_le.mp sparse).le
      have ub := sum_le_card_nsmul (E.powersetCard k) f T (fun S _ => hmax S)
      rw [nsmul_eq_mul] at ub
      refine (mul_le_mul_of_nonneg_left ub hD.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right big hT.le).trans (le_add_of_nonneg_left (by positivity)))
        (by positivity)
  have h := (mul_le_mul_of_nonneg_left high hD.le).trans
    (envelope E p D R T f hp hp1 bound)
  have u := mul_le_mul_of_nonneg_right hsmall (mul_pos hm hT).le
  have z := mul_pos (mul_pos he hd) (mul_pos hm hT)
  unfold D R at h
  linarith

/-- The all-open configuration crosses along the bottom row. -/
lemma positive_crossings (w h : ℕ) :
    0 < (((grid w h).edgeFinset.powerset.filter Crosses).card : ℝ) := by
  classical
  let ω := (grid w h).edgeFinset
  have path (i : ℕ) (hi : i ≤ w) :
      (openGraph ω).Reachable (0, 0) (⟨i, by omega⟩, 0) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih =>
      have adj : (grid w h).Adj (⟨i, by omega⟩, 0) (⟨i+1, by omega⟩, 0) := by
        change Nat.dist i (i+1) + Nat.dist 0 0 = 1
        unfold Nat.dist
        omega
      have edge : (openGraph ω).Adj (⟨i, by omega⟩, 0) (⟨i+1, by omega⟩, 0) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr adj, adj.ne⟩
      exact (ih (by omega)).trans edge.reachable
  have hc : Crosses ω := ⟨_, _, rfl, rfl, path w le_rfl⟩
  exact_mod_cast card_pos.mpr ⟨ω, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hc⟩⟩

/-- A fair bit on a bond can be complemented in either direction without
changing the crossing count. The proof compares the two possible tails
with the vertices already reachable before the bond is enabled. -/
lemma switch_pair {V : Type} (L R : V → Prop) (u v : V)
    (base A B C : V → V → Prop) (flip : V → V → Prop)
    (ha : base ≤ A) (hb : base ≤ B) (hc : base ≤ C)
    (away : ∀ x y, s(x,y) ≠ s(u,v) →
      (A x y ↔ base x y) ∧ (B x y ↔ base x y) ∧ (C x y ↔ base x y))
    (here : ∀ x y, s(x,y) = s(u,v) →
      (flip x y → (B x y ↔ A x y) ∧ (C x y ↔ base x y)) ∧
      (¬ flip x y → (B x y ↔ base x y) ∧ (C x y ↔ A x y))) :
    let score := fun (G : V → V → Prop) =>
      if ∃ l r, L l ∧ R r ∧ Relation.ReflTransGen G l r then (1 : ℕ) else 0
    score base + score A = score B + score C := by
  intro score
  let reach := fun (G : V → V → Prop) (x : V) =>
    ∃ l, L l ∧ Relation.ReflTransGen G l x
  have eqScore (X Y : V → V → Prop) (h : ∀ z, reach X z ↔ reach Y z) :
      score X = score Y := by
    have iff : (∃ l r, L l ∧ R r ∧ Relation.ReflTransGen X l r) ↔
        (∃ l r, L l ∧ R r ∧ Relation.ReflTransGen Y l r) := by
      constructor
      · rintro ⟨l,r,hl,hr,path⟩
        obtain ⟨l',hl',path'⟩ := (h r).mp ⟨l,hl,path⟩
        exact ⟨l',r,hl',hr,path'⟩
      · rintro ⟨l,r,hl,hr,path⟩
        obtain ⟨l',hl',path'⟩ := (h r).mpr ⟨l,hl,path⟩
        exact ⟨l',r,hl',hr,path'⟩
    simp only [score, iff]
  have transfer (X Y : V → V → Prop)
      (step : ∀ x y, reach Y x → X x y → reach Y y) :
      ∀ z, reach X z → reach Y z := by
    rintro z ⟨l, hl, path⟩
    induction path with
    | refl => exact ⟨l,hl,.refl⟩
    | tail _ e ih => exact step _ _ ih e
  have keep (X Y : V → V → Prop) (low : base ≤ Y)
      (same : ∀ x y, ¬ reach base y → (X x y ↔ Y x y)) :
      ∀ z, reach X z → reach Y z := by
    apply transfer
    intro x y hx e
    by_cases h : reach base y
    · obtain ⟨l,hl,p⟩ := h
      exact ⟨l,hl,Relation.ReflTransGen.mono low _ _ p⟩
    obtain ⟨l,hl,p⟩ := hx
    exact ⟨l,hl,p.tail ((same x y h).mp e)⟩
  have same (X Y : V → V → Prop) (lx : base ≤ X) (ly : base ≤ Y)
      (hh : ∀ x y, ¬ reach base y → (X x y ↔ Y x y)) : score X = score Y :=
    eqScore _ _ fun z => ⟨keep X Y ly hh z, keep Y X lx (fun x y h => (hh x y h).symm) z⟩
  by_cases live : reach base u ∨ reach base v
  · obtain ⟨x,y,hx,he⟩ : ∃ x y, reach base x ∧ s(x,y) = s(u,v) := by
      rcases live with h|h
      · exact ⟨u,v,h,rfl⟩
      · exact ⟨v,u,h,Sym2.eq_swap⟩
    have only (i j : V) (hj : ¬ reach base j) (e : s(i,j) = s(u,v)) :
        i = x ∧ j = y := by
      rcases Sym2.eq_iff.mp (e.trans he.symm) with h | ⟨_, rfl⟩
      · exact h
      · contradiction
    by_cases f : flip x y
    · have matchings (i j : V) (hj : ¬ reach base j) :
          (B i j ↔ A i j) ∧ (C i j ↔ base i j) := by
        by_cases e : s(i,j) = s(u,v)
        · obtain ⟨rfl,rfl⟩ := only i j hj e
          exact (here _ _ e).1 f
        exact ⟨(away i j e).2.1.trans (away i j e).1.symm, (away i j e).2.2⟩
      rw [same B A hb ha (fun i j h => (matchings i j h).1),
        same C base hc le_rfl (fun i j h => (matchings i j h).2), add_comm]
    · have matchings (i j : V) (hj : ¬ reach base j) :
          (B i j ↔ base i j) ∧ (C i j ↔ A i j) := by
        by_cases e : s(i,j) = s(u,v)
        · obtain ⟨rfl,rfl⟩ := only i j hj e
          exact (here _ _ e).2 f
        exact ⟨(away i j e).2.1, (away i j e).2.2.trans (away i j e).1.symm⟩
      rw [same B base hb le_rfl (fun i j h => (matchings i j h).1),
        same C A hc ha (fun i j h => (matchings i j h).2)]
  · have dead (X : V → V → Prop) (low : base ≤ X)
        (h : ∀ i j, s(i,j) ≠ s(u,v) → (X i j ↔ base i j)) : score X = score base := by
      apply eqScore
      intro z
      constructor
      · refine transfer X base ?_ z
        intro i j hi e
        have ne : s(i,j) ≠ s(u,v) := by
          intro eq
          rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
          · exact live (.inl hi)
          · exact live (.inr hi)
        obtain ⟨l,hl,p⟩ := hi
        exact ⟨l,hl,p.tail ((h i j ne).mp e)⟩
      · rintro ⟨l,hl,p⟩
        exact ⟨l,hl,Relation.ReflTransGen.mono low _ _ p⟩
    rw [dead A ha (fun i j h => (away i j h).1), dead B hb (fun i j h => (away i j h).2.1),
      dead C hc (fun i j h => (away i j h).2.2)]

/-- Switch any set of bonds, including in the presence of forbidden
directions and additional deterministic arcs. -/
lemma switch_all {V : Type} (L R : V → Prop) (E : Finset (Sym2 V))
    (allow forced flip : V → V → Prop) :
    let graph := fun (T ω : Finset (Sym2 V)) (x y : V) =>
      ((s(x,y) ∈ ω ↔ ¬ (s(x,y) ∈ T ∧ flip x y)) ∧ allow x y) ∨ forced x y
    let win := fun (T ω : Finset (Sym2 V)) =>
      ∃ l r, L l ∧ R r ∧ Relation.ReflTransGen (graph T ω) l r
    ∀ T ⊆ E, (E.powerset.filter (win T)).card = (E.powerset.filter (win ∅)).card := by
  intro graph win T
  induction T using Finset.induction_on with
  | empty => exact fun _ => rfl
  | @insert e T he ih =>
    intro sub
    obtain ⟨mem,sub'⟩ := insert_subset_iff.mp sub
    refine Eq.trans ?_ (ih sub')
    let score := fun (T ω : Finset (Sym2 V)) => if win T ω then (1 : ℕ) else 0
    have sum (U : Finset (Sym2 V)) :
        (E.powerset.filter (win U)).card = ∑ ω ∈ (insert e (E.erase e)).powerset, score U ω := by
      simp [score, insert_erase mem]
    rw [sum, sum, sum_powerset_insert (notMem_erase _ _), sum_powerset_insert (notMem_erase _ _),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω hω => ?_
    have no : e ∉ ω := fun h => notMem_erase _ _ (mem_powerset.mp hω h)
    induction e using Sym2.inductionOn with
    | _ u v =>
      symm
      apply switch_pair L R u v (graph T ω) (graph T (insert s(u,v) ω))
        (graph (insert s(u,v) T) ω) (graph (insert s(u,v) T) (insert s(u,v) ω)) flip
      · intro i j h
        by_cases e : s(i,j) = s(u,v) <;> simp [graph, e, he, no] at h ⊢ <;> tauto
      · intro i j h
        by_cases e : s(i,j) = s(u,v) <;> simp [graph, e, he, no] at h ⊢ <;> tauto
      · intro i j h
        by_cases e : s(i,j) = s(u,v) <;> simp [graph, e, he, no] at h ⊢ <;> tauto
      · intro i j ne
        simp [graph, ne]
      · intro i j eq
        by_cases h : flip i j <;> simp [graph, eq, he, no, h]

lemma filter_ext {X : Type} {s : Finset X} {p q : X → Prop}
    {i : DecidablePred p} {j : DecidablePred q} (eq : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter X p i s = @Finset.filter X q j s := by
  let _ := i
  let _ := j
  exact filter_congr eq

/-- With any prescribed pins, the count is unchanged if every remaining
bond is independently oriented instead of independently opened. -/
lemma orientation (w h : ℕ) (S : Finset (Vertex w h × Vertex w h))
    (E : Finset (Sym2 (Vertex w h))) (hE : ∀ x y, s(x,y) ∈ E ↔ (grid w h).Adj x y) :
    let states := E.powerset
    let event := fun (G : Vertex w h → Vertex w h → Prop) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧ Relation.ReflTransGen G l r
    (states.filter fun ω => event (fun u v =>
      ((grid w h).Adj u v ∧ (s(u,v) ∈ ω ↔ u.1.val + u.2.val ≤ v.1.val + v.2.val) ∧
        (v,u) ∉ S) ∨ (u,v) ∈ S)).card =
    (states.filter fun ω => event (fun u v =>
      ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S)).card := by
  intro states event
  let rev := fun (x y : Vertex w h) => y.1.val + y.2.val < x.1.val + x.2.val
  have hswitch := switch_all (V := Vertex w h) (fun x => x.1.val = 0) (fun x => x.1.val = w) E
      (fun x y => (grid w h).Adj x y ∧ (y,x) ∉ S) (fun x y => (x,y) ∈ S)
      rev E (Subset.refl _)
  dsimp only at hswitch
  refine Eq.trans ?_ (hswitch.trans ?_)
  · apply congrArg Finset.card
    refine filter_ext ?_
    intro ω _
    refine iff_of_eq (congrArg event ?_)
    funext x y
    by_cases hxy : (grid w h).Adj x y
    · have hx : s(x,y) ∈ E := (hE x y).mpr hxy
      simp [rev, hx, hxy]
    · simp [hxy]
  · apply congrArg Finset.card
    refine filter_ext ?_
    intro ω hω
    refine iff_of_eq (congrArg event ?_)
    funext x y
    by_cases hx : s(x,y) ∈ ω
    · have hxy : (grid w h).Adj x y := (hE x y).mp (mem_powerset.mp hω hx)
      simp [hx, hxy, openGraph, SimpleGraph.fromEdgeSet_adj, hxy.ne]
    · simp [hx, openGraph, SimpleGraph.fromEdgeSet_adj]

theorem main : H1 → H2 → OMA.R_mo_109537_R2.H2 := by
  intro baseline independent
  unfold OMA.R_mo_109537_R2.H2
  intro volume boost a ha
  obtain ⟨d, hd, rates⟩ := independent a ha
  refine ⟨Real.log (1 + d / 2), Real.log_pos (by linarith), ?_⟩
  intro ε he
  obtain ⟨p, hp, hp1, hsmall, high⟩ := rates (ε * d / 4) (by positivity)
  filter_upwards [baseline a ha, high] with n hb hi
  let w := ⌊a * (n : ℝ)⌋₊
  let states := (grid w n).edgeFinset.powerset
  let east := (univ ×ˢ univ : Finset (Vertex w n × Vertex w n)).filter
    (fun e => (grid w n).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
  let hit := fun (ω : Configuration w n) (S : Finset (Vertex w n × Vertex w n)) =>
    ∃ l r : Vertex w n, l.1.val = 0 ∧ r.1.val = w ∧
      Relation.ReflTransGen (fun u v =>
        ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
  let f := fun S => ((states.filter fun ω => hit ω S).card : ℝ)
  have zero : f ∅ = ((states.filter Crosses).card : ℝ) := by
    have eq : (fun ω : Configuration w n => hit ω ∅) = Crosses := by
      funext ω
      simp [hit, Crosses, SimpleGraph.reachable_iff_reflTransGen]
    unfold f
    simp only [eq]
  have ub (S) : f S ≤ (states.card : ℝ) := by
    unfold f
    exact_mod_cast card_le_card (filter_subset (fun ω => hit ω S) states)
  rw [Real.exp_log (by linarith : 0 < 1 + d / 2)]
  exact extract_layer east f hd he hp.le hp1 hsmall (positive_crossings w n) hb zero ub
    (hi.trans_eq (sum_congr rfl fun S _ =>
      congrArg (fun t : ℕ => p ^ S.card * (1-p) ^ (east.card - S.card) * (t : ℝ))
        (orientation w n S (grid w n).edgeFinset (fun _ _ => SimpleGraph.mem_edgeFinset))))


end OMA.R_mo_109537_R2_H2_R1
