import OMAReductions.R_oeis_a395528_R1

-- Credit: @kumagi
/-!
# Square orders and connected cores for graph burning

Source: https://oeis.org/A395528. The degree-two threshold is motivated
by https://arxiv.org/abs/2509.03144. The counting argument below is
adapted from @manolosake (see source link near the counting lemma).

A spanning tree of a blow-up of a connected graph projects onto the
original graph without increasing distances. It therefore suffices to
consider square orders. After `a` early fires, `t` further fires can handle
a connected core of size at most t² by induction. Reserving the last r
rounds lets those same fires reach its whole r-neighborhood.
-/

namespace OMA.R_oeis_a395528_R1_H2_R2
open OMA.S_oeis_a395528 SimpleGraph

/-- Square orders in the few-degree-two regime. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ G : Tree (k*k),
    Nat.card {v // Nat.card (G.1.neighborSet v) = 2} < k →
    ∃ x : Fin k → Fin (k*k), IsBurningSequence G.1 x

/-- Remaining square orders. No initial fires and smaller connected core,
even allowing extra rounds for spread, suffice to cover this tree. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∀ G : Tree (k*k),
    k ≤ Nat.card {v // Nat.card (G.1.neighborSet v) = 2} →
    (∀ a t r : ℕ, a+t+r = k → 0 < t → t < k →
      ∀ S : Set (Fin (k*k)), (G.1.induce S).Connected → Nat.card S ≤ t*t →
      ∀ y : Fin a → Fin (k*k), ∃ v : Fin (k*k),
        (∀ i, k ≤ G.1.dist (y i) v + i.val) ∧ ∀ u : S, r < G.1.dist u.val v) →
    ∃ x : Fin k → Fin (k*k), IsBurningSequence G.1 x

theorem shorten {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (c : G.Connected) (d : H.Connected) (f : V → W)
    (edge : ∀ {x y}, G.Adj x y → H.dist (f x) (f y) ≤ 1) (u v : V) :
    H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have tri : H.dist (f x) (f z) ≤ H.dist (f x) (f y) + H.dist (f y) (f z) :=
      d.dist_triangle
    rw [SimpleGraph.Walk.length_cons]
    have := edge h
    omega

theorem pad {V : Type} {G : SimpleGraph V} (c : G.Connected) {m : ℕ}
    (s : V → Fin m) (p : Fin m → V) (ps : Function.LeftInverse p s) :
    ∃ T : Tree m, ∀ u v : Fin m, G.dist (p u) (p v) ≤ T.1.dist u v := by
  let H : SimpleGraph (Fin m) := {
    Adj := fun u v => u ≠ v ∧ (p u = p v ∨ G.Adj (p u) (p v))
    symm := ⟨fun u v h => ⟨Ne.symm h.1,h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let e : G →g H := {
    toFun := s
    map_rel' := by
      intro u v h
      exact ⟨fun hs => h.ne (ps.injective hs),Or.inr (by rw [ps u,ps v]; exact h)⟩ }
  have same (i : Fin m) : H.Reachable i (s (p i)) := by
    by_cases h : i = s (p i)
    · exact h ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := H) ⟨h,Or.inl (ps _).symm⟩
  have conn : H.Connected := by
    let _ := c.nonempty.map s
    constructor
    intro i j
    exact (same i).trans (((c (p i) (p j)).map e).trans (same j).symm)
  obtain ⟨T,hT,tree⟩ := conn.exists_isTree_le
  refine ⟨⟨T,tree⟩, shorten tree.connected c p ?_⟩
  intro u v h
  rcases (hT h).2 with h | h
  · rw [h, dist_self]; omega
  · exact (dist_eq_one_iff_adj.mpr h).le

/-- A uniform statement at a square order transfers to smaller connected graphs. -/
theorem down {k : ℕ} (square : ∀ T : Tree (k*k),
    ∃ x : Fin k → Fin (k*k), IsBurningSequence T.1 x)
    {V : Type} [Finite V] (G : SimpleGraph V) (c : G.Connected) (sz : Nat.card V ≤ k*k) :
    ∃ y : Fin k → V, IsBurningSequence G y := by
  classical
  let _ := c.nonempty
  let _ := Fintype.ofFinite V
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin (k*k)) by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact sz)
  let p := Function.invFun s
  have ps : Function.LeftInverse p s := Function.leftInverse_invFun s.injective
  obtain ⟨T,hT⟩ := pad c s p ps
  obtain ⟨x,hx⟩ := square T
  refine ⟨fun i => p (x i), ?_⟩
  intro v
  obtain ⟨i,_,ht⟩ := hx (s v)
  have h := hT (x i) (s v)
  rw [ps v] at h
  exact ⟨i,c _ _,lt_of_le_of_lt (Nat.add_le_add_right h _) ht⟩

/-- Start at y, follow the core schedule, and let the last r rounds
spread its fires. The unused ignitions may be placed arbitrarily. -/
theorem extend_core {V : Type} {G : SimpleGraph V} (c : G.Connected)
    {k a t r : ℕ} (budget : a+t+r = k) (S : Set V) (hc : (G.induce S).Connected)
    (y : Fin a → V) (z : Fin t → S) (hz : IsBurningSequence (G.induce S) z)
    (covers : ∀ v : V, (∃ i, G.dist (y i) v + i.val < k) ∨
      ∃ u : S, G.dist u.val v ≤ r) :
    ∃ x : Fin k → V, IsBurningSequence G x := by
  classical
  let w := Classical.choice c.nonempty
  let x (i : Fin k) := if h : i.val < a then y ⟨i.val,h⟩
    else if h' : i.val-a < t then (z ⟨i.val-a,h'⟩).val else w
  have sub (u v : S) : G.dist u.val v.val ≤ (G.induce S).dist u v := by
    apply shorten hc c (fun s : S => s.val)
    intro i j h
    exact (dist_eq_one_iff_adj.mpr (show G.Adj i.val j.val from h)).le
  refine ⟨x, ?_⟩
  intro v
  rcases covers v with ⟨i,hi⟩ | ⟨u,hu⟩
  · let j : Fin k := ⟨i.val, by omega⟩
    have e : x j = y i := by simp [x,j,i.isLt]
    exact ⟨j,c _ _,by rw [e]; exact hi⟩
  · obtain ⟨i,_,hi⟩ := hz u
    let j : Fin k := ⟨a+i.val, by omega⟩
    have e : x j = (z i).val := by
      simp [x,j, Nat.not_lt.mpr (Nat.le_add_right a i.val), i.isLt]
    refine ⟨j,c _ _,?_⟩
    rw [e]
    have tri : G.dist (z i).val v ≤ G.dist (z i).val u.val + G.dist u.val v := c.dist_triangle
    have := sub (z i) u
    change G.dist (z i).val v + (a+i.val) < k
    omega

theorem burn (few : H1) (many : H2) (k : ℕ) (hk : 0 < k) :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected → Nat.card V ≤ k*k →
      ∃ x : Fin k → V, IsBurningSequence G x := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V fin G c sz
    apply down _ G c sz
    intro T
    by_cases h : Nat.card {v // Nat.card (T.1.neighborSet v) = 2} < k
    · exact few k hk T h
    by_contra bad
    apply bad
    apply many k hk T (le_of_not_gt h)
    intro a t r budget ht lt S hc size y
    by_contra! cover
    obtain ⟨z,hz⟩ := ih t lt ht S (T.1.induce S) hc size
    apply bad
    apply extend_core T.2.connected budget S hc y z hz
    intro v
    by_cases h : ∃ i, T.1.dist (y i) v + i.val < k
    · exact Or.inl h
    push Not at h
    exact Or.inr (cover v h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a395528.R1.H2.R1.H1.lean (@manolosake)
private theorem carry {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {x : Fin k → V} (hx : IsBurningSequence G x) :
    IsBurningSequence H (fun i => e (x i)) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  obtain ⟨i, reach, time⟩ := hx v
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  have shorten : H.dist (e (x i)) (e v) ≤ G.dist (x i) v := by
    change H.dist (e.toHom (x i)) (e.toHom v) ≤ G.dist (x i) v
    simpa only [SimpleGraph.Walk.length_map, hp] using SimpleGraph.dist_le (p.map e.toHom)
  exact ⟨i, SimpleGraph.Iso.reachable_iff.mpr reach,
    lt_of_le_of_lt (Nat.add_le_add_right shorten i.val) time⟩

private theorem iso_number {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : burningNumber G = burningNumber H := by
  unfold burningNumber
  congr 1
  ext k
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, carry e hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, carry e.symm hx⟩

private theorem positive_number {n : ℕ} (hn : 0 < n) (G : Tree n) : 0 < burningNumber G.1 := by
  have from_all : IsBurningSequence G.1 (id : Fin n → Fin n) := by
    intro v
    exact ⟨v, G.2.connected _ _, by simp⟩
  have achieved : ∃ x : Fin (burningNumber G.1) → Fin n, IsBurningSequence G.1 x :=
    Nat.sInf_mem (s := {k : ℕ | ∃ x : Fin k → Fin n, IsBurningSequence G.1 x}) ⟨n, id, from_all⟩
  obtain ⟨x, hx⟩ := achieved
  obtain ⟨i, _, _⟩ := hx ⟨0, hn⟩
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

theorem counts (n B : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.Icc 1 B, T n k) = Nat.card (UnlabeledTree n) ↔
      ∀ G : Tree n, burningNumber G.1 ≤ B := by
  classical
  let _ : Fintype (UnlabeledTree n) := Fintype.ofFinite _
  let classNumber : UnlabeledTree n → ℕ :=
    Quot.lift (fun G : Tree n => burningNumber G.1) (fun _ _ ⟨e⟩ => iso_number e)

  have represents (c : UnlabeledTree n) (P : ℕ → Prop) :
      (∃ G : Tree n, Quot.mk _ G = c ∧ P (burningNumber G.1)) ↔ P (classNumber c) := by
    constructor
    · rintro ⟨G, rfl, h⟩
      exact h
    · induction c using Quot.inductionOn with
      | h G => exact fun h => ⟨G, rfl, h⟩
  have count (P : ℕ → Prop) [D : DecidablePred (fun c => P (classNumber c))] :
      Nat.card {c : UnlabeledTree n // ∃ G : Tree n, Quot.mk _ G = c ∧ P (burningNumber G.1)} =
      (@Finset.filter _ (fun c => P (classNumber c)) D Finset.univ).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun c => represents c P)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  have positive (c : UnlabeledTree n) : 0 < classNumber c := by
    induction c using Quot.inductionOn with
    | h G => exact positive_number hn G
  have sum : (∑ k ∈ Finset.Icc 1 B, T n k) =
      (Finset.univ.filter fun c => classNumber c ≤ B).card := by
    calc
      ∑ k ∈ Finset.Icc 1 B, T n k =
          ∑ k ∈ Finset.Icc 1 B, (Finset.univ.filter fun c => classNumber c = k).card := by
        apply Finset.sum_congr rfl
        intro k _
        simpa only [T] using count (· = k)
      _ = (Finset.univ.filter fun c => classNumber c ∈ Finset.Icc 1 B).card :=
        Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Icc 1 B) (classNumber)
      _ = (Finset.univ.filter fun c => classNumber c ≤ B).card := by
        congr 1
        apply Finset.filter_congr
        intro c _
        exact Finset.mem_Icc.trans ⟨And.right, fun h => ⟨positive c, h⟩⟩
  rw [sum, Nat.card_eq_fintype_card, ← Finset.card_univ]
  constructor
  · intro eq G
    have full := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) eq.ge
    have mem : Quot.mk _ G ∈ Finset.univ.filter (fun c => classNumber c ≤ B) :=
      full.symm ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp mem).2
  · intro h
    have all (c : UnlabeledTree n) : classNumber c ≤ B := by
      induction c using Quot.inductionOn with
      | h G => exact h G
    rw [Finset.filter_true_of_mem (fun c _ => all c)]

/-- Both remaining statements are necessary as well as jointly sufficient. -/
theorem necessary (h : OMA.R_oeis_a395528_R1.H2) : H1 ∧ H2 := by
  have sq (k : ℕ) (hk : 0 < k) (G : Tree (k*k)) :
      ∃ x : Fin k → Fin (k*k), IsBurningSequence G.1 x := by
    have hp := Nat.mul_pos hk hk
    have upper := (counts _ _ hp).mp (h (k*k) hp) G
    have lt : Nat.sqrt (k*k-1) < k := by
      by_contra! neg
      have := Nat.le_sqrt.mp neg
      omega
    have from_all : IsBurningSequence G.1 (id : Fin (k*k) → Fin (k*k)) := by
      intro v
      exact ⟨v, G.2.connected _ _, by simp⟩
    have achieved : ∃ x : Fin (burningNumber G.1) → Fin (k*k), IsBurningSequence G.1 x :=
      Nat.sInf_mem (s := {j : ℕ | ∃ x : Fin j → Fin (k*k), IsBurningSequence G.1 x})
        ⟨k*k, id, from_all⟩
    obtain ⟨x,hx⟩ := achieved
    have le : burningNumber G.1 ≤ k := by omega
    refine ⟨fun i => if hi : i.val < burningNumber G.1 then x ⟨i.val,hi⟩ else ⟨0,hp⟩, ?_⟩
    intro v
    obtain ⟨i,hi,dist⟩ := hx v
    refine ⟨i.castLE le, ?_⟩
    simp only [Fin.val_castLE, dif_pos i.isLt, Fin.eta]
    exact ⟨hi, lt_of_lt_of_le dist le⟩
  exact ⟨fun k hk G _ => sq k hk G, fun k hk G _ _ => sq k hk G⟩

theorem main : H1 → H2 → OMA.R_oeis_a395528_R1.H2 := by
  intro few many n hn
  let k := Nat.sqrt (n-1)+1
  apply (counts n k hn).mpr
  intro G
  have size : Nat.card (Fin n) ≤ k*k := by
    rw [Nat.card_fin]
    have l : n-1 < k*k := Nat.lt_succ_sqrt _
    omega
  obtain ⟨x,hx⟩ := burn few many k (by unfold k; omega) (Fin n) G.1 G.2.connected size
  exact Nat.sInf_le (show k ∈ {j : ℕ | ∃ x : Fin j → Fin n, IsBurningSequence G.1 x} from ⟨x,hx⟩)


end OMA.R_oeis_a395528_R1_H2_R2
