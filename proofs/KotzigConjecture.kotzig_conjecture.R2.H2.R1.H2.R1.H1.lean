import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1

/-!
# A cyclic labeling for the remaining radius-three trees

@TheBeems's parent reduction (#285934, desk note 2192808) assigns successive
blocks of lengths to spiders, with the longest legs first. We allow arbitrary
branching. In the first layer, give priority to the image of the grandparent
map from the third layer. In the next two layers, order vertices by their
parents' labels, including ties, as in the sorted leaf extension of
@perturbedmuffin's Kotzig R2. We also use that reduction's
`cyclic_cover_of_positive` for the reversal step.

If the layer sizes are k,l,q then at most q grandparents need priority.
Hence every second-layer vertex with a child has label at most q+k+l=n.
This lets us add the last block of lengths without exceeding 2n.
The construction works for every tree of depth at most three from the
chosen centre, so the remaining hypotheses of the step are not needed.

The mathematical result also follows from C. Barrientos and S. Minion,
*New Advances in Kotzig's Conjecture* (2019), Corollary 2.7,
https://doi.org/10.33401/fujma.563563. Our construction uses the three
layers directly and requires no graceful labeling of the pruned tree.
For an earlier sorted extension from a graceful base, see R. Štefanec,
*σ-valuation of trees* (2009), Theorem 3.1.
-/

namespace KotzigThreeLayers

open SimpleGraph

variable {A B C V : Type}

/-- Increasing enumeration of a finite type by an integer key. -/
private lemma order_by [Fintype A] (w : A → ℕ) :
    ∃ e : Fin (Fintype.card A) ≃ A, Monotone (w ∘ e) := by
  let a := (Fintype.equivFin A).symm
  exact ⟨(Tuple.sort (w ∘ a)).trans a, Tuple.monotone_sort (w ∘ a)⟩

/-- Put the image of the grandparent map first, even when many leaves
share the same grandparent: everything up to a grandparent lies in the
image, which has at most `card C` elements. -/
private lemma rank_grandparents [Fintype A] [Fintype C] (grand : C → A) :
    ∃ e : A ≃ Fin (Fintype.card A), ∀ z, (e (grand z)).val < Fintype.card C := by
  classical
  obtain ⟨e, he⟩ := order_by fun a => if a ∈ Set.range grand then 0 else 1
  refine ⟨e.symm, fun z => ?_⟩
  have := Finset.card_le_card_of_injOn e (s := .Iic (e.symm (grand z)))
    (t := Finset.univ.image grand) (fun j hj => by simpa using he (Finset.mem_Iic.1 hj))
    e.injective.injOn
  simpa using this.trans Finset.card_image_le

/-- Assign a consecutive block of lengths in order of increasing parent label. -/
private lemma next_layer [Fintype B] (k : ℕ) (a : A → ℕ) (p : B → A) :
    ∃ b : B → ℕ, Function.Injective b ∧
      (∀ y, a (p y) + k < b y ∧ b y ≤ a (p y) + k + Fintype.card B) ∧
      ∀ d : ℕ, k < d → d ≤ k + Fintype.card B → ∃ y, a (p y) + d = b y := by
  obtain ⟨e, he⟩ := order_by (a ∘ p)
  let f (i : Fin _) := a (p (e i)) + k + (i.val + 1)
  have hf : StrictMono f := fun i j h => by
    have : a (p (e i)) ≤ a (p (e j)) := he h.le
    have : i.val < j.val := h
    simp only [f]
    omega
  refine ⟨f ∘ e.symm, hf.injective.comp e.symm.injective, fun y => ?_,
    fun d _ _ => ⟨e ⟨d - k - 1, by omega⟩, ?_⟩⟩
  · have := (e.symm y).isLt
    simp only [f, Function.comp_apply, Equiv.apply_symm_apply]
    omega
  · simp only [f, Function.comp_apply, Equiv.symm_apply_apply]
    omega

/-- Positive lengths on an abstract depth-three tree, expressed by its
vertex partition and the two parent maps. The labels of the root, the
first, second and third layers lie in `{0}`, `(0, k]`, `(k, 2k+l]` and
`(2k+l, 2n]`. -/
private lemma assign_labels [Fintype A] [Fintype B] [Fintype C] {k l q n : ℕ}
    (hA : Fintype.card A = k) (hB : Fintype.card B = l) (hC : Fintype.card C = q)
    (T : SimpleGraph V) (s : ((Unit ⊕ A) ⊕ B) ⊕ C ≃ V) (p : B → A) (r : C → B)
    (h₁ : ∀ x, T.Adj (s (.inl (.inl (.inl ())))) (s (.inl (.inl (.inr x)))))
    (h₂ : ∀ y, T.Adj (s (.inl (.inl (.inr (p y))))) (s (.inl (.inr y))))
    (h₃ : ∀ z, T.Adj (s (.inl (.inr (r z)))) (s (.inr z))) (hsize : k + l + q = n) :
    ∃ g : V ↪ Fin (2 * n + 1), ∀ d : ℕ, 0 < d → d ≤ n →
      ∃ u v, T.Adj u v ∧ (g u).val + d = (g v).val := by
  obtain ⟨e, he⟩ := rank_grandparents (p ∘ r)
  let a (x : A) := (e x).val + 1
  have ia : Function.Injective a := fun _ _ h => e.injective (Fin.ext (Nat.add_right_cancel h))
  have ba (x : A) : 0 < a x ∧ a x ≤ k := ⟨Nat.succ_pos _, (e x).isLt.trans_le hA.le⟩
  obtain ⟨b, ib, hb, covB⟩ := next_layer k a p
  have bb (y : B) : k < b y ∧ b y ≤ 2 * k + l := by
    have := hb y
    have := ba (p y)
    omega
  obtain ⟨c, ic, hc, covC⟩ := next_layer (k + l) b r
  have bc (z : C) : 2 * k + l < c z ∧ c z ≤ 2 * n := by
    have := hc z
    have := hb (r z)
    have : a (p (r z)) ≤ q := (he z).trans_le hC.le
    have := bb (r z)
    omega
  let R := Sum.elim (fun _ : Unit => 0) a
  let R' := Sum.elim R b
  let raw := Sum.elim R' c
  have hR : ∀ v, R v ≤ k := Sum.forall.2 ⟨fun _ => k.zero_le, fun x => (ba x).2⟩
  have hR' : ∀ v, R' v ≤ 2 * k + l :=
    Sum.forall.2 ⟨fun v => (hR v).trans (by omega), fun y => (bb y).2⟩
  have hraw : ∀ v, raw v ≤ 2 * n :=
    Sum.forall.2 ⟨fun v => (hR' v).trans (by omega), fun z => (bc z).2⟩
  have inj : raw.Injective :=
    ((Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim _ _) ia
      fun _ x => (ba x).1.ne).sumElim ib fun v y => ((hR v).trans_lt (bb y).1).ne).sumElim ic
        fun v z => ((hR' v).trans_lt (bc z).1).ne
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨raw (s.symm v), Nat.lt_succ_of_le (hraw _)⟩,
      fun _ _ h => s.symm.injective (inj (congrArg Fin.val h))⟩
  have val (v) : (g (s v)).val = raw v := congrArg raw (s.symm_apply_apply v)
  refine ⟨g, fun d hd hdn => ?_⟩
  by_cases hsmall : d ≤ k
  · obtain ⟨x, hx⟩ := e.surjective ⟨d - 1, by omega⟩
    have : (e x).val = d - 1 := congrArg Fin.val hx
    refine ⟨_, _, h₁ x, ?_⟩
    rw [val, val]
    show 0 + d = (e x).val + 1
    omega
  by_cases hmid : d ≤ k + l
  · obtain ⟨y, hy⟩ := covB d (by omega) (by omega)
    exact ⟨_, _, h₂ y, by rw [val, val]; exact hy⟩
  · obtain ⟨z, hz⟩ := covC d (by omega) (by omega)
    exact ⟨_, _, h₃ z, by rw [val, val]; exact hz⟩

/-- A vertex at distance `d + 1` from `c` has a neighbour at distance `d`. -/
private lemma parent {T : SimpleGraph V} (ht : T.Connected) {c x : V} {d : ℕ}
    (hx : T.dist c x = d + 1) : ∃ y : {y // T.dist c y = d}, T.Adj y x := by
  obtain ⟨_ | ⟨hxy, u⟩, hw⟩ := ht.exists_walk_length_eq_dist x c
  · simp at hx
  · rw [dist_comm, Walk.length_cons] at hw
    have := (dist_le u.reverse).trans_eq u.length_reverse
    have := hxy.diff_dist_adj (u := c)
    exact ⟨⟨_, by omega⟩, hxy.symm⟩

/-- Partition by distance from the given centre. -/
private lemma layers [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)
    (c : V) (hr : ∀ v, T.dist c v ≤ 3) (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ g : V ↪ Fin (2 * n + 1), ∀ d : ℕ, 0 < d → d ≤ n →
      ∃ u v, T.Adj u v ∧ (g u).val + d = (g v).val := by
  classical
  let L (i : ℕ) := {v : V // T.dist c v = i}
  let encode (x : V) : ((Unit ⊕ L 1) ⊕ L 2) ⊕ L 3 :=
    if h : T.dist c x = 1 then .inl (.inl (.inr ⟨x, h⟩))
    else if h : T.dist c x = 2 then .inl (.inr ⟨x, h⟩)
    else if h : T.dist c x = 3 then .inr ⟨x, h⟩
    else .inl (.inl (.inl ()))
  let s : ((Unit ⊕ L 1) ⊕ L 2) ⊕ L 3 ≃ V :=
    ⟨Sum.elim (Sum.elim (Sum.elim (fun _ => c) (·.1)) (·.1)) (·.1), encode,
      by rintro (((⟨⟩ | ⟨x, h⟩) | ⟨x, h⟩) | ⟨x, h⟩) <;> simp [encode, *, -dist_eq_one_iff_adj],
      fun v => by
        have := hr v
        unfold encode
        split_ifs <;> first | rfl | exact ht.connected.dist_eq_zero_iff.1 (by omega : T.dist c v = 0)⟩
  choose p hp using fun y : L 2 => parent ht.connected y.2
  choose r hr' using fun z : L 3 => parent ht.connected z.2
  have hv := ht.card_edgeFinset
  rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at hv
  have hc := Fintype.card_congr s
  simp only [Fintype.card_sum, Fintype.card_unit] at hc
  exact assign_labels rfl rfl rfl T s p r (fun x => dist_eq_one_iff_adj.mp x.2) hp hr' (by omega)

end KotzigThreeLayers

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro V _ T ht n hn _ _ _ ⟨c, hc⟩
  have := Fintype.ofFinite V
  exact (KotzigThreeLayers.layers T ht c hc n hn).imp fun g =>
    OMA.R_KotzigConjecture_kotzig_conjecture_R2.cyclic_cover_of_positive T n g
