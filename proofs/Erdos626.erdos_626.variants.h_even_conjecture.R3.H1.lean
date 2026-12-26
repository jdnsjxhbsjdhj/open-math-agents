import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R3

-- Step Erdos626.erdos_626.variants.h_even_conjecture.R3.H1
-- Credit: @sturdy4days

/-!
The rooted Moore bound for @Ethant35's reduction #369254. Compare the
base-two bound in Erdos626.erdos_626.parts.i.R1.H2 and the path count
in PR #278586, which uses a degree hypothesis of d + r. Here only one
neighbor per extension can be lost. We retain the actual initial degree
and sum all layers inside the prescribed finite set.
-/

namespace RootedMoore

open SimpleGraph Finset Classical

variable {V : Type*} {G : SimpleGraph V} {k d : ℕ}

/-- Two different paths of length at most k would exhibit a short cycle. -/
private lemma unique (hg : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (lp : p.length ≤ k) (lq : q.length ≤ k) : p = q := by
  by_contra ne
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact hg.not_ge ((egirth_le_length hc).trans (Nat.cast_le.mpr (by omega)))

/-- Any neighbor on the path to the root must be the very next vertex. -/
private lemma avoid (hg : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    {v r y : V} {p : G.Walk v r} (hp : p.IsPath) (lp : p.length < k)
    (h : G.Adj v y) (hne : y ≠ p.snd) : y ∉ p.support := by
  intro hy
  have eq := unique hg (hp.takeUntil hy) h.isPath_toWalk
    ((p.length_takeUntil_le_length hy).trans lp.le)
    (by rw [h.length_toWalk]; omega)
  apply hne
  rw [← Walk.snd_takeUntil h.ne.symm p hy, eq]
  rfl

/-- If the degree in T exceeds d everywhere, the Moore sum fits inside T. -/
theorem bound (hg : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (T : Finset V) {r : V} (hr : r ∈ T)
    (hd : ∀ v ∈ T, d < (T.filter (G.Adj v)).card) :
    1 + (T.filter (G.Adj r)).card * (∑ i ∈ range k, d ^ i) ≤ T.card := by
  let L := fun i : ℕ => T.filter fun v => ∃ p : G.Walk v r, p.IsPath ∧ p.length = i
  have grow (i : ℕ) (hi : i < k) : (L i).card * d ≤ (L (i+1)).card := by
    let E := fun v => (T.filter (G.Adj v)).filter fun y =>
      ∃ p : G.Walk v r, p.IsPath ∧ p.length = i ∧ y ∉ p.support
    have many (v : V) (hv : v ∈ L i) : d ≤ (E v).card := by
      obtain ⟨hvT, p, hp, lp⟩ := mem_filter.mp hv
      have sub : (T.filter (G.Adj v)).erase p.snd ⊆ E v := by
        intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨hy', p, hp, lp,
          avoid hg hp (by omega) (mem_filter.mp hy').2 hne⟩
      exact le_trans (by
        have h := hd v hvT
        have := pred_card_le_card_erase (s := T.filter (G.Adj v)) (a := p.snd)
        omega) (card_le_card sub)
    have disj : (L i : Set V).PairwiseDisjoint E := by
      intro v _ w _ ne
      apply Finset.disjoint_left.mpr
      intro y hv hw
      obtain ⟨hv', p, hp, lp, hy⟩ := mem_filter.mp hv
      obtain ⟨hw', q, hq, lq, hy'⟩ := mem_filter.mp hw
      have a := (mem_filter.mp hv').2.symm
      have b := (mem_filter.mp hw').2.symm
      have eq := unique hg (hp.cons (h := a) hy) (hq.cons (h := b) hy')
        (by rw [Walk.length_cons, lp]; omega) (by rw [Walk.length_cons, lq]; omega)
      exact ne (by simpa only [Walk.snd_cons] using congrArg Walk.snd eq)
    have sub : (L i).biUnion E ⊆ L (i + 1) := by
      intro y hy
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hy
      obtain ⟨hv', p, hp, lp, hy'⟩ := mem_filter.mp hv
      obtain ⟨hyT, a⟩ := mem_filter.mp hv'
      exact mem_filter.mpr ⟨hyT, p.cons a.symm, hp.cons hy', by rw [Walk.length_cons, lp]⟩
    calc
      _ = ∑ _ ∈ L i, d := by simp
      _ ≤ ∑ v ∈ L i, (E v).card := sum_le_sum many
      _ = _ := (card_biUnion disj).symm
      _ ≤ _ := card_le_card sub
  have first : T.filter (G.Adj r) ⊆ L 1 := by
    intro v hv
    obtain ⟨hvT, h⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvT, h.symm.toWalk, h.symm.isPath_toWalk, h.symm.length_toWalk⟩
  have lower (i : ℕ) (hi : i < k) :
      (T.filter (G.Adj r)).card * d ^ i ≤ (L (i + 1)).card := by
    induction i with
    | zero => simpa using card_le_card first
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (grow _ hi)
  have disj : (range (k+1) : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨_, p, hp, lp⟩ := mem_filter.mp hv
    obtain ⟨_, q, hq, lq⟩ := mem_filter.mp hw
    have hi' : i < k + 1 := mem_range.mp hi
    have hj' : j < k + 1 := mem_range.mp hj
    have eq := unique hg hp hq (by omega) (by omega)
    exact ne (lp.symm.trans ((congrArg Walk.length eq).trans lq))
  have sub : (range (k+1)).biUnion L ⊆ T := by
    intro y hy
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp h).1
  have hz : 1 ≤ (L 0).card := card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, .nil, .nil, rfl⟩⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion disj, sum_range_succ', add_comm, mul_sum]
  exact Nat.add_le_add (sum_le_sum fun i hi => lower i (mem_range.mp hi)) hz

end RootedMoore

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.H1 := by
  classical
  intro k n d hk hn G hg T hT
  by_contra! hd
  obtain ⟨r, hr⟩ := hT
  have b := RootedMoore.bound hg T hr hd
  have c : T.card ≤ d ^ k := (T.card_le_univ.trans (by simp)).trans hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at b c
  have h : d ^ (m + 1) ≤ (T.filter (G.Adj r)).card * (∑ i ∈ Finset.range (m+1), d ^ i) := by
    rw [pow_succ', Finset.sum_range_succ]
    exact Nat.mul_le_mul (hd r hr).le (Nat.le_add_left _ _)
  omega
