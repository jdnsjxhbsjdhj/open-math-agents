import OMAReductions.R_arxiv_1810_06660_R1_H2_R1

-- Reduction arxiv-1810.06660.R1.H2.R1.H1.R1 of step arxiv-1810.06660.R1.H2.R1.H1
-- Credit: @winsid96

/- Regular bipartite edge partitions for sparse primitive strongly regular graphs.

A layer is a spanning regular graph with a cut containing all its edges.
First color such layers using Hall's theorem and disjoint color sets. For
an even number of independent classes we pair classes by the parent
Kirkman schedule. The same method works with a different common degree
in each round. A second moment computation gives the required uniformity
from just the size and parameter identities in the equal-class case.

This implements the graph-side pairing idea of Cioabă, Guo and Haemers,
arXiv:1810.06660, Theorem 2.3. The split for the remaining graphs uses the
parameter criterion for both nontrivial roots to have magnitude at most
k/12, motivated by the large-degree result in arXiv:2410.12981, Theorem
1.3. Neither external theorem is assumed. Both partition problems below
remain open in this reduction. The layer count and degrees are free.

The three matrix lemmas are adapted from @witeg4 as credited below.
-/

namespace OMA.R_arxiv_1810_06660_R1_H2_R1_H1_R1

open Finset

-- Hall decomposition and bipartite edge sets by @witeg4.
-- Updated the deprecated equivalence rewrite.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26deebcc0038f035ba0376359450fa83436b683e/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H3.R2.H2.R1.lean#L834-L886 (via LTS Wiki)
private theorem support_perm {W : Type} [Fintype W] [DecidableEq W] (m : W → W → ℕ)
    {d : ℕ} (hd : 0 < d) (row : ∀ x, ∑ y, m x y = d) (col : ∀ y, ∑ x, m x y = d) :
    ∃ σ : Equiv.Perm W, ∀ x, 0 < m x (σ x) := by
  classical
  let N (x : W) := (Finset.univ : Finset W).filter (fun y => 0 < m x y)
  have hall (A : Finset W) : A.card ≤ (A.biUnion N).card := by
    have rows (x : W) : ∑ y ∈ N x, m x y = d := by
      rw [← row x, Finset.sum_subset (Finset.subset_univ _)]
      intro y _ hy
      simp [N] at hy
      exact hy
    have b : A.card*d ≤ (A.biUnion N).card*d := by
      calc A.card*d = ∑ x ∈ A, ∑ y ∈ N x, m x y := by simp [rows]
           _ ≤ ∑ x ∈ A, ∑ y ∈ A.biUnion N, m x y := by
              apply Finset.sum_le_sum; intro x hx
              exact Finset.sum_le_sum_of_subset (Finset.subset_biUnion_of_mem N hx)
           _ ≤ ∑ x, ∑ y ∈ A.biUnion N, m x y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
           _ = _ := by rw [Finset.sum_comm]; simp [col]
    exact Nat.le_of_mul_le_mul_right b hd
  obtain ⟨g, hinj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hinj),
    fun x => (Finset.mem_filter.mp (hg x)).2⟩

theorem decomposition {W : Type} [Fintype W] [DecidableEq W] (d : ℕ) (m : W → W → ℕ)
    (row : ∀ x, ∑ y, m x y = d) (col : ∀ y, ∑ x, m x y = d) :
    ∃ f : Fin d → Equiv.Perm W, ∀ x y, m x y = ∑ k, if f k x = y then 1 else 0 := by
  classical
  induction d generalizing m with
  | zero =>
    refine ⟨Fin.elim0, fun x y => ?_⟩
    have h := Finset.single_le_sum (f := m x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    simp [row] at h
    simp [h]
  | succ d ih =>
    obtain ⟨σ,hσ⟩ := support_perm m (Nat.succ_pos d) row col
    let rest (x y : W) := m x y - if σ x = y then 1 else 0
    have split (x y : W) : m x y = rest x y + (if σ x = y then 1 else 0) := by
      by_cases h : σ x = y
      · subst y; simp [rest]; have := hσ x; omega
      · simp [rest,h]
    have row' (x : W) : ∑ y, rest x y = d := by
      have h := row x
      simp_rw [split x] at h
      simpa [Finset.sum_add_distrib] using h
    have col' (y : W) : ∑ x, rest x y = d := by
      have h := col y
      simp_rw [fun x => split x y,← σ.eq_symm_apply] at h
      simpa [Finset.sum_add_distrib] using h
    obtain ⟨f,hf⟩ := ih rest row' col'
    refine ⟨Fin.cons σ f, fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simpa [hf x y,add_comm] using split x y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26deebcc0038f035ba0376359450fa83436b683e/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H3.R2.H2.R1.lean#L889-L923 (via LTS Wiki)
theorem bipartite_edges {W : Type} [Fintype W] [DecidableEq W] (d : ℕ) (m : W → W → ℕ)
    (symm : ∀ x y, m x y = m y x) (row : ∀ x, ∑ y, m x y = d)
    (b : W → Bool) (cross : ∀ x y, 0 < m x y → b x ≠ b y) :
    ∃ e : W → W → Finset (Fin d), (∀ x y, e x y = e y x) ∧
      (∀ x y, (e x y).card = m x y) ∧ (∀ x y z, y ≠ z → Disjoint (e x y) (e x z)) := by
  classical
  have col (y : W) : ∑ x, m x y = d := by simpa only [fun x => symm x y] using row y
  obtain ⟨f,hf⟩ := decomposition d m row col
  let dir (x y : W) := (Finset.univ : Finset (Fin d)).filter (fun k => f k x = y)
  have card (x y : W) : (dir x y).card = m x y := by
    rw [hf x y]; exact Finset.card_filter _ _
  let e (x y : W) : Finset (Fin d) := if b x = b y then ∅ else if b x then dir x y else dir y x
  refine ⟨e,?_,?_,?_⟩
  · intro x y
    cases hx : b x <;> cases hy : b y <;> simp [e,hx,hy]
  · intro x y
    by_cases h : b x = b y
    · have hz : m x y = 0 := by by_contra! hpos; exact cross x y (Nat.pos_of_ne_zero hpos) h
      simp [e,h,hz]
    · simp only [e, if_neg h]
      cases hx : b x <;> simp [card,symm y x]
  · intro x y z hyz
    apply Finset.disjoint_left.mpr
    intro k hk hl
    by_cases h : b x = b y
    · simp [e,h] at hk
    by_cases h' : b x = b z
    · simp [e,h'] at hl
    simp only [e, if_neg h] at hk
    simp only [e, if_neg h'] at hl
    cases hx : b x
    · simp [hx,dir] at hk hl
      exact hyz ((f k).injective (hk.trans hl.symm))
    · simp [hx,dir] at hk hl
      exact hyz (hk.symm.trans hl)

/-- Combine regular bipartite layers, giving each layer its own set of colors. -/
theorem palette {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hs : ∀ x y, R x y → R y x)
    {k q : ℕ} (hk : 0 < k) (d : Fin q → ℕ) (hd : ∑ i, d i = k)
    (tag : V → V → Fin q) (ht : ∀ x y, tag x y = tag y x)
    (side : Fin q → V → Bool) (hc : ∀ x y, R x y → side (tag x y) x ≠ side (tag x y) y)
    (hrow : ∀ i x, (∑ y, if R x y ∧ tag x y = i then 1 else 0) = d i) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      ∀ x y z, R x y → R x z → y ≠ z → c x y ≠ c x z := by
  classical
  let m (i : Fin q) (x y : V) := if R x y ∧ tag x y = i then 1 else 0
  have hm (i : Fin q) (x y : V) : m i x y = m i y x := by
    have hiff : R x y ↔ R y x := ⟨hs x y, hs y x⟩
    simp only [m, hiff, ht x y]
  have hcross (i : Fin q) (x y : V) (h : 0 < m i x y) : side i x ≠ side i y := by
    by_cases hij : R x y ∧ tag x y = i
    · rw [← hij.2]
      exact hc x y hij.1
    · simp [m, hij] at h
  choose e esym ecard edis using fun i =>
    bipartite_edges (d i) (m i) (hm i) (hrow i) (side i) (hcross i)
  let E : (Σ i, Fin (d i)) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using hd)
  let pick (i : Fin q) (s : Finset (Fin (d i))) : Fin k :=
    if h : s.Nonempty then E ⟨i, s.min' h⟩ else ⟨0, hk⟩
  let c (x y : V) := pick (tag x y) (e (tag x y) x y)
  have witness (x y : V) (h : R x y) :
      ∃ j ∈ e (tag x y) x y, c x y = E ⟨tag x y, j⟩ := by
    have hne : (e (tag x y) x y).Nonempty := by
      rw [← card_pos, ecard]
      simp [m, h]
    exact ⟨_, min'_mem _ hne, by simp only [c, pick, dif_pos hne]⟩
  refine ⟨c, ?_, ?_⟩
  · intro x y
    unfold c
    rw [ht x y, esym _ x y]
  · intro x y z hy hz hyz heq
    obtain ⟨a, ha, ha'⟩ := witness x y hy
    obtain ⟨b, hb, hb'⟩ := witness x z hz
    have hsig := E.injective (ha'.symm.trans (heq.trans hb'))
    have hmemb (p : Σ i, Fin (d i)) (hp : p = ⟨tag x y, a⟩) : p.2 ∈ e p.1 x y := by
      subst p
      exact ha
    exact disjoint_left.mp (edis (tag x z) x y z hyz) (hmemb _ hsig.symm) hb

/-- In each round of a factorization every class has a unique partner. -/
theorem partners {r : ℕ}
    (L : Fin (2*r) → Fin (2*r) → Fin (2*r-1))
    (hinj : ∀ a b c, a ≠ b → a ≠ c → L a b = L a c → b = c) :
    ∀ a i, ∃ b, a ≠ b ∧ L a b = i := by
  intro a i
  let s := (univ : Finset (Fin (2*r))).erase a
  have hcard : (univ : Finset (Fin (2*r-1))).card ≤ s.card := by
    simp [s, card_erase_of_mem]
  have hi : Set.InjOn (L a) s := by
    intro b hb c hc h
    exact hinj a b c (ne_comm.mp (mem_erase.mp hb).1) (ne_comm.mp (mem_erase.mp hc).1) h
  obtain ⟨b, hb, h⟩ := surjOn_of_injOn_of_card_le (L a) (fun _ _ => mem_univ _)
    hi hcard (show i ∈ (univ : Finset (Fin (2*r-1))) from mem_univ _)
  exact ⟨b, ne_comm.mp (mem_erase.mp hb).1, h⟩

/-- Orient each pair of classes in a round by its order. -/
theorem sides {r : ℕ}
    (L : Fin (2*r) → Fin (2*r) → Fin (2*r-1))
    (hs : ∀ a b, L a b = L b a)
    (hinj : ∀ a b c, a ≠ b → a ≠ c → L a b = L a c → b = c) :
    ∃ b : Fin (2*r-1) → Fin (2*r) → Bool,
      ∀ a c, a ≠ c → b (L a c) a ≠ b (L a c) c := by
  choose f hf hg using partners L hinj
  have pair (a c : Fin (2*r)) (h : a ≠ c) : f a (L a c) = c :=
    hinj _ _ _ (hf _ _) h (hg _ _)
  refine ⟨fun i a => decide (a < f a i), ?_⟩
  intro a c hac
  have hr : f c (L a c) = a := by rw [hs a c, pair c a hac.symm]
  change decide (a < f a (L a c)) ≠ decide (c < f c (L a c))
  rw [pair a c hac, hr]
  rcases lt_or_gt_of_ne hac with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_gt]

/-- Each pair of classes may have a different degree, provided the
degree is the same on all pairs scheduled in a given round. -/
theorem class_schedule {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hs : ∀ x y, R x y → R y x)
    {k r : ℕ} (hk : 0 < k)
    (L : Fin (2*r) → Fin (2*r) → Fin (2*r-1))
    (hL : ∀ a b, L a b = L b a)
    (hinj : ∀ a b c, a ≠ b → a ≠ c → L a b = L a c → b = c)
    (d : Fin (2*r-1) → ℕ) (hd : ∑ i, d i = k)
    (C : V → Fin (2*r)) (hC : ∀ x y, R x y → C x ≠ C y)
    (hcount : ∀ x j, C x ≠ j →
      (∑ y, if R x y ∧ C y = j then 1 else 0) = d (L (C x) j)) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      ∀ x y z, R x y → R x z → y ≠ z → c x y ≠ c x z := by
  obtain ⟨b, hb⟩ := sides L hL hinj
  refine palette R hs hk d hd (fun x y => L (C x) (C y)) (fun x y => hL _ _)
    (fun i x => b i (C x)) (fun x y h => hb _ _ (hC x y h)) ?_
  intro i x
  obtain ⟨j,hne,hj⟩ := partners L hinj (C x) i
  refine Eq.trans ?_ ((hcount x j hne).trans (congrArg d hj))
  apply sum_congr rfl
  intro y _
  by_cases h : R x y
  · have hiff : L (C x) (C y) = i ↔ C y = j :=
      ⟨fun heq => hinj _ _ _ (hC _ _ h) hne (heq.trans hj.symm), fun heq => by rw [heq, hj]⟩
    simp only [hiff]
  · simp [h]

theorem even_classes {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hs : ∀ x y, R x y → R y x)
    {k r t : ℕ} (hk : 0 < k) (heq : (2*r-1)*t = k)
    (F : ℕ → ℕ → ℕ)
    (hbound : ∀ a b, a < 2*r → b < 2*r → F a b < 2*r-1)
    (hsym : ∀ a b, F a b = F b a)
    (hinj : ∀ a b c, a < 2*r → b < 2*r → c < 2*r →
      a ≠ b → a ≠ c → F a b = F a c → b = c)
    (C : V → Fin (2*r)) (hC : ∀ x y, R x y → C x ≠ C y)
    (hcount : ∀ x j, C x ≠ j → (∑ y, if R x y ∧ C y = j then 1 else 0) = t) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      ∀ x y z, R x y → R x z → y ≠ z → c x y ≠ c x z := by
  let L (a b : Fin (2*r)) : Fin (2*r-1) := ⟨F a b, hbound _ _ a.isLt b.isLt⟩
  refine class_schedule R hs hk L (fun a b => Fin.ext (hsym _ _)) ?_
    (fun _ => t) (by simpa using heq) C hC hcount
  intro a b c hab hac he
  exact Fin.ext (hinj _ _ _ a.isLt b.isLt c.isLt (fun h => hab (Fin.ext h))
    (fun h => hac (Fin.ext h)) (congrArg Fin.val he))

/-- Counts in a coclique, in terms of row and common-neighbor counts.
This argument only uses the incidence matrix between the two parts. -/
theorem moments {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (a : V → V → ℕ) {k μ : ℕ}
    (hrow : ∀ y ∈ s, ∑ x ∈ sᶜ, a x y = k)
    (hdiag : ∀ y ∈ s, ∑ x ∈ sᶜ, a x y * a x y = k)
    (hoff : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ∑ x ∈ sᶜ, a x y * a x z = μ) :
    let p := fun x => ∑ y ∈ s, a x y
    (∑ x ∈ sᶜ, p x) = s.card * k ∧
    (∑ x ∈ sᶜ, p x ^ 2) = s.card * (k + (s.card - 1) * μ) := by
  constructor
  · rw [sum_comm]
    exact (sum_congr rfl hrow).trans (by simp)
  · have one (y : V) (hy : y ∈ s) :
        (∑ z ∈ s, ∑ x ∈ sᶜ, a x y * a x z) = k + (s.card - 1) * μ := by
      rw [← add_sum_erase _ _ hy, hdiag y hy]
      congr 1
      calc
        _ = ∑ _z ∈ s.erase y, μ := by
          refine sum_congr rfl ?_
          intro z hz
          exact hoff y hy z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm
        _ = _ := by simp [card_erase_of_mem hy]
    calc
      _ = ∑ x ∈ sᶜ, ∑ y ∈ s, ∑ z ∈ s, a x y * a x z := by
        simp only [pow_two, sum_mul]
        simp only [mul_sum]
      _ = ∑ y ∈ s, ∑ z ∈ s, ∑ x ∈ sᶜ, a x y * a x z := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := (sum_congr rfl one).trans (by simp)

theorem zero_variance {V : Type} (s : Finset V) (p : V → ℕ) (t : ℕ)
    (h : (∑ x ∈ s, p x ^ 2) + s.card * t ^ 2 = 2 * t * ∑ x ∈ s, p x) :
    ∀ x ∈ s, p x = t := by
  have hle (x : V) (_ : x ∈ s) : 2 * t * p x ≤ p x ^ 2 + t ^ 2 := by
    zify
    nlinarith [sq_nonneg ((p x : ℤ) - t)]
  have heq : (∑ x ∈ s, 2 * t * p x) = ∑ x ∈ s, (p x ^ 2 + t ^ 2) := by
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, h]
  intro x hx
  have ht := (sum_eq_sum_iff_of_le hle).mp heq x hx
  zify at ht ⊢
  have hzero : ((p x : ℤ) - t) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Equality in the two moment bound forces a constant number of neighbors
in the specified independent set. No spectral information is required. -/
theorem coclique {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hs : ∀ x y, R x y → R y x)
    (s : Finset V) (hind : ∀ x ∈ s, ∀ y ∈ s, ¬ R x y)
    {k μ t : ℕ} (hk : ∀ y, (∑ x, if R y x then 1 else 0) = k)
    (hμ : ∀ y z, y ≠ z → ¬ R y z → (∑ x, if R y x ∧ R z x then 1 else 0) = μ)
    (hsize : (sᶜ).card * t = s.card * k)
    (ht : k + (s.card - 1) * μ = k * t) :
    ∀ x ∉ s, (∑ y ∈ s, if R x y then 1 else 0) = t := by
  let a (x y : V) := if R y x then 1 else 0
  have hrow (y : V) (hy : y ∈ s) : (∑ x ∈ sᶜ, a x y) = k := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) (hk y)
    intro x _ hx
    simp [a, hind y hy x (by simpa using hx)]
  have hdiag (y : V) (hy : y ∈ s) : (∑ x ∈ sᶜ, a x y * a x y) = k := by
    refine Eq.trans (sum_congr rfl ?_) (hrow y hy)
    intro x _
    by_cases h : R y x <;> simp [a,h]
  have hoff (y : V) (hy : y ∈ s) (z : V) (hz : z ∈ s) (hne : y ≠ z) :
      (∑ x ∈ sᶜ, a x y * a x z) = μ := by
    rw [← hμ y z hne (hind y hy z hz)]
    have heq (x : V) : a x y * a x z = if R y x ∧ R z x then 1 else 0 := by
      by_cases h : R y x <;> simp [a,h]
    simp_rw [heq]
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [hind y hy x (by simpa using hx)]
  obtain ⟨h1,h2⟩ := moments s a hrow hdiag hoff
  have hvar : (∑ x ∈ sᶜ, (∑ y ∈ s, a x y) ^ 2) + (sᶜ).card * t ^ 2 =
      2 * t * ∑ x ∈ sᶜ, ∑ y ∈ s, a x y := by
    rw [h1, h2, ht, pow_two, ← mul_assoc (sᶜ).card, hsize]
    ring
  intro x hx
  refine Eq.trans (sum_congr rfl ?_) (zero_variance _ _ _ hvar x (mem_compl.mpr hx))
  intro y _
  have hi : R x y ↔ R y x := ⟨hs _ _, hs _ _⟩
  simp only [a,hi]

theorem force_classes {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hs : ∀ x y, R x y → R y x)
    {k μ t q c : ℕ} (hk : ∀ y, (∑ x, if R y x then 1 else 0) = k)
    (hμ : ∀ y z, y ≠ z → ¬ R y z → (∑ x, if R y x ∧ R z x then 1 else 0) = μ)
    (C : V → Fin q) (hC : ∀ x y, R x y → C x ≠ C y)
    (hcard : ∀ j, (univ.filter fun x => C x = j).card = c)
    (hsize : (Fintype.card V - c) * t = c * k)
    (ht : k + (c - 1) * μ = k * t) :
    ∀ x j, C x ≠ j → (∑ y, if R x y ∧ C y = j then 1 else 0) = t := by
  intro x j hx
  let s := univ.filter fun y => C y = j
  have hsc : s.card = c := hcard j
  have hind (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ s) (h : R a b) : False :=
    hC a b h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hsz : (sᶜ).card * t = s.card * k := by rw [card_compl, hsc]; exact hsize
  have hm := coclique R hs s hind hk hμ hsz (by rw [hsc]; exact ht)
    x (by simp [s,hx])
  unfold s at hm
  rw [sum_filter] at hm
  refine Eq.trans (sum_congr rfl ?_) hm
  intro y _
  by_cases h : C y = j <;> simp [h]

lemma adj_counts {n k ℓ μ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.IsSRGWith n k ℓ μ) :
    (∀ y, (∑ x, if G.Adj y x then 1 else 0) = k) ∧
    ∀ y z, y ≠ z → ¬ G.Adj y z →
      (∑ x, if G.Adj y x ∧ G.Adj z x then 1 else 0) = μ := by
  constructor
  · intro y
    rw [← card_filter, ← h.regular y, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp
  · intro y z hyz hn
    rw [← card_filter, ← h.of_not_adj hyz hn, ← Set.toFinset_card]
    congr 1
    ext x
    simp [SimpleGraph.mem_commonNeighbors]

/-- The range where the two nontrivial roots have magnitude at most k/12. -/
def H1 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k < n - 1 → 1 ≤ μ → μ < k →
    2 * k < n → G.Connected → Even n →
    (144 * (k - μ) + 12 * k * Nat.dist ℓ μ ≤ k ^ 2) →
    ¬ (∃ (r t : ℕ) (C : Fin n → Fin (2*r)), 1 ≤ r ∧ (2*r-1)*t = k ∧
      (∀ x y, G.Adj x y → C x ≠ C y) ∧
      ((∀ x j, C x ≠ j → (∑ y, if G.Adj x y ∧ C y = j then 1 else 0) = t) ∨
       (∃ c : ℕ, (∀ j, (univ.filter fun x => C x = j).card = c) ∧
         (n-c)*t = c*k ∧ k + (c-1)*μ = k*t))) →
    ∃ (q : ℕ) (d : Fin q → ℕ) (tag : Fin n → Fin n → Fin q) (side : Fin q → Fin n → Bool),
      (∑ i, d i) = k ∧ (∀ x y, tag x y = tag y x) ∧
      (∀ x y, G.Adj x y → side (tag x y) x ≠ side (tag x y) y) ∧
      (∀ i x, (∑ y, if G.Adj x y ∧ tag x y = i then 1 else 0) = d i)

/-- The complementary parameter range. -/
def H2 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k < n - 1 → 1 ≤ μ → μ < k →
    2 * k < n → G.Connected → Even n →
    ¬ (144 * (k - μ) + 12 * k * Nat.dist ℓ μ ≤ k ^ 2) →
    ¬ (∃ (r t : ℕ) (C : Fin n → Fin (2*r)), 1 ≤ r ∧ (2*r-1)*t = k ∧
      (∀ x y, G.Adj x y → C x ≠ C y) ∧
      ((∀ x j, C x ≠ j → (∑ y, if G.Adj x y ∧ C y = j then 1 else 0) = t) ∨
       (∃ c : ℕ, (∀ j, (univ.filter fun x => C x = j).card = c) ∧
         (n-c)*t = c*k ∧ k + (c-1)*μ = k*t))) →
    ∃ (q : ℕ) (d : Fin q → ℕ) (tag : Fin n → Fin n → Fin q) (side : Fin q → Fin n → Bool),
      (∑ i, d i) = k ∧ (∀ x y, tag x y = tag y x) ∧
      (∀ x y, G.Adj x y → side (tag x y) x ≠ side (tag x y) y) ∧
      (∀ i x, (∑ y, if G.Adj x y ∧ tag x y = i then 1 else 0) = d i)

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1_H2_R1.H1 := by
  intro h₁ h₂ n k ℓ μ G dec hG hk hkn hμ hμk hnk hconn heven
  have hk0 : 0 < k := by omega
  apply OMA.R_arxiv_1810_06660_R1.lineGraph_chromaticNumber_eq_of_colorable
    G hG.regular (by omega)
  suffices h : ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → c x y ≠ c x z by
    obtain ⟨c,hs,hi⟩ := h
    exact OMA.R_arxiv_1810_06660_R1.lineGraph_colorable_of_symm_fn G k c hs hi
  by_cases hclass : ∃ (r t : ℕ) (C : Fin n → Fin (2*r)), 1 ≤ r ∧ (2*r-1)*t = k ∧
      (∀ x y, G.Adj x y → C x ≠ C y) ∧
      ((∀ x j, C x ≠ j → (∑ y, if G.Adj x y ∧ C y = j then 1 else 0) = t) ∨
       (∃ c : ℕ, (∀ j, (univ.filter fun x => C x = j).card = c) ∧
         (n-c)*t = c*k ∧ k + (c-1)*μ = k*t))
  · obtain ⟨r,t,C,hr,heq,hC,hdata⟩ := hclass
    obtain ⟨F,hb,hs,hi,_⟩ := OMA.R_arxiv_1810_06660_R1.srg_exists_kirkman_factorization r hr
    refine even_classes G.Adj (fun _ _ h => h.symm) hk0 heq F hb hs hi C hC ?_
    rcases hdata with hcount | ⟨c,hcard,hsize,ht⟩
    · exact hcount
    obtain ⟨hrow,hoff⟩ := adj_counts G hG
    exact force_classes G.Adj (fun _ _ h => h.symm) hrow hoff C hC hcard
      (by simpa using hsize) ht
  have hlayers : ∃ (q : ℕ) (d : Fin q → ℕ) (tag : Fin n → Fin n → Fin q) (side : Fin q → Fin n → Bool),
      (∑ i, d i) = k ∧ (∀ x y, tag x y = tag y x) ∧
      (∀ x y, G.Adj x y → side (tag x y) x ≠ side (tag x y) y) ∧
      (∀ i x, (∑ y, if G.Adj x y ∧ tag x y = i then 1 else 0) = d i) := by
    by_cases hspec : 144 * (k - μ) + 12 * k * Nat.dist ℓ μ ≤ k ^ 2
    · exact h₁ n k ℓ μ G hG hk hkn hμ hμk hnk hconn heven hspec hclass
    · exact h₂ n k ℓ μ G hG hk hkn hμ hμk hnk hconn heven hspec hclass
  obtain ⟨q,d,tag,side,hd,ht,hc,hrow⟩ := hlayers
  exact palette G.Adj (fun _ _ h => h.symm) hk0 d hd tag ht side hc hrow

end OMA.R_arxiv_1810_06660_R1_H2_R1_H1_R1
