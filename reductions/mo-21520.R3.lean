import OMAStatements.S_mo_21520
import Mathlib

-- Credit: @Ethant35
/-!
# A path antichain reduction for the uniform intersection problem

H1 is the uniform range of Kupavskii and Shubin, Theorem 1.1(ii),
arXiv:2612.36093. H2 concerns only the remaining dense range, outside
the range where all k-sets qualify. Its objects are maximal zero-one
step paths. Only the n-t final steps need to be stored. In particular,
for fixed w = n-t, d = n-k, r, and t ≥ d, the entire search space
is independent of t. Only the binomial weights change.

We prove that a left-compressed r-wise family has the following mixed
prefix property. For each r-tuple there is a cut m such that its total
number of misses before m is at most m-t. The cut may depend on all
r paths, and repetitions are permitted. Desk note #2762681 gives the
corresponding scheduling interpretation for the reversed complements.

The proof here exchanges a common point for a doubly missed earlier
point in one row of a putative counterexample. Taking the last such
defect before the final common point preserves failure at every cut.
A union bound gives the converse. For a maximum family every omitted
path must admit a certificate consisting of r-1 generators whose
joint cuts with that path all fail. One copy of the omitted path
suffices, even when the original violating tuple has repetitions.
-/

namespace OMA.R_mo_21520_R3

open OMA.S_mo_21520
open scoped Classical

/-- The uniform theorem in the range n ≥ 2k - t + 3 - r, written
without truncated subtraction. -/
def H1 : Prop :=
  ∀ n k r t : ℕ, 2 ≤ r → 1 ≤ t → t ≤ k → k ≤ n → 2*k+3 ≤ n+t+r →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t+r*i ≤ n ∧ F.card ≤ (frankl n k r t i).card

/-- Pure weighted path comparison. Here w = n-t, d = n-k.
A walk starts with the number of missing elements in the first t
positions and counts the next w positions one at a time. Changing
which initial elements are missing does not affect any cut. Thus a
walk with initial value j has weight t.choose j.

The length-s condition needs an extra r-s common points. In the
forbidden-extension clause z reserves a slot for the new path.
No particular cut works for every generator. -/
def H2 : Prop :=
  ∀ w d r t : ℕ, 3 ≤ r → 1 ≤ t → 1 ≤ d →
    2*d+r < w+3 → w < r*d →
    let path := fun f : Fin (w+1) → Fin (d+1) =>
      (f 0).val ≤ t ∧ (f (Fin.last w)).val = d ∧
      ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1
    ∀ M : Finset (Fin (w+1) → Fin (d+1)),
      (∀ f ∈ M, path f) →
      (∀ f ∈ M, ∀ g ∈ M, f ≤ g → f = g) →
      (∀ s ≤ r, ∀ b : Fin s → Fin (w+1) → Fin (d+1), (∀ i, b i ∈ M) →
        ∃ m : Fin (w+1), r-s + ∑ i, (b i m).val ≤ m.val) →
      (∀ i : ℕ, ∀ hi : r*i ≤ w,
        ∃ f ∈ M, i < (f ⟨r*i,by omega⟩).val) →
      (∀ q, path q → (∀ f ∈ M, ¬ q ≤ f) →
        ∃ (b : Fin r → Fin (w+1) → Fin (d+1)) (z : Fin r),
          (∀ j, b j ∈ M) ∧ ∀ m : Fin (w+1),
            m.val < (q m).val + ∑ j ∈ Finset.univ.erase z, (b j m).val) →
      ∃ i : ℕ, ∃ hi : r*i ≤ w,
        (∑ f ∈ Finset.univ.filter (fun f : Fin (w+1) → Fin (d+1) =>
          path f ∧ ∃ g ∈ M, f ≤ g), t.choose (f 0).val) ≤
        ∑ f ∈ Finset.univ.filter (fun f : Fin (w+1) → Fin (d+1) =>
          path f ∧ (f ⟨r*i,by omega⟩).val ≤ i), t.choose (f 0).val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/mo-21520.R1.lean#L40-L51 (via LTS Wiki)
lemma card_filter_mem_add_not_mem {n : ℕ} (s A : Finset (Fin n)) :
    (s.filter (fun x : Fin n => x ∈ A)).card +
      (s.filter (fun x : Fin n => x ∉ A)).card = s.card := by
  have hdisj : Disjoint (s.filter (fun x : Fin n => x ∈ A))
      (s.filter (fun x : Fin n => x ∉ A)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  have hunion : s.filter (fun x : Fin n => x ∈ A) ∪
      s.filter (fun x : Fin n => x ∉ A) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/mo-21520.R1.lean#L53-L62 (via LTS Wiki)
private lemma card_initial_segment {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < m)).card = m := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn) =
      Finset.univ.filter (fun x : Fin n => x.val < m) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb,
      Finset.mem_filter]
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.isLt,
      fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/mo-21520.R1.lean#L187-L221 (via LTS Wiki)
private lemma frankl_pigeonhole_eq_powersetCard {n k r t : ℕ}
    (hr : 1 ≤ r) (hkn : k ≤ n) (hpig : t + r * (n - k) ≤ n) :
    frankl n k r t (n - k) = (Finset.univ : Finset (Fin n)).powersetCard k := by
  unfold frankl
  rw [Finset.filter_eq_self]
  intro A hA
  have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < t + r * (n - k))
  have hB_card : B.card = t + r * (n - k) := card_initial_segment hpig
  have hfilt_eq : A.filter (fun x : Fin n => x.val < t + r * (n - k)) =
      B.filter (fun x : Fin n => x ∈ A) := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hB_part : (A.filter (fun x : Fin n => x.val < t + r * (n - k))).card +
      (B.filter (fun x : Fin n => x ∉ A)).card = t + ((r - 1) * (n - k) + (n - k)) := by
    have hri : r * (n - k) = (r - 1) * (n - k) + (n - k) := by
      have hr_eq : (r - 1) + 1 = r := by omega
      calc r * (n - k) = ((r - 1) + 1) * (n - k) := by rw [hr_eq]
        _ = (r - 1) * (n - k) + (n - k) := by ring
    rw [hfilt_eq, card_filter_mem_add_not_mem B A, hB_card, hri]
  have huniv_part : (Finset.univ.filter (fun x : Fin n => x ∈ A)).card +
      (Finset.univ.filter (fun x : Fin n => x ∉ A)).card =
      (Finset.univ : Finset (Fin n)).card :=
    card_filter_mem_add_not_mem Finset.univ A
  have huniv_in : Finset.univ.filter (fun x : Fin n => x ∈ A) = A := by
    ext x
    simp
  rw [huniv_in, hA_card, Finset.card_univ, Fintype.card_fin] at huniv_part
  have hmiss_sub : B.filter (fun x : Fin n => x ∉ A) ⊆
      Finset.univ.filter (fun x : Fin n => x ∉ A) :=
    Finset.filter_subset_filter _ (Finset.subset_univ B)
  have hmiss_le : (B.filter (fun x : Fin n => x ∉ A)).card ≤ n - k := by
    have hle := Finset.card_le_card hmiss_sub
    omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/mo-21520.R1.H1.lean#L606-L612 (via LTS Wiki)
private lemma shiftSet_invol {n : ℕ} {i j : Fin n} (hne : i ≠ j) {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    j ∉ insert i (A.erase j) ∧ i ∈ insert i (A.erase j) ∧
      insert j ((insert i (A.erase j)).erase i) = A := by
  refine ⟨by simp [hne.symm], Finset.mem_insert_self i _, ?_⟩
  have hi' : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hi', Finset.insert_erase hj]

/-- A compression acts on each tuple even if the tuple repeats members.
When a row is new, lift all new rows back and move the surviving
unshifted rows containing y but not x in the opposite direction.
Swapping x and y on the common points now gives an injection. -/
lemma shift_inter {n r t : ℕ} {F G : Finset (Finset (Fin n))} {x y : Fin n}
    (hxy : x ≠ y) (hF : multiInter r t F)
    (rule : ∀ A ∈ G,
      (A ∈ F ∧ (y ∈ A → x ∉ A → insert x (A.erase y) ∈ F)) ∨
      (A ∉ F ∧ x ∈ A ∧ y ∉ A ∧ insert y (A.erase x) ∈ F)) :
    multiInter r t G := by
  intro b hb
  by_cases same : ∀ i, b i ∈ F
  · exact hF b same
  obtain ⟨j,hj⟩ := Classical.not_forall.mp same
  let a := fun i : Fin r =>
    if b i ∈ F then
      if y ∈ b i ∧ x ∉ b i then insert x ((b i).erase y) else b i
    else insert y ((b i).erase x)
  have old (i : Fin r) : a i ∈ F := by
    rcases rule _ (hb i) with ⟨hi,hmove⟩ | ⟨hi,_,_,hmove⟩
    · simp only [a, if_pos hi]
      split_ifs with h
      · exact hmove h.1 h.2
      · exact hi
    · simpa only [a, if_neg hi] using hmove
  have nx : x ∉ a j := by simp [a,hj,hxy]
  have ny (i : Fin r) (hi : x ∉ b i) : y ∉ a i := by
    have hmem : b i ∈ F := by
      rcases rule _ (hb i) with ⟨h,_⟩ | ⟨_,h,_⟩
      · exact h
      · exact (hi h).elim
    by_cases hy : y ∈ b i <;> simp [a,hmem,hy,hi,hxy.symm]
  refine (hF a old).trans (Finset.card_le_card_of_injOn (Equiv.swap x y) ?_
    (Equiv.swap x y).injective.injOn)
  intro z hz
  have common := (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro i
  by_cases zx : z = x
  · subst z
    exact (nx (common j)).elim
  by_cases zy : z = y
  · subst z
    rw [Equiv.swap_apply_right]
    by_contra hi
    exact ny i hi (common i)
  rw [Equiv.swap_apply_of_ne_of_ne zx zy]
  have orig := common i
  unfold a at orig
  split_ifs at orig <;> simpa [zx,zy] using orig

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/mo-21520.R1.H1.lean#L614-L644 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/mo-21520.R1.H1.lean#L767-L813 (via LTS Wiki)
-- Adapt the pairwise compression weight argument to the r-row lemma above.
set_option maxHeartbeats 1000000 in
lemma compress {n k r t : ℕ} (F₀ : Finset (Finset (Fin n)))
    (hu : ∀ A ∈ F₀, A.card = k) (hi : multiInter r t F₀) :
    ∃ F : Finset (Finset (Fin n)), F.card = F₀.card ∧ (∀ A ∈ F, A.card = k) ∧
      multiInter r t F ∧ ∀ A ∈ F, ∀ x y : Fin n, x < y → y ∈ A → x ∉ A →
        insert x (A.erase y) ∈ F := by
  let wt := fun A : Finset (Fin n) => ∑ z ∈ A, z.val
  let pool := Finset.univ.filter fun F : Finset (Finset (Fin n)) =>
    F.card = F₀.card ∧ (∀ A ∈ F, A.card = k) ∧ multiInter r t F
  have h0 : F₀ ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu, hi⟩
  obtain ⟨F,hF,hmin⟩ := pool.exists_min_image (fun F => ∑ A ∈ F, wt A) ⟨_,h0⟩
  obtain ⟨hc,hk,ht⟩ := (Finset.mem_filter.mp hF).2
  refine ⟨F,hc,hk,ht,?_⟩
  intro A₀ hA₀ x y hxy hy₀ hx₀
  by_contra missing
  let movable := fun A : Finset (Fin n) => y ∈ A ∧ x ∉ A ∧ insert x (A.erase y) ∉ F
  let f := fun A : Finset (Fin n) => if movable A then insert x (A.erase y) else A
  let G := F.image f
  have inj : Set.InjOn f F := by
    intro A hA B hB he
    unfold f at he
    split_ifs at he with ha hb hb
    · have undoA := (shiftSet_invol hxy.ne ha.1 ha.2.1).2.2
      have undoB := (shiftSet_invol hxy.ne hb.1 hb.2.1).2.2
      rw [← undoA, ← undoB, he]
    · exact (ha.2.2 (he.symm ▸ hB)).elim
    · exact (hb.2.2 (he ▸ hA)).elim
    · exact he
  have size : G.card = F.card := Finset.card_image_of_injOn inj
  have uniform : ∀ A ∈ G, A.card = k := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    unfold f
    split_ifs with hm
    · have hxa : x ∉ A.erase y := fun h => hm.2.1 (Finset.mem_of_mem_erase h)
      have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨y,hm.1⟩)
      rw [Finset.card_insert_of_notMem hxa, Finset.card_erase_of_mem hm.1]
      have := hk A hA
      omega
    · exact hk A hA
  have good : multiInter r t G := by
    apply shift_inter hxy.ne ht
    intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    unfold f
    split_ifs with hm
    · obtain ⟨ny, hx, undo⟩ := shiftSet_invol hxy.ne hm.1 hm.2.1
      exact Or.inr ⟨hm.2.2, hx, ny, undo.symm ▸ hA⟩
    · refine Or.inl ⟨hA, ?_⟩
      intro hy hx
      by_contra hn
      exact hm ⟨hy,hx,hn⟩
  have hg : G ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,size.trans hc,uniform,good⟩
  have less (A : Finset (Fin n)) (hm : movable A) : wt (f A) < wt A := by
    have hx : x ∉ A.erase y := fun h => hm.2.1 (Finset.mem_of_mem_erase h)
    unfold f wt
    rw [if_pos hm, Finset.sum_insert hx]
    have hsum := Finset.sum_erase_add A Fin.val hm.1
    have hval : x.val < y.val := hxy
    omega
  have lower : (∑ B ∈ G, wt B) < ∑ A ∈ F, wt A := by
    unfold G
    rw [Finset.sum_image inj]
    refine Finset.sum_lt_sum ?_ ⟨A₀,hA₀,less A₀ ⟨hy₀,hx₀,missing⟩⟩
    intro A hA
    by_cases hm : movable A
    · exact (less A hm).le
    · simp [f,hm]
  exact (not_lt_of_ge (hmin G hg)) lower

/-- The one-column change in the number of misses under a single
exchange, including the signs at both exchanged points. -/
lemma change_column {n r : ℕ} (a : Fin r → Finset (Fin n))
    (i : Fin r) {x y : Fin n} (hxy : x ≠ y) (hx : x ∉ a i) (hy : y ∈ a i) (z : Fin n) :
    let b := Function.update a i (insert x ((a i).erase y))
    (Finset.univ.filter (fun j => z ∉ b j)).card + (if z = x then 1 else 0) =
      (Finset.univ.filter (fun j => z ∉ a j)).card + (if z = y then 1 else 0) := by
  intro b
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => if z ∉ a j then (1 : ℕ) else 0) (Finset.mem_univ i)]
  have rest : (∑ j ∈ Finset.univ.erase i, if z ∉ b j then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if z ∉ a j then 1 else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show b j = a j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [rest]
  by_cases zx : z = x
  · subst z
    simp [b,hx,hxy]
  by_cases zy : z = y
  · subst z
    simp [b,hy,hxy.symm]
  simp [b,zx,zy]

/- For every tuple in a compressed family there is a single prefix
where total misses leave room for t common points. -/
set_option maxHeartbeats 2200000 in
lemma mixed_prefix {n r t : ℕ} {F : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (hF : multiInter r t F)
    (shift : ∀ A ∈ F, ∀ x y : Fin n, x < y → y ∈ A → x ∉ A → insert x (A.erase y) ∈ F)
    (a₀ : Fin r → Finset (Fin n)) (ha₀ : ∀ j, a₀ j ∈ F) :
    ∃ m ≤ n, t + ∑ j, ((Finset.univ.filter (fun x : Fin n => x.val < m)).filter
      (fun x => x ∉ a₀ j)).card ≤ m := by
  let P := fun m : ℕ => Finset.univ.filter (fun x : Fin n => x.val < m)
  let C := fun a : Fin r → Finset (Fin n) => Finset.univ.filter (fun x => ∀ j, x ∈ a j)
  let W := fun (a : Fin r → Finset (Fin n)) (z : Fin n) =>
    (Finset.univ.filter (fun j => z ∉ a j)).card
  let D := fun (a : Fin r → Finset (Fin n)) (m : ℕ) => ∑ z ∈ P m, W a z
  have zero (a : Fin r → Finset (Fin n)) (z : Fin n) (h : z ∈ C a) : W a z = 0 := by
    have hmem := (Finset.mem_filter.mp h).2
    simp [W,hmem]
  have count (m : ℕ) :
      (∑ j, ((P m).filter fun x => x ∉ a₀ j).card) = D a₀ m := by
    simp only [D,W,Finset.card_filter]
    exact Finset.sum_comm
  suffices goal : ∃ m ≤ n, t + D a₀ m ≤ m by
    obtain ⟨m,hm,he⟩ := goal
    exact ⟨m,hm,(count m).symm ▸ he⟩
  by_contra! no
  let bad := Finset.univ.filter fun a : Fin r → Finset (Fin n) =>
    (∀ j, a j ∈ F) ∧ ∀ m ≤ n, m < t + D a m
  have hbad : a₀ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, no⟩
  obtain ⟨a,ha,minimal⟩ := bad.exists_min_image (fun a => (C a).card) ⟨a₀,hbad⟩
  obtain ⟨rows, fail⟩ := (Finset.mem_filter.mp ha).2
  have common : t ≤ (C a).card := hF a rows
  have hne : (C a).Nonempty := Finset.card_pos.mp (by omega)
  let y := (C a).max' hne
  let l := y.val + 1
  have hy : y ∈ C a := (C a).max'_mem hne
  have hyall : ∀ j, y ∈ a j := (Finset.mem_filter.mp hy).2
  have hln : l ≤ n := y.isLt
  have top : C a ⊆ P l := by
    intro z hz
    have hzy : z.val ≤ y.val := (C a).le_max' z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hzy⟩
  let E := (P l).filter fun z => 1 < W a z
  have ene : E.Nonempty := by
    by_contra hn
    have ones : ∀ z ∈ P l, W a z ≤ 1 := fun z hz =>
      le_of_not_gt fun h => hn ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩
    have bound : D a l ≤ l - (C a).card := by
      unfold D
      rw [← Finset.sum_sdiff top,
        Finset.sum_eq_zero (fun z hz => zero a z hz : ∀ z ∈ C a, W a z = 0), add_zero]
      have hs := Finset.sum_le_card_nsmul (P l \ C a) (W a) 1
        (fun z hz => ones z (Finset.mem_sdiff.mp hz).1)
      rw [Finset.card_sdiff_of_subset top, show (P l).card = l from card_initial_segment hln] at hs
      simpa using hs
    have hc : (C a).card ≤ l := (Finset.card_le_card top).trans (le_of_eq (card_initial_segment hln))
    have := fail l hln
    omega
  let x := E.max' ene
  have hx : x ∈ E := E.max'_mem ene
  obtain ⟨hxP,hxW⟩ := Finset.mem_filter.mp hx
  have hxy : x < y := by
    have le : x.val < y.val+1 := (Finset.mem_filter.mp hxP).2
    have ne : x ≠ y := fun e => by rw [e,zero a y hy] at hxW; omega
    exact lt_of_le_of_ne (show x ≤ y from Nat.le_of_lt_succ le) ne
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hxW
  have hxi : x ∉ a i := (Finset.mem_filter.mp hi).2
  have hxj : x ∉ a j := (Finset.mem_filter.mp hj).2
  let b := Function.update a i (insert x ((a i).erase y))
  have rb (u : Fin r) : b u ∈ F := by
    by_cases hu : u = i
    · subst u
      simpa only [b,Function.update_self] using shift _ (rows i) x y hxy (hyall i) hxi
    · simpa only [b,Function.update_of_ne hu] using rows u
  have shrink : (C b).card < (C a).card := by
    have sub : C b ⊆ (C a).erase y := by
      intro z hz
      have allb : ∀ u, z ∈ b u := (Finset.mem_filter.mp hz).2
      have bi := allb i
      have bj := allb j
      simp only [b,Function.update_self,Finset.mem_insert,Finset.mem_erase] at bi
      rw [show b j = a j from Function.update_of_ne hij.symm _ _] at bj
      have nz : z ≠ x := fun e => hxj (e ▸ bj)
      have bz := bi.resolve_left nz
      refine Finset.mem_erase.mpr ⟨bz.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      intro u
      by_cases hu : u = i
      · subst u
        exact bz.2
      · simpa only [b,Function.update_of_ne hu] using allb u
    exact lt_of_le_of_lt (Finset.card_le_card sub) (Finset.card_erase_lt_of_mem hy)
  have delta (z : Fin n) : W b z + (if z = x then 1 else 0) =
      W a z + (if z = y then 1 else 0) := change_column a i hxy.ne hxi (hyall i) z
  have total (u : ℕ) : D b u + (if x.val < u then 1 else 0) =
      D a u + (if y.val < u then 1 else 0) := by
    have eq := Finset.sum_congr (s₁ := P u) rfl (fun z _ => delta z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at eq
    simpa only [D,P,Finset.mem_filter,Finset.mem_univ,true_and] using eq
  have equal : D b l = D a l := by
    have h := total l
    rw [if_pos (show x.val < l from (Finset.mem_filter.mp hxP).2),
      if_pos (show y.val < l from Nat.lt_succ_self _)] at h
    omega
  have still (m : ℕ) (hm : m ≤ n) : m < t + D b m := by
    have old := fail m hm
    have eq := total m
    have hxy' : x.val < y.val := hxy
    by_cases xe : x.val < m
    · by_cases ye : y.val < m
      · rw [if_pos xe,if_pos ye] at eq
        omega
      have ml : m ≤ l := by unfold l; omega
      have sub : P m ⊆ P l := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hz).2 ml⟩
      have each : ∀ z ∈ P l \ P m, W b z ≤ 1 := by
        intro z hz
        obtain ⟨hzl,hzm⟩ := Finset.mem_sdiff.mp hz
        have hzx : x < z := by
          have hge : m ≤ z.val := le_of_not_gt (fun h => hzm
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
          exact (show x.val < z.val from lt_of_lt_of_le xe hge)
        have dz := delta z
        rw [if_neg hzx.ne'] at dz
        by_cases zy : z = y
        · subst z
          rw [if_pos rfl, zero a y hy] at dz
          omega
        rw [if_neg zy] at dz
        have wa : W a z ≤ 1 := by
          by_contra! h
          exact (not_le_of_gt hzx) (E.le_max' z (Finset.mem_filter.mpr ⟨hzl,h⟩))
        omega
      have cap := Finset.sum_le_card_nsmul (P l \ P m) (W b) 1 each
      rw [Finset.card_sdiff_of_subset sub, show (P m).card = m from card_initial_segment hm,
        show (P l).card = l from card_initial_segment hln, smul_eq_mul, mul_one] at cap
      change (∑ z ∈ P l \ P m, W b z) ≤ l - m at cap
      have sumEq : (∑ z ∈ P l \ P m, W b z) + D b m = D b l := Finset.sum_sdiff sub
      have late := fail l hln
      omega
    · rw [if_neg xe, if_neg (by omega : ¬y.val < m)] at eq
      omega
  have hb : b ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rb,still⟩
  exact (not_le_of_gt shrink) (minimal b hb)

lemma missing_step {n : ℕ} (A : Finset (Fin n)) (j : Fin n) :
    ((Finset.univ.filter (fun z : Fin n => z.val < j.val+1)).filter
      (fun z => z ∉ A)).card =
    ((Finset.univ.filter (fun z : Fin n => z.val < j.val)).filter
      (fun z => z ∉ A)).card + (if j ∈ A then 0 else 1) := by
  have inc : Finset.univ.filter (fun z : Fin n => z.val < j.val+1) =
      insert j (Finset.univ.filter (fun z : Fin n => z.val < j.val)) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [inc,Finset.filter_insert]
  by_cases hj : j ∈ A
  · simp [hj]
  · rw [if_pos hj, if_neg hj, Finset.card_insert_of_notMem (by simp)]

/-- Decode a walk and an arbitrary set of missing initial elements.
This realizes every choice in the binomial weight, including walks
which start at zero or whose last point is already reached at time zero. -/
lemma decode {n k t : ℕ} (ht : t ≤ n) (hk : k ≤ n)
    (f : Fin (n-t+1) → Fin (n-k+1))
    (hend : (f (Fin.last (n-t))).val = n-k)
    (steps : ∀ j : Fin (n-t), (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1)
    (D : Finset (Fin n))
    (hD : D ∈ (Finset.univ.filter (fun x : Fin n => x.val < t)).powersetCard (f 0).val) :
    ∃ A : Finset (Fin n), A.card = k ∧
      (Finset.univ.filter (fun x : Fin n => x.val < t)).filter (fun x => x ∉ A) = D ∧
      ∀ m : Fin (n-t+1), ((Finset.univ.filter (fun x : Fin n => x.val < t+m.val)).filter
        (fun x => x ∉ A)).card = (f m).val := by
  let P := fun l : ℕ => Finset.univ.filter (fun x : Fin n => x.val < l)
  let A := Finset.univ.filter fun x : Fin n =>
    if h : x.val < t then x ∉ D else
      let j : Fin (n-t) := ⟨x.val-t,by omega⟩
      (f j.castSucc).val = (f j.succ).val
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hD
  have init : (P t).filter (fun x => x ∉ A) = D := by
    ext x
    by_cases hx : x.val < t
    · simp [P,A,hx]
    · have nx : x ∉ D := fun h => hx (Finset.mem_filter.mp (sub h)).2
      simp [P,hx,nx]
  have walk (m : Fin (n-t+1)) :
      ((P (t+m.val)).filter (fun x => x ∉ A)).card = (f m).val := by
    induction m using Fin.induction with
    | zero => simpa only [Fin.val_zero,Nat.add_zero,init] using sz
    | succ j ih =>
      let x : Fin n := ⟨t+j.val,by omega⟩
      have step : ((P (t+j.succ.val)).filter (fun x => x ∉ A)).card =
          ((P (t+j.castSucc.val)).filter (fun x => x ∉ A)).card +
            (if x ∈ A then 0 else 1) := missing_step A x
      have mem : x ∈ A ↔ (f j.castSucc).val = (f j.succ).val := by
        have h : ¬ x.val < t := by dsimp [x]; omega
        simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,dif_neg h]
        have eq : (⟨x.val-t,by omega⟩ : Fin (n-t)) = j := Fin.ext (by dsimp [x]; omega)
        simp only [eq]
      rw [step,ih,if_congr mem rfl rfl]
      have := steps j
      split_ifs <;> omega
  refine ⟨A,?_,init,walk⟩
  have last := walk (Fin.last (n-t))
  rw [hend,Fin.val_last,Nat.add_sub_of_le ht] at last
  have part := card_filter_mem_add_not_mem (P n) A
  rw [last, show (P n).filter (fun x => x ∈ A) = A by ext; simp [P],
    show (P n).card = n from card_initial_segment le_rfl] at part
  omega

/-- The trimmed profile together with the initial missing subset
determines the entire set. -/
lemma recover {n t : ℕ} (A B : Finset (Fin n))
    (init : (Finset.univ.filter (fun x : Fin n => x.val < t)).filter (fun x => x ∉ A) =
      (Finset.univ.filter (fun x : Fin n => x.val < t)).filter (fun x => x ∉ B))
    (same : ∀ m : Fin (n-t+1),
      ((Finset.univ.filter (fun x : Fin n => x.val < t+m.val)).filter (fun x => x ∉ A)).card =
      ((Finset.univ.filter (fun x : Fin n => x.val < t+m.val)).filter (fun x => x ∉ B)).card) :
    A = B := by
  ext x
  by_cases hx : x.val < t
  · have eq := Finset.ext_iff.mp init x
    simpa [hx] using not_congr eq
  let j : Fin (n-t) := ⟨x.val-t,by omega⟩
  have before := same j.castSucc
  have after := same j.succ
  rw [show t+j.castSucc.val = x.val by simp [j]; omega] at before
  rw [show t+j.succ.val = x.val+1 by simp [j]; omega, missing_step,missing_step,before] at after
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA,hB] at after ⊢

/-- Exact binomial mass of any collection of valid suffix walks on
the uniform layer. The statement uses an arbitrary encoding with the
specified values on k-sets, so the choice outside that layer is immaterial. -/
lemma weight_identity {n k t : ℕ} (ht : t ≤ n) (hk : k ≤ n)
    (code : Finset (Fin n) → Fin (n-t+1) → Fin (n-k+1))
    (spec : ∀ A : Finset (Fin n), A.card = k → ∀ m : Fin (n-t+1), (code A m).val =
      ((Finset.univ.filter (fun x : Fin n => x.val < t+m.val)).filter (fun x => x ∉ A)).card)
    (S : Finset (Fin (n-t+1) → Fin (n-k+1)))
    (valid : ∀ f ∈ S, (f (Fin.last (n-t))).val = n-k ∧
      ∀ j : Fin (n-t), (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => code A ∈ S)).card =
      ∑ f ∈ S, t.choose (f 0).val := by
  let P := Finset.univ.filter (fun x : Fin n => x.val < t)
  let D := fun A : Finset (Fin n) => P.filter (fun x => x ∉ A)
  let layer := (Finset.univ : Finset (Fin n)).powersetCard k
  rw [← Finset.sum_card_fiberwise_eq_card_filter layer S code]
  refine Finset.sum_congr rfl fun f hf => ?_
  have props (A : Finset (Fin n)) (ha : A ∈ layer.filter (fun A => code A = f)) :
      A.card = k ∧ code A = f := by
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_powersetCard.mp mem).2,eq⟩
  have wt : (P.powersetCard (f 0).val).card = t.choose (f 0).val := by
    rw [Finset.card_powersetCard,show P.card = t from card_initial_segment ht]
  rw [← wt]
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn D ?_ ?_
    · intro A hA
      obtain ⟨size,eq⟩ := props A hA
      refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,?_⟩
      rw [← eq,spec A size]
      rfl
    · intro A hA B hB e
      obtain ⟨a,ea⟩ := props A hA
      obtain ⟨b,eb⟩ := props B hB
      refine recover A B e fun m => ?_
      rw [← spec A a,← spec B b,ea,eb]
  · apply Finset.card_le_card_of_surjOn D
    intro E hE
    obtain ⟨last,step⟩ := valid f hf
    obtain ⟨A,size,eq,walk⟩ := decode ht hk f last step E hE
    refine ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,size⟩,?_⟩,eq⟩
    exact funext fun m => Fin.ext ((spec A size m).trans (walk m))
/-- The reverse implication of the mixed prefix property needs no
compression and no uniformity. A union bound suffices. -/
lemma common_of_cut {n r t m : ℕ} (a : Fin r → Finset (Fin n)) (hm : m ≤ n)
    (h : t + ∑ j, ((Finset.univ.filter (fun x : Fin n => x.val < m)).filter
      (fun x => x ∉ a j)).card ≤ m) :
    t ≤ (Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ a j)).card := by
  let P := Finset.univ.filter (fun x : Fin n => x.val < m)
  let C := Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ a j)
  let D := fun j : Fin r => P.filter (fun x => x ∉ a j)
  have cover : P ⊆ C ∪ Finset.univ.biUnion D := by
    intro x hx
    by_cases hall : ∀ i, x ∈ a i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall⟩)
    obtain ⟨i,hi⟩ := Classical.not_forall.mp hall
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ i,Finset.mem_filter.mpr ⟨hx,hi⟩⟩)
  have bound : P.card ≤ C.card + ∑ j, (D j).card :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  change t + ∑ j, (D j).card ≤ m at h
  rw [show P.card = m from card_initial_segment hm] at bound
  change t ≤ C.card
  omega

/-- A single new row is enough to witness failure of maximality.
Any other occurrence of that row can be filled by an old set, since
the chosen occurrence still enforces all its membership conditions. -/
lemma one_new_row {n r t : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hne : F.Nonempty) (hi : multiInter r t F) (hf : ¬multiInter r t (insert A F)) :
    ∃ (b : Fin r → Finset (Fin n)) (z : Fin r), (∀ j, b j ∈ F) ∧
      ∀ m ≤ n, m < t + ((Finset.univ.filter (fun x : Fin n => x.val < m)).filter
        (fun x => x ∉ A)).card + ∑ j ∈ Finset.univ.erase z,
          ((Finset.univ.filter (fun x : Fin n => x.val < m)).filter
            (fun x => x ∉ b j)).card := by
  obtain ⟨B,hB⟩ := hne
  unfold multiInter at hf
  push Not at hf
  obtain ⟨a,ha,small⟩ := hf
  have hex : ∃ j, a j ∉ F := by
    by_contra! all
    exact (not_lt_of_ge (hi a all)) small
  obtain ⟨z,hz⟩ := hex
  let b := fun j : Fin r => if a j ∈ F then a j else B
  let c := Function.update b z A
  have rows (j : Fin r) : b j ∈ F := by
    unfold b
    split_ifs with h
    · exact h
    · exact hB
  have sub : Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ c j) ⊆
      Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ a j) := by
    intro x hx
    have mem := (Finset.mem_filter.mp hx).2
    have hA : x ∈ A := by simpa [c] using mem z
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    rcases Finset.mem_insert.mp (ha j) with he | old
    · rwa [he]
    have ne : j ≠ z := fun e => hz (e ▸ old)
    simpa [c,ne,b,old] using mem j
  refine ⟨b,z,rows,?_⟩
  intro m hm
  let D := fun T : Finset (Fin n) =>
    ((Finset.univ.filter (fun x : Fin n => x.val < m)).filter (fun x => x ∉ T)).card
  have eq : (∑ j, D (c j)) = (∑ j ∈ Finset.univ.erase z, D (b j)) + D A := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z),show c z = A by simp [c]]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show c j = b j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  change m < t + D A + ∑ j ∈ Finset.univ.erase z, D (b j)
  by_contra! hn
  have cut : t + ∑ j, D (c j) ≤ m := by rw [eq]; omega
  exact (not_lt_of_ge ((common_of_cut c hm cut).trans (Finset.card_le_card sub))) small

/-- Once the zeroth Frankl cut fails, every dropped row increases
the guaranteed intersection by one. A common point at or to the right
of the first known hole can always be omitted by a shifted row. -/
lemma shorter_tuple {n r t s : ℕ} {F : Finset (Finset (Fin n))}
    (hr : multiInter r t F) (hs : s ≤ r)
    (shift : ∀ A ∈ F, ∀ x y : Fin n, x < y → y ∈ A → x ∉ A → insert x (A.erase y) ∈ F)
    {A : Finset (Fin n)} (hA : A ∈ F) {x : Fin n} (hx : x ∉ A) (hlt : x.val < t) :
    multiInter s (t+(r-s)) F := by
  induction hs using Nat.decreasingInduction with
  | self => simpa using hr
  | of_succ s h ih =>
    intro a ha
    let C := Finset.univ.filter (fun y : Fin n => ∀ j, y ∈ a j)
    have extend (B : Finset (Fin n)) (hB : B ∈ F) :
        t+(r-(s+1)) ≤ (C.filter (fun y => y ∈ B)).card := by
      let b : Fin (s+1) → Finset (Fin n) := Fin.cons B a
      have hmem (j : Fin (s+1)) : b j ∈ F := by
        cases j using Fin.cases with
        | zero => simpa [b] using hB
        | succ i => simpa [b] using ha i
      refine (ih b hmem).trans (Finset.card_le_card ?_)
      intro y hy
      have hall := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => by simpa [b] using hall i.succ⟩, by simpa [b] using hall 0⟩
    have size : t+(r-(s+1)) ≤ C.card :=
      (extend A hA).trans (Finset.card_filter_le _ _)
    have hex : ∃ y ∈ C, x ≤ y := by
      by_contra! no
      have sub : C ⊆ Finset.univ.filter (fun y : Fin n => y.val < x.val) :=
        fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,no y hy⟩
      have sm := Finset.card_le_card sub
      rw [card_initial_segment x.isLt.le] at sm
      omega
    obtain ⟨y,hy,hxy⟩ := hex
    have canSkip : ∃ B ∈ F, y ∉ B := by
      by_cases hmem : y ∈ A
      · have lt : x < y := lt_of_le_of_ne hxy (by intro e; exact hx (e.symm ▸ hmem))
        exact ⟨_,shift A hA x y lt hmem hx,by simp [lt.ne.symm]⟩
      · exact ⟨A,hA,hmem⟩
    obtain ⟨B,hB,hole⟩ := canSkip
    have drop : C.filter (fun z => z ∈ B) ⊂ C :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨y,hy,by simp [hole]⟩
    have strict := (extend B hB).trans_lt (Finset.card_lt_card drop)
    change t+(r-s) ≤ C.card
    omega
/- Pass to maximal suffix profiles under the pointwise order.
If a common cut works, no counting assumption is needed. Otherwise
invoke the weighted mixed-cut estimate only on the maxima. -/
set_option maxHeartbeats 3000000 in
lemma dense_bound (count : H2) {n k r t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t)
    (htk : t < k) (hkn : k < n) (hd : n+t+r < 2*k+3) (hu : n < t+r*(n-k))
    (F : Finset (Finset (Fin n))) (unif : ∀ A ∈ F, A.card = k)
    (inter : multiInter r t F)
    (sat : ∀ A : Finset (Fin n), A.card = k → A ∉ F → ¬multiInter r t (insert A F))
    (shift : ∀ A ∈ F, ∀ x y : Fin n, x < y → y ∈ A → x ∉ A → insert x (A.erase y) ∈ F) :
    ∃ i : ℕ, t+r*i ≤ n ∧ F.card ≤ (frankl n k r t i).card := by
  let P := fun m : ℕ => Finset.univ.filter (fun x : Fin n => x.val < m)
  let D := fun (A : Finset (Fin n)) (m : ℕ) => ((P m).filter (fun x => x ∉ A)).card
  let path := fun f : Fin (n-t+1) → Fin (n-k+1) =>
      (f 0).val ≤ t ∧ (f (Fin.last (n-t))).val = n-k ∧
      ∀ j : Fin (n-t), (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1
  let code := fun (A : Finset (Fin n)) (m : Fin (n-t+1)) =>
    (⟨min (D A (t+m.val)) (n-k),by omega⟩ : Fin (n-k+1))
  have full (A : Finset (Fin n)) (ha : A.card = k) : D A n = n-k := by
    have part := card_filter_mem_add_not_mem (P n) A
    rw [show (P n).filter (fun x => x ∈ A) = A by ext; simp [P],ha,
      show (P n).card = n from card_initial_segment le_rfl] at part
    unfold D
    omega
  have spec (A : Finset (Fin n)) (ha : A.card = k) (m : Fin (n-t+1)) :
      (code A m).val = D A (t+m.val) := by
    refine min_eq_left ?_
    rw [← full A ha]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (show P (t+m.val) ⊆ P n from fun x _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x.isLt⟩))
  have valid (A : Finset (Fin n)) (ha : A.card = k) : path (code A) := by
    refine ⟨?_,?_,?_⟩
    · rw [spec A ha, Fin.val_zero, Nat.add_zero]
      exact (Finset.card_filter_le (P t) _).trans (card_initial_segment (n:=n) (by omega : t ≤ n)).le
    · rw [spec A ha, Fin.val_last, Nat.add_sub_of_le (show t ≤ n by omega),full A ha]
    · intro j
      let x : Fin n := ⟨t+j.val,by omega⟩
      have step : D A (t+j.succ.val) = D A (t+j.castSucc.val) +
          (if x ∈ A then 0 else 1) := missing_step A x
      rw [spec A ha,spec A ha,step]
      split_ifs <;> omega
  have realize (q : Fin (n-t+1) → Fin (n-k+1)) (hq : path q) :
      ∃ A : Finset (Fin n), A.card = k ∧ code A = q := by
    have avail : (q 0).val ≤ (P t).card := by
      rw [show (P t).card = t from card_initial_segment (by omega)]
      exact hq.1
    obtain ⟨E,hE⟩ := Finset.powersetCard_nonempty.mpr avail
    obtain ⟨A,ha,_,walk⟩ := decode (htk.le.trans hkn.le) hkn.le q hq.2.1 hq.2.2 E hE
    exact ⟨A,ha,funext fun m => Fin.ext ((spec A ha m).trans (walk m))⟩
  have atCut (i : ℕ) (hi : r*i ≤ n-t) (A : Finset (Fin n)) (hA : A.card = k)
      (bound : (code A ⟨r*i,by omega⟩).val ≤ i) : A ∈ frankl n k r t i := by
    rw [spec A hA] at bound
    change D A (t+r*i) ≤ i at bound
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hA⟩,?_⟩
    have eq : A.filter (fun x => x.val < t+r*i) = (P (t+r*i)).filter (fun x => x ∈ A) := by
      ext z
      simp [P,and_comm]
    rw [eq]
    have part := card_filter_mem_add_not_mem (P (t+r*i)) A
    rw [show (P (t+r*i)).card = t+r*i from card_initial_segment (by omega)] at part
    have ar : (r-1)*i+i = r*i := by
      rw [← Nat.succ_mul, show (r-1).succ = r by omega]
    unfold D at bound
    omega
  let X := F.image code
  let M := X.filter (fun f => Maximal (fun g => g ∈ X) f)
  have above (A : Finset (Fin n)) (hA : A ∈ F) : ∃ f ∈ M, code A ≤ f := by
    obtain ⟨f, hle, hf⟩ := X.exists_le_maximal (Finset.mem_image_of_mem code hA)
    exact ⟨f,Finset.mem_filter.mpr ⟨hf.1,hf⟩,hle⟩
  have walkM (f : Fin (n-t+1) → Fin (n-k+1)) (hf : f ∈ M) : path f := by
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    exact valid A (unif A ha)
  by_cases barrier : ∀ i : ℕ, ∀ hi : r*i ≤ n-t,
      ∃ f ∈ M, i < (f ⟨r*i,by omega⟩).val
  · have antichain : ∀ f ∈ M, ∀ g ∈ M, f ≤ g → f = g := by
      intro f hf g hgm le
      have maxf : Maximal (fun x => x ∈ X) f := (Finset.mem_filter.mp hf).2
      exact le_antisymm le (maxf.2 (Finset.mem_filter.mp hgm).1 le)
    obtain ⟨f₀,hf₀,d₀⟩ := barrier 0 (by simp)
    obtain ⟨B,hB,he₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf₀).1
    rw [← he₀,spec B (unif B hB)] at d₀
    change 0 < ((P (t+r*0)).filter (fun x => x ∉ B)).card at d₀
    rw [Nat.mul_zero,Nat.add_zero] at d₀
    obtain ⟨x,hx⟩ := Finset.card_pos.mp d₀
    obtain ⟨hP,hxB⟩ := Finset.mem_filter.mp hx
    have hxt : x.val < t := (Finset.mem_filter.mp hP).2
    have mixed (s : ℕ) (hs : s ≤ r) (b : Fin s → Fin (n-t+1) → Fin (n-k+1))
        (hb : ∀ i, b i ∈ M) :
        ∃ m : Fin (n-t+1), r-s + ∑ i, (b i m).val ≤ m.val := by
      have pre (i : Fin s) : ∃ A ∈ F, code A = b i :=
        Finset.mem_image.mp (Finset.mem_filter.mp (hb i)).1
      choose a ha he using pre
      have strong := shorter_tuple inter hs shift hB hxB hxt
      obtain ⟨m,hm,hw⟩ := mixed_prefix (by omega) strong shift a ha
      let l : Fin (n-t+1) := ⟨m-t,by omega⟩
      have col (j : Fin s) : (b j l).val = D (a j) m := by
        rw [← he,spec _ (unif _ (ha j)),show t+l.val = m by dsimp [l]; omega]
      refine ⟨l,?_⟩
      simp only [col]
      change t+(r-s) + ∑ j, D (a j) m ≤ m at hw
      dsimp [l]
      omega
    have saturated (q : Fin (n-t+1) → Fin (n-k+1)) (hq : path q)
        (hout : ∀ f ∈ M, ¬ q ≤ f) :
        ∃ (b : Fin r → Fin (n-t+1) → Fin (n-k+1)) (z : Fin r),
          (∀ j, b j ∈ M) ∧ ∀ m : Fin (n-t+1),
            m.val < (q m).val + ∑ j ∈ Finset.univ.erase z, (b j m).val := by
      obtain ⟨A,hA,ca⟩ := realize q hq
      have out : A ∉ F := by
        intro mem
        obtain ⟨f,hf,hle⟩ := above A mem
        exact hout f hf (ca ▸ hle)
      obtain ⟨a,z,ha,cert⟩ := one_new_row ⟨B,hB⟩ inter (sat A hA out)
      choose b hb dom using fun j => above _ (ha j)
      refine ⟨b,z,hb,?_⟩
      intro m
      rw [← ca,spec A hA]
      have inc : (∑ j ∈ Finset.univ.erase z, D (a j) (t+m.val)) ≤
          ∑ j ∈ Finset.univ.erase z, (b j m).val := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← spec _ (unif _ (ha j))]
        exact dom j m
      have lt : t+m.val < t+D A (t+m.val) +
          ∑ j ∈ Finset.univ.erase z, D (a j) (t+m.val) := cert _ (by omega)
      omega
    obtain ⟨i,hi,bound⟩ := count (n-t) (n-k) r t hr ht (by omega) (by omega) (by omega)
      M walkM antichain mixed barrier saturated
    let S := Finset.univ.filter (fun f : Fin (n-t+1) → Fin (n-k+1) =>
      path f ∧ ∃ g ∈ M, f ≤ g)
    let T := Finset.univ.filter (fun f : Fin (n-t+1) → Fin (n-k+1) =>
      path f ∧ (f ⟨r*i,by omega⟩).val ≤ i)
    let layer := (Finset.univ : Finset (Fin n)).powersetCard k
    have small : F ⊆ layer.filter (fun A => code A ∈ S) := by
      intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,unif A hA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid _ (unif A hA),above A hA⟩⟩
    have large : layer.filter (fun A => code A ∈ T) ⊆ frankl n k r t i := by
      intro A hA
      obtain ⟨mem,hs⟩ := Finset.mem_filter.mp hA
      exact atCut i hi A (Finset.mem_powersetCard.mp mem).2 (Finset.mem_filter.mp hs).2.2
    refine ⟨i,by omega,(Finset.card_le_card small).trans (le_trans ?_ (Finset.card_le_card large))⟩
    rw [weight_identity (by omega) hkn.le code spec S (fun _ h => (Finset.mem_filter.mp h).2.1.2),
      weight_identity (by omega) hkn.le code spec T (fun _ h => (Finset.mem_filter.mp h).2.1.2)]
    exact bound
  · push Not at barrier
    obtain ⟨i,hi,hall⟩ := barrier
    refine ⟨i,by omega,Finset.card_le_card ?_⟩
    intro A hA
    obtain ⟨f,hf,hle⟩ := above A hA
    let m : Fin (n-t+1) := ⟨r*i,by omega⟩
    exact atCut i hi A (unif A hA) (le_trans
      (show (code A m).val ≤ (f m).val from hle m) (hall f hf))

theorem main : H1 → H2 → type_of% @OMA.S_mo_21520.main := by
  intro known count n k r t hr ht htk hkn F unif inter
  by_cases hk : 2*k+3 ≤ n+t+r
  · exact known n k r t hr ht htk hkn hk F unif inter
  by_cases hp : t+r*(n-k) ≤ n
  · refine ⟨n-k,hp,?_⟩
    rw [frankl_pigeonhole_eq_powersetCard (by omega) hkn hp]
    exact Finset.card_le_card fun A hA =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,unif A hA⟩
  have hr' : 3 ≤ r := by
    by_contra! h
    rw [show r = 2 by omega] at hp
    omega
  have hkn' : k < n := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero] at hp
    omega
  let pool := Finset.univ.filter fun U : Finset (Finset (Fin n)) =>
    (∀ A ∈ U, A.card = k) ∧ multiInter r t U
  have first : F ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,unif,inter⟩
  obtain ⟨U,hU,largest⟩ := pool.exists_max_image Finset.card ⟨F,first⟩
  obtain ⟨uniform,good⟩ := (Finset.mem_filter.mp hU).2
  obtain ⟨G,hG,hsize,hinter,shift⟩ := compress U uniform good
  have sat (A : Finset (Fin n)) (hA : A.card = k) (out : A ∉ G) :
      ¬multiInter r t (insert A G) := by
    intro contra
    have ins : insert A G ∈ pool := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,contra⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | old
      · exact hA
      · exact hsize _ old
    have h := largest _ ins
    rw [Finset.card_insert_of_notMem out,hG] at h
    omega
  obtain ⟨i,hi,hle⟩ := dense_bound count hr' ht (by omega) hkn' (by omega)
    (by omega) G hsize hinter sat shift
  exact ⟨i,hi,(largest F first).trans (hG ▸ hle)⟩

end OMA.R_mo_21520_R3
