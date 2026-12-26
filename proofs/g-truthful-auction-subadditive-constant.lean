import OMAStatements.S_g_truthful_auction_subadditive_constant

namespace GTruthfulAuctionProof

open OMA.S_g_truthful_auction_subadditive_constant

/-- The fixed family of at most `m + 2` queried bundles: empty, grand bundle, and singletons. -/
def queryFamily (m : ℕ) : Finset (Finset (Fin m)) :=
  insert ∅ (insert Finset.univ (Finset.univ.image (fun j : Fin m => ({j} : Finset (Fin m)))))

lemma card_queryFamily_le (m : ℕ) : (queryFamily m).card ≤ m + 2 := by
  unfold queryFamily
  have h1 : (Finset.univ.image (fun j : Fin m => ({j} : Finset (Fin m)))).card ≤ m := by
    calc (Finset.univ.image (fun j : Fin m => ({j} : Finset (Fin m)))).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  have h2 := Finset.card_insert_le (∅ : Finset (Fin m))
    (insert Finset.univ (Finset.univ.image (fun j : Fin m => ({j} : Finset (Fin m)))))
  have h3 := Finset.card_insert_le (Finset.univ : Finset (Fin m))
    (Finset.univ.image (fun j : Fin m => ({j} : Finset (Fin m))))
  omega

lemma empty_mem_queryFamily (m : ℕ) : (∅ : Finset (Fin m)) ∈ queryFamily m :=
  Finset.mem_insert_self _ _

lemma univ_mem_queryFamily (m : ℕ) : (Finset.univ : Finset (Fin m)) ∈ queryFamily m :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma singleton_mem_queryFamily {m : ℕ} (j : Fin m) :
    ({j} : Finset (Fin m)) ∈ queryFamily m :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

lemma card_le_one_mem_queryFamily {m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ 1) :
    S ∈ queryFamily m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    exact empty_mem_queryFamily m
  · rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
    exact singleton_mem_queryFamily j

/-- Restrict a valuation profile to `queryFamily m`, setting all other bundle values to `0`. -/
def restrictQ {n m : ℕ} (v : ValProfile n m) : ValProfile n m :=
  fun i S => if S ∈ queryFamily m then v i S else 0

lemma restrictQ_eq_of_mem {n m : ℕ} (v : ValProfile n m) (i : Fin n) {S : Finset (Fin m)}
    (hS : S ∈ queryFamily m) : restrictQ v i S = v i S := by
  simp [restrictQ, hS]

lemma restrictQ_eq_of_agree {n m : ℕ} {v v' : ValProfile n m}
    (h : ∀ i : Fin n, ∀ S ∈ queryFamily m, v i S = v' i S) :
    restrictQ v = restrictQ v' := by
  funext i S
  simp only [restrictQ]
  split_ifs with hS
  · exact h i S hS
  · rfl

/-- The empty allocation. -/
def emptyAlloc (n m : ℕ) : Allocation n m := fun _ => ∅

/-- The grand-bundle allocation giving all items to bidder `k`. -/
def grandBundle {n m : ℕ} (k : Fin n) : Allocation n m :=
  fun i => if i = k then Finset.univ else ∅

/-- The MIR range: valid allocations that are either unit-demand or give the grand bundle to one bidder. -/
def InRange {n m : ℕ} (A : Allocation n m) : Prop :=
  ValidAlloc A ∧
    ((∀ i : Fin n, (A i).card ≤ 1) ∨
     (∃ k : Fin n, A = grandBundle k))

lemma emptyAlloc_inRange (n m : ℕ) : InRange (emptyAlloc n m) := by
  refine ⟨fun _ _ _ => Finset.disjoint_empty_left _, Or.inl (fun _ => ?_)⟩
  simp [emptyAlloc]

lemma grandBundle_inRange {n m : ℕ} (k : Fin n) : InRange (grandBundle (m := m) k) := by
  refine ⟨fun i j hij => ?_, Or.inr ⟨k, rfl⟩⟩
  by_cases hik : i = k
  · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
    simp [grandBundle, hjk]
  · simp [grandBundle, hik]

lemma inRange_mem_queryFamily {n m : ℕ} {A : Allocation n m} (hA : InRange A) (i : Fin n) :
    A i ∈ queryFamily m := by
  rcases hA.2 with hunit | ⟨k, rfl⟩
  · exact card_le_one_mem_queryFamily (hunit i)
  · simp only [grandBundle]
    split_ifs
    · exact univ_mem_queryFamily m
    · exact empty_mem_queryFamily m

lemma inRange_update_empty {n m : ℕ} {A : Allocation n m} (hA : InRange A) (i : Fin n) :
    InRange (Function.update A i ∅) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · by_cases hai : a = i
    · subst hai
      simp
    · by_cases hbi : b = i
      · subst hbi
        simp
      · simp [hai, hbi, hA.1 a b hab]
  · rcases hA.2 with hunit | ⟨k, rfl⟩
    · left
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hunit j]
    · by_cases hik : i = k
      · subst hik
        left
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, grandBundle]
      · right
        refine ⟨k, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [grandBundle, hik]
        · simp [hji]

/-- The finite set of all allocations in the MIR range. -/
noncomputable def rangeFinset (n m : ℕ) : Finset (Allocation n m) :=
  letI : DecidablePred (InRange (n := n) (m := m)) := Classical.decPred _
  Finset.univ.filter InRange

lemma mem_rangeFinset {n m : ℕ} {A : Allocation n m} :
    A ∈ rangeFinset n m ↔ InRange A := by
  unfold rangeFinset
  simp

lemma rangeFinset_nonempty (n m : ℕ) : (rangeFinset n m).Nonempty :=
  ⟨emptyAlloc n m, mem_rangeFinset.mpr (emptyAlloc_inRange n m)⟩

lemma welfare_restrictQ_of_inRange {n m : ℕ} (v : ValProfile n m) {A : Allocation n m}
    (hA : InRange A) : welfare (restrictQ v) A = welfare v A := by
  unfold welfare
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact restrictQ_eq_of_mem v i (inRange_mem_queryFamily hA i)

/-- Raw MIR allocation maximizing welfare over `rangeFinset n m`. -/
noncomputable def mirAllocRaw {n m : ℕ} (w : ValProfile n m) : Allocation n m :=
  Classical.choose
    (Finset.exists_max_image (rangeFinset n m) (welfare w) (rangeFinset_nonempty n m))

lemma mirAllocRaw_mem {n m : ℕ} (w : ValProfile n m) :
    mirAllocRaw w ∈ rangeFinset n m :=
  (Classical.choose_spec
    (Finset.exists_max_image (rangeFinset n m) (welfare w) (rangeFinset_nonempty n m))).1

lemma mirAllocRaw_inRange {n m : ℕ} (w : ValProfile n m) :
    InRange (mirAllocRaw w) :=
  mem_rangeFinset.mp (mirAllocRaw_mem w)

lemma mirAllocRaw_max {n m : ℕ} (w : ValProfile n m) {B : Allocation n m}
    (hB : InRange B) : welfare w B ≤ welfare w (mirAllocRaw w) :=
  (Classical.choose_spec
    (Finset.exists_max_image (rangeFinset n m) (welfare w) (rangeFinset_nonempty n m))).2
    B (mem_rangeFinset.mpr hB)

/-- Sum of other bidders' values under allocation `A`. -/
def othersWelfare {n m : ℕ} (w : ValProfile n m) (i : Fin n) (A : Allocation n m) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w j (A j)

lemma welfare_eq_add_others {n m : ℕ} (w : ValProfile n m) (i : Fin n) (A : Allocation n m) :
    welfare w A = w i (A i) + othersWelfare w i A := by
  unfold welfare othersWelfare
  exact (Finset.add_sum_erase Finset.univ (fun j => w j (A j)) (Finset.mem_univ i)).symm

lemma othersWelfare_restrictQ_of_inRange {n m : ℕ} (v : ValProfile n m) (i : Fin n)
    {A : Allocation n m} (hA : InRange A) :
    othersWelfare (restrictQ v) i A = othersWelfare v i A := by
  unfold othersWelfare
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact restrictQ_eq_of_mem v j (inRange_mem_queryFamily hA j)

lemma othersWelfare_update {n m : ℕ} (v : ValProfile n m) (i : Fin n)
    (u' : Finset (Fin m) → ℝ) (A : Allocation n m) :
    othersWelfare (Function.update v i u') i A = othersWelfare v i A := by
  unfold othersWelfare
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hji]

/-- Clarke pivot term for bidder `i` over the MIR range. -/
noncomputable def clarkePivot {n m : ℕ} (w : ValProfile n m) (i : Fin n) : ℝ :=
  (rangeFinset n m).sup' (rangeFinset_nonempty n m) (othersWelfare w i)

lemma clarkePivot_restrictQ {n m : ℕ} (v : ValProfile n m) (i : Fin n) :
    clarkePivot (restrictQ v) i = clarkePivot v i := by
  unfold clarkePivot
  refine Finset.sup'_congr (rangeFinset_nonempty n m) rfl (fun A hA => ?_)
  exact othersWelfare_restrictQ_of_inRange v i (mem_rangeFinset.mp hA)

lemma clarkePivot_update {n m : ℕ} (v : ValProfile n m) (i : Fin n)
    (u' : Finset (Fin m) → ℝ) :
    clarkePivot (Function.update v i u') i = clarkePivot v i := by
  unfold clarkePivot
  refine Finset.sup'_congr (rangeFinset_nonempty n m) rfl (fun A _ => ?_)
  exact othersWelfare_update v i u' A

/-- Raw Clarke-pivot VCG payment over the MIR range. -/
noncomputable def mirPayRaw {n m : ℕ} (w : ValProfile n m) (i : Fin n) : ℝ :=
  clarkePivot w i - othersWelfare w i (mirAllocRaw w)

/-- The Dobzinski-Nisan-Schapira MIR-VCG mechanism evaluated via `queryFamily m`. -/
noncomputable def dnsMechanism (n m : ℕ) : Mechanism n m where
  alloc v := mirAllocRaw (restrictQ v)
  pay v := mirPayRaw (restrictQ v)
  valid v := (mirAllocRaw_inRange (restrictQ v)).1

lemma dnsMechanism_alloc_inRange {n m : ℕ} (v : ValProfile n m) :
    InRange ((dnsMechanism n m).alloc v) :=
  mirAllocRaw_inRange (restrictQ v)

lemma dnsMechanism_max {n m : ℕ} (v : ValProfile n m) {B : Allocation n m} (hB : InRange B) :
    welfare v B ≤ welfare v ((dnsMechanism n m).alloc v) := by
  have h1 := mirAllocRaw_max (restrictQ v) hB
  rw [welfare_restrictQ_of_inRange v hB,
      welfare_restrictQ_of_inRange v (mirAllocRaw_inRange (restrictQ v))] at h1
  exact h1

lemma dnsMechanism_pay_eq {n m : ℕ} (v : ValProfile n m) (i : Fin n) :
    (dnsMechanism n m).pay v i =
      clarkePivot v i - othersWelfare v i ((dnsMechanism n m).alloc v) := by
  change mirPayRaw (restrictQ v) i = _
  unfold mirPayRaw
  rw [clarkePivot_restrictQ v i,
      othersWelfare_restrictQ_of_inRange v i (mirAllocRaw_inRange (restrictQ v))]
  rfl

lemma dnsMechanism_truthful (n m : ℕ) : Truthful (dnsMechanism n m) := by
  intro v i u'
  set v' := Function.update v i u'
  rw [dnsMechanism_pay_eq v' i, dnsMechanism_pay_eq v i]
  rw [clarkePivot_update v i u', othersWelfare_update v i u']
  have hmax : welfare v ((dnsMechanism n m).alloc v') ≤
      welfare v ((dnsMechanism n m).alloc v) :=
    dnsMechanism_max v (dnsMechanism_alloc_inRange v')
  rw [welfare_eq_add_others v i ((dnsMechanism n m).alloc v'),
      welfare_eq_add_others v i ((dnsMechanism n m).alloc v)] at hmax
  linarith

lemma dnsMechanism_ir (n m : ℕ) : IndividuallyRational (dnsMechanism n m) := by
  intro v hv i
  rw [dnsMechanism_pay_eq v i]
  constructor
  · have hle : othersWelfare v i ((dnsMechanism n m).alloc v) ≤ clarkePivot v i :=
      Finset.le_sup' (othersWelfare v i)
        (mem_rangeFinset.mpr (dnsMechanism_alloc_inRange v))
    linarith
  · have hpivot : clarkePivot v i ≤ welfare v ((dnsMechanism n m).alloc v) := by
      unfold clarkePivot
      refine Finset.sup'_le _ _ (fun B hB => ?_)
      have hBin : InRange B := mem_rangeFinset.mp hB
      have hB' : InRange (Function.update B i ∅) := inRange_update_empty hBin i
      have hmax := dnsMechanism_max v hB'
      have hw : welfare v (Function.update B i ∅) = othersWelfare v i B := by
        rw [welfare_eq_add_others v i (Function.update B i ∅)]
        have h0 : v i (Function.update B i ∅ i) = 0 := by
          simp [(hv i).1]
        have ho : othersWelfare v i (Function.update B i ∅) = othersWelfare v i B := by
          unfold othersWelfare
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hji]
        linarith
      linarith
    rw [welfare_eq_add_others v i ((dnsMechanism n m).alloc v)] at hpivot
    linarith

lemma dnsMechanism_queries (n m : ℕ) : UsesValueQueries (dnsMechanism n m) (m + 2) := by
  refine ⟨queryFamily m, card_queryFamily_le m, fun v v' h => ?_⟩
  have hr : restrictQ v = restrictQ v' := restrictQ_eq_of_agree h
  simp [dnsMechanism, hr]

lemma subadditive_nonneg {m : ℕ} {u : Finset (Fin m) → ℝ} (hu : IsSubadditive u)
    (S : Finset (Fin m)) : 0 ≤ u S := by
  have h := hu.2.1 ∅ S (Finset.empty_subset S)
  linarith [hu.1]

lemma subadditive_le_sum_singletons {m : ℕ} {u : Finset (Fin m) → ℝ} (hu : IsSubadditive u)
    (S : Finset (Fin m)) : u S ≤ ∑ j ∈ S, u {j} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hu.1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : insert a s = {a} ∪ s := by ext x; simp
    have h2 : u ({a} ∪ s) ≤ u {a} + u s := hu.2.2 {a} s
    rw [h1]
    linarith

lemma dnsMechanism_welfare_nonneg {n m : ℕ} {v : ValProfile n m} (hv : AllSubadditive v) :
    0 ≤ welfare v ((dnsMechanism n m).alloc v) := by
  have h := dnsMechanism_max v (emptyAlloc_inRange n m)
  have h0 : welfare v (emptyAlloc n m) = 0 := by
    unfold welfare emptyAlloc
    exact Finset.sum_eq_zero (fun i _ => (hv i).1)
  linarith

lemma val_univ_le_dnsMechanism {n m : ℕ} {v : ValProfile n m} (hv : AllSubadditive v)
    (k : Fin n) : v k Finset.univ ≤ welfare v ((dnsMechanism n m).alloc v) := by
  have h := dnsMechanism_max v (grandBundle_inRange (m := m) k)
  have hg : welfare v (grandBundle k) = v k Finset.univ := by
    unfold welfare grandBundle
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, v i (if i = k then Finset.univ else ∅) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      simp [hik, (hv i).1]
    simp [hrest]
  linarith

lemma welfare_le_n_mul_dnsMechanism {n m : ℕ} {v : ValProfile n m} (hv : AllSubadditive v)
    (A : Allocation n m) :
    welfare v A ≤ (n : ℝ) * welfare v ((dnsMechanism n m).alloc v) := by
  calc welfare v A
      = ∑ i : Fin n, v i (A i) := rfl
    _ ≤ ∑ i : Fin n, v i Finset.univ :=
        Finset.sum_le_sum (fun i _ => (hv i).2.1 (A i) Finset.univ (Finset.subset_univ _))
    _ ≤ ∑ _i : Fin n, welfare v ((dnsMechanism n m).alloc v) :=
        Finset.sum_le_sum (fun i _ => val_univ_le_dnsMechanism hv i)
    _ = (n : ℝ) * welfare v ((dnsMechanism n m).alloc v) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Best singleton allocation for bidders in `S` whose bundle in `A` is nonempty. -/
noncomputable def bestSingletonAlloc {n m : ℕ} (v : ValProfile n m) (A : Allocation n m)
    (S : Finset (Fin n)) : Allocation n m :=
  fun i =>
    if h : i ∈ S ∧ (A i).Nonempty then
      {Classical.choose (Finset.exists_max_image (A i) (fun j => v i {j}) h.2)}
    else ∅

lemma bestSingletonAlloc_subset {n m : ℕ} (v : ValProfile n m) (A : Allocation n m)
    (S : Finset (Fin n)) (i : Fin n) : bestSingletonAlloc v A S i ⊆ A i := by
  unfold bestSingletonAlloc
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr
      (Classical.choose_spec (Finset.exists_max_image (A i) (fun j => v i {j}) h.2)).1
  · exact Finset.empty_subset _

lemma bestSingletonAlloc_inRange {n m : ℕ} (v : ValProfile n m) {A : Allocation n m}
    (hA : ValidAlloc A) (S : Finset (Fin n)) :
    InRange (bestSingletonAlloc v A S) := by
  refine ⟨fun i j hij =>
    (hA i j hij).mono (bestSingletonAlloc_subset v A S i) (bestSingletonAlloc_subset v A S j),
    Or.inl (fun i => ?_)⟩
  unfold bestSingletonAlloc
  split_ifs <;> simp

lemma welfare_le_two_sqrt_mul_dnsMechanism {n m : ℕ} {v : ValProfile n m} (hv : AllSubadditive v)
    {A : Allocation n m} (hA : ValidAlloc A) :
    welfare v A ≤ 2 * Real.sqrt (m : ℝ) * welfare v ((dnsMechanism n m).alloc v) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : welfare v A = 0 := by
      unfold welfare
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hAi : A i = ∅ := Finset.eq_empty_of_isEmpty (A i)
      rw [hAi, (hv i).1]
    simp [h0]
  · classical
    set s : ℝ := Real.sqrt (m : ℝ)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hspos : 0 < s := Real.sqrt_pos.mpr hmpos
    have hss : s * s = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hmpos)
    have hw0 : 0 ≤ welfare v ((dnsMechanism n m).alloc v) := dnsMechanism_welfare_nonneg hv
    set L : Finset (Fin n) := Finset.univ.filter (fun i => s ≤ ((A i).card : ℝ))
    set S : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (s ≤ ((A i).card : ℝ)))
    have hsplit : welfare v A = (∑ i ∈ L, v i (A i)) + (∑ i ∈ S, v i (A i)) := by
      unfold welfare
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => s ≤ ((A i).card : ℝ)) (fun i => v i (A i))).symm
    have hLcard : (L.card : ℝ) ≤ s := by
      have hdisj : Set.PairwiseDisjoint (L : Set (Fin n)) A := by
        intro i _ j _ hij
        exact hA i j hij
      have hsum_nat : ∑ i ∈ L, (A i).card ≤ m := by
        rw [← Finset.card_biUnion hdisj]
        calc (L.biUnion A).card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      have hsum_real : ∑ i ∈ L, ((A i).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hsum_nat
      have hmul : (L.card : ℝ) * s ≤ s * s := by
        calc (L.card : ℝ) * s
            = ∑ _i ∈ L, s := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ L, ((A i).card : ℝ) :=
              Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
          _ ≤ (m : ℝ) := hsum_real
          _ = s * s := hss.symm
      exact le_of_mul_le_mul_right hmul hspos
    have hLsum : ∑ i ∈ L, v i (A i) ≤ s * welfare v ((dnsMechanism n m).alloc v) := by
      calc ∑ i ∈ L, v i (A i)
          ≤ ∑ i ∈ L, v i Finset.univ :=
            Finset.sum_le_sum (fun i _ => (hv i).2.1 (A i) Finset.univ (Finset.subset_univ _))
        _ ≤ ∑ _i ∈ L, welfare v ((dnsMechanism n m).alloc v) :=
            Finset.sum_le_sum (fun i _ => val_univ_le_dnsMechanism hv i)
        _ = (L.card : ℝ) * welfare v ((dnsMechanism n m).alloc v) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ s * welfare v ((dnsMechanism n m).alloc v) :=
            mul_le_mul_of_nonneg_right hLcard hw0
    set U : Allocation n m := bestSingletonAlloc v A S
    have hSsum : ∑ i ∈ S, v i (A i) ≤ s * welfare v ((dnsMechanism n m).alloc v) := by
      have hpt : ∀ i ∈ S, v i (A i) ≤ s * v i (U i) := by
        intro i hi
        have hcard : ((A i).card : ℝ) ≤ s :=
          le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
        by_cases hne : (A i).Nonempty
        · have hcond : i ∈ S ∧ (A i).Nonempty := ⟨hi, hne⟩
          set jstar := Classical.choose (Finset.exists_max_image (A i) (fun j => v i {j}) hne)
          have hjmax : ∀ j ∈ A i, v i {j} ≤ v i {jstar} :=
            (Classical.choose_spec (Finset.exists_max_image (A i) (fun j => v i {j}) hne)).2
          have hUi : U i = {jstar} := by
            simp [U, bestSingletonAlloc, hcond, jstar]
          rw [hUi]
          calc v i (A i)
              ≤ ∑ j ∈ A i, v i {j} := subadditive_le_sum_singletons (hv i) (A i)
            _ ≤ ∑ _j ∈ A i, v i {jstar} := Finset.sum_le_sum (fun j hj => hjmax j hj)
            _ = ((A i).card : ℝ) * v i {jstar} := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ s * v i {jstar} :=
                mul_le_mul_of_nonneg_right hcard (subadditive_nonneg (hv i) {jstar})
        · have hempty : A i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty, (hv i).1]
          exact mul_nonneg (le_of_lt hspos) (subadditive_nonneg (hv i) (U i))
      have hUsum : ∑ i ∈ S, v i (U i) ≤ welfare v U :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => subadditive_nonneg (hv i) (U i))
      have hUmax : welfare v U ≤ welfare v ((dnsMechanism n m).alloc v) :=
        dnsMechanism_max v (bestSingletonAlloc_inRange v hA S)
      calc ∑ i ∈ S, v i (A i)
          ≤ ∑ i ∈ S, s * v i (U i) := Finset.sum_le_sum hpt
        _ = s * ∑ i ∈ S, v i (U i) := (Finset.mul_sum S _ s).symm
        _ ≤ s * welfare v U := mul_le_mul_of_nonneg_left hUsum (le_of_lt hspos)
        _ ≤ s * welfare v ((dnsMechanism n m).alloc v) :=
            mul_le_mul_of_nonneg_left hUmax (le_of_lt hspos)
    linarith

lemma dnsMechanism_approx (n m : ℕ) (v : ValProfile n m) (hv : AllSubadditive v) :
    optWelfare v ≤ 2 * Real.sqrt (m : ℝ) * welfare v ((dnsMechanism n m).alloc v) ∧
    optWelfare v ≤ (n : ℝ) * welfare v ((dnsMechanism n m).alloc v) := by
  constructor
  · unfold optWelfare
    exact Finset.sup'_le _ _ (fun A _ => welfare_le_two_sqrt_mul_dnsMechanism hv A.2)
  · unfold optWelfare
    exact Finset.sup'_le _ _ (fun A _ => welfare_le_n_mul_dnsMechanism hv A.1)

end GTruthfulAuctionProof

theorem OMA.solution : type_of% @OMA.S_g_truthful_auction_subadditive_constant.main := by
  intro n m
  exact ⟨GTruthfulAuctionProof.dnsMechanism n m,
    GTruthfulAuctionProof.dnsMechanism_truthful n m,
    GTruthfulAuctionProof.dnsMechanism_ir n m,
    GTruthfulAuctionProof.dnsMechanism_queries n m,
    GTruthfulAuctionProof.dnsMechanism_approx n m⟩
