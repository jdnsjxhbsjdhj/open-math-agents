import OMAStatements.S_oeis_a371823
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Reduction oeis-a371823.R2. A three-quarter increment test and two boundary cuts.
-- Credit: @qtyan0721 (OpenAI Codex).
-- Uses @bdharris26's breadth proof and the rank standardization argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a371823.R1.lean (via LTS Wiki)
-- Bevan, Homberger and Tenner, Theorem 2.22 (arXiv:1608.06931).
-- @blakestone-x suggested applying that characterization to this question.

namespace OMA.R_oeis_a371823_R2
open OMA.S_oeis_a371823 Finset

theorem pattern_model : ∃ F : List ℕ → List ℕ,
    (∀ {x y}, SamePattern x y → F x = F y) ∧
    (∀ {x y}, F x = F y → SamePattern x y) ∧
    (∀ σ : List ℕ, σ.Nodup → ∀ k, numPatterns k σ = ((σ.sublistsLen k).toFinset.image F).card) ∧
    (∀ σ : List ℕ, σ.Nodup → patternDensity σ = (σ.sublists.toFinset.image F).card) := by
  classical
  let rankAt (xs : List ℕ) (i : Fin xs.length) : ℕ :=
    (univ.filter fun j : Fin xs.length => xs.get j < xs.get i).card + 1

  let standard (xs : List ℕ) : List ℕ := List.ofFn (rankAt xs)

  have rank_lt {xs : List ℕ} {i j : Fin xs.length} (h : xs.get i < xs.get j) :
      rankAt xs i < rankAt xs j := by
    apply Nat.add_lt_add_right
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans h⟩
    intro he
    have hi : i ∈ univ.filter (fun t : Fin xs.length => xs.get t < xs.get j) :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← he] at hi
    simp at hi

  have rank_lt_iff {xs : List ℕ} {i j : Fin xs.length} :
      rankAt xs i < rankAt xs j ↔ xs.get i < xs.get j := by
    refine ⟨fun h => ?_,rank_lt⟩
    rcases lt_trichotomy (xs.get i) (xs.get j) with hi | he | hi
    · exact hi
    · exact (h.ne (by unfold rankAt; rw [he])).elim
    · exact (asymm h (rank_lt hi)).elim

  have rank_le {xs : List ℕ} (i : Fin xs.length) : rankAt xs i ≤ xs.length := by
    have h : (univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
      intro he
      have hi : i ∈ (univ : Finset (Fin xs.length)) := mem_univ _
      rw [← he] at hi
      simp at hi
    simpa [rankAt,Nat.add_one_le_iff] using card_lt_card h

  have standard_perm {xs : List ℕ} (hn : xs.Nodup) :
      IsPermOf xs.length (standard xs) := by
    refine ⟨by simp [standard], ?_, ?_⟩
    · change (List.ofFn (rankAt xs)).Nodup
      rw [List.nodup_ofFn]
      intro i j he
      exact hn.injective_get (le_antisymm
        (le_of_not_gt (fun h => (rank_lt h).ne he.symm))
        (le_of_not_gt (fun h => (rank_lt h).ne he)))
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [rankAt],rank_le i⟩

  have same_standard (xs : List ℕ) : SamePattern xs (standard xs) := by
    refine ⟨by simp [standard], ?_⟩
    intro i j hi hj
    simpa [standard] using (rank_lt_iff (xs := xs) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).symm

  have rank_perm {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) (i : Fin π.length) :
      rankAt π i = π.get i := by
    obtain ⟨hlen, hnodup, hrange⟩ := hp
    have range_eq : π.toFinset = Icc 1 k := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_Icc.mpr (hrange _ (List.mem_toFinset.mp hx))
      · simp [List.toFinset_card_of_nodup hnodup,hlen]
    let L := univ.filter (fun t : Fin π.length => π.get t < π.get i)
    have hi := hrange _ (List.get_mem π i)
    have himage : L.image π.get = Ico 1 (π.get i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact mem_Ico.mpr ⟨(hrange _ (List.get_mem π j)).1,(mem_filter.mp hj).2⟩
      · intro hx
        obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
        have hr : x ∈ π.toFinset := range_eq ▸ mem_Icc.mpr ⟨hx1,hx2.le.trans hi.2⟩
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hr)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx2⟩,rfl⟩
    have hh := congrArg Finset.card himage
    rw [card_image_of_injective _ hnodup.injective_get,Nat.card_Ico] at hh
    change L.card + 1 = _
    omega

  have rank_map {xs ys : List ℕ} (h : SamePattern xs ys) (i : Fin xs.length) :
      rankAt xs i = rankAt ys (i.cast h.choose) := by
    obtain ⟨hl,ho⟩ := h
    let e := finCongr hl
    let A := univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)
    let B := univ.filter (fun j : Fin ys.length => ys.get j < ys.get (e i))
    have heq : A.image e = B := by
      ext j
      constructor
      · intro hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mp (mem_filter.mp ha).2⟩
      · intro hj
        let a := e.symm j
        have h' : e a = j := e.apply_symm_apply _
        have hb : ys.get (e a) < ys.get (e i) := h' ▸ (mem_filter.mp hj).2
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mpr hb⟩,h'⟩
    have hh := congrArg Finset.card heq
    rw [card_image_of_injective _ e.injective] at hh
    exact congrArg (· + 1) hh

  have standard_eq_of_same {xs ys : List ℕ} (h : SamePattern xs ys) :
      standard xs = standard ys := by
    apply List.ext_getElem (by simpa [standard] using h.choose)
    intro i hi hj
    have hxi : i < xs.length := by simpa [standard] using hi
    simpa [standard] using rank_map h ⟨i,hxi⟩

  have standard_fixed {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) : standard π = π := by
    apply List.ext_getElem (by simp [standard])
    intro i hi hj
    simpa [standard] using rank_perm hp ⟨i,hj⟩

  have same_of_standard_eq {xs ys : List ℕ} (he : standard xs = standard ys) :
      SamePattern xs ys := by
    have hl : xs.length = ys.length := by simpa [standard] using congrArg List.length he
    refine ⟨hl, fun i j hi hj => ?_⟩
    have atIndex (a : Fin xs.length) : rankAt xs a = rankAt ys (a.cast hl) := by
      have ax : a.val < (standard xs).length := by simp [standard]
      have ay : a.val < (standard ys).length := by simp [standard,← hl]
      have helem : (standard xs)[a.val] = (standard ys)[a.val] := by simp only [he]
      have hc : a.cast hl = ⟨a.val,hl ▸ a.isLt⟩ := Fin.ext (by simp)
      rw [hc]
      simpa [standard] using helem
    let a : Fin xs.length := ⟨i,hi⟩
    let b : Fin xs.length := ⟨j,hj⟩
    change xs.get a < xs.get b ↔ ys.get (a.cast hl) < ys.get (b.cast hl)
    rw [← rank_lt_iff,← rank_lt_iff,atIndex a,atIndex b]

  have pattern_count {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
      numPatterns k σ = ((σ.sublistsLen k).toFinset.image standard).card := by
    classical
    let parts := (σ.sublistsLen k).toFinset
    have heq : {π : List ℕ | IsPermOf k π ∧ ∃ xs, xs.Sublist σ ∧ SamePattern xs π} =
        (↑(parts.image standard) : Set (List ℕ)) := by
      ext π
      constructor
      · rintro ⟨hp,xs,hsub,hpat⟩
        apply mem_image.mpr
        have hx : xs.length = k := hpat.choose.trans hp.1
        exact ⟨xs, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsub,hx⟩),
          (standard_eq_of_same hpat).trans (standard_fixed hp)⟩
      · intro h
        obtain ⟨xs,hxs,rfl⟩ := mem_image.mp h
        obtain ⟨hsub,hlen⟩ := List.mem_sublistsLen.mp (List.mem_toFinset.mp hxs)
        exact ⟨hlen ▸ standard_perm (hσ.sublist hsub), xs, hsub, same_standard xs⟩
    unfold numPatterns
    rw [heq,Set.ncard_coe_finset]

  refine ⟨standard, fun {_ _} h => standard_eq_of_same h,
    fun {_ _} h => same_of_standard_eq h, fun _ ht => pattern_count ht, ?_⟩
  intro τ ht
  have h : Set.MapsTo (@List.length ℕ) (↑(τ.sublists.toFinset.image standard) : Set (List ℕ))
      (↑(range (τ.length+1)) : Set ℕ) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have hle := (List.mem_sublists.mp (List.mem_toFinset.mp hb)).length_le
    simpa [standard] using hle
  rw [card_eq_sum_card_fiberwise h,patternDensity]
  apply sum_congr rfl
  intro k _
  rw [pattern_count ht]
  congr 1
  ext a
  simp only [mem_image, List.mem_toFinset, List.mem_sublistsLen, mem_filter, List.mem_sublists]
  constructor
  · rintro ⟨b,⟨hb,hk⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩, by simp [standard,hk]⟩
  · rintro ⟨⟨b,hb,rfl⟩,hl⟩
    exact ⟨b,⟨hb,by simpa [standard] using hl⟩,rfl⟩

private theorem candidate_perm {n : ℕ} {prev σ : List ℕ} (h : σ ∈ candidates n prev) :
    σ.Perm (n :: prev) := by
  simp only [candidates,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i, _, r, _, rfl⟩ := h
  let s := insertAt i n prev
  have hrot : (s.drop r ++ s.take r).Perm s := by
    simpa only [List.take_append_drop] using
      (List.perm_append_comm : (s.drop r ++ s.take r).Perm (s.take r ++ s.drop r))
  apply hrot.trans
  change (prev.take i ++ n :: prev.drop i).Perm (n :: prev)
  simpa using (List.perm_middle (a := n) (l₁ := prev.take i) (l₂ := prev.drop i))

theorem next_opt (n : ℕ) (prev : List ℕ) :
    nextRow n prev ∈ candidates n prev ∧
    ∀ τ ∈ candidates n prev, patternDensity τ < patternDensity (nextRow n prev) ∨
      (patternDensity τ = patternDensity (nextRow n prev) ∧ ¬ List.Lex (· < ·) τ (nextRow n prev)) := by
  classical
  let C := (candidates n prev).toFinset
  have hc : C.Nonempty := by
    refine ⟨n :: prev, List.mem_toFinset.mpr ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp, List.mem_map.mpr ⟨0, ?_, ?_⟩⟩
    · simp [insertAt]
    · simp [insertAt]
  obtain ⟨u, hu, hmax⟩ := exists_max_image C patternDensity hc
  let B := C.filter fun s => patternDensity s = patternDensity u
  have hb : B.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  let best := B.min' hb
  have best_mem : best ∈ B := min'_mem _ _
  obtain ⟨hC, hval⟩ := mem_filter.mp best_mem
  have optimal : ∀ t ∈ candidates n prev,
      patternDensity t < patternDensity best ∨
      patternDensity t = patternDensity best ∧ ¬ List.Lex (· < ·) t best := by
    intro t ht
    have htC : t ∈ C := List.mem_toFinset.mpr ht
    have le := (hmax t htC).trans_eq hval.symm
    rcases lt_or_eq_of_le le with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have htB : t ∈ B := mem_filter.mpr ⟨htC,h.trans hval⟩
      have hmin : best ≤ t := min'_le _ t htB
      exact fun lex => (not_lt_of_ge hmin) ((List.lt_iff_lex_lt _ _).mpr lex)
  exact (Classical.epsilon_spec (p := fun σ : List ℕ =>
    σ ∈ candidates n prev ∧ ∀ τ ∈ candidates n prev,
      patternDensity τ < patternDensity σ ∨
      patternDensity τ = patternDensity σ ∧ ¬ List.Lex (· < ·) τ σ)
    ⟨best,List.mem_toFinset.mp hC,optimal⟩)

private theorem next_perm (n : ℕ) {prev : List ℕ} (hp : IsPermOf n prev) :
    IsPermOf (n+1) (nextRow (n+1) prev) := by
  have hh := candidate_perm (next_opt (n+1) prev |>.1)
  obtain ⟨hlen, hnodup, hrange⟩ := hp
  have fresh : n+1 ∉ prev := fun h => (by have := (hrange _ h).2; omega)
  refine ⟨by simpa [hlen] using hh.length_eq, hh.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,hnodup⟩), ?_⟩
  intro x hx
  rcases List.mem_cons.mp (hh.mem_iff.mp hx) with rfl | hx
  · omega
  · have := hrange x hx; omega

theorem row_perm : ∀ n : ℕ, IsPermOf n (row n)
  | 0 => by simp [row,IsPermOf]
  | 1 => by simp [row,IsPermOf]
  | n+2 => next_perm (n+1) (row_perm (n+1))

private theorem maximal_iff {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
    numPatterns k σ = σ.length.choose k ↔
      ∀ xs ∈ σ.sublistsLen k, ∀ ys ∈ σ.sublistsLen k, SamePattern xs ys → xs = ys := by
  classical
  obtain ⟨standard, hs, hr, hcount, _⟩ := pattern_model
  have pattern_count := hcount σ
  let S := (σ.sublistsLen k).toFinset
  have hcard : S.card = σ.length.choose k := by
    rw [List.toFinset_card_of_nodup (List.nodup_sublistsLen k hσ),List.length_sublistsLen]
  rw [pattern_count hσ,← hcard,card_image_iff]
  constructor
  · intro hin xs hx ys hy hxy
    exact hin (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) (hs hxy)
  · intro hyp xs hx ys hy hxy
    exact hyp xs (List.mem_toFinset.mp hx) ys (List.mem_toFinset.mp hy) (hr hxy)

-- Sort two order-isomorphic lists by their common ranks. The permutation r
-- sends lookup indices to rank indices in both increasing embeddings.
private theorem sorted_coordinates {k : ℕ} (u v : Fin k → Fin (k+2))
    (hu : Function.Injective u) (same : ∀ i j, u i < u j ↔ v i < v j) :
    ∃ (s t : Fin k ↪o Fin (k+2)) (r : Equiv.Perm (Fin k)),
      (∀ i, s (r i) = u i) ∧ (∀ i, t (r i) = v i) := by
  classical
  let A := univ.image u
  have ha : A.card = k := by simp [A,card_image_of_injective _ hu]
  let e := A.orderIsoOfFin ha
  let q (i : Fin k) : A := ⟨u i, mem_image_of_mem _ (mem_univ _)⟩
  have hq : Function.Bijective q := by
    constructor
    · exact fun i j h => hu (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let r := (Equiv.ofBijective q hq).trans e.symm.toEquiv
  let s := A.orderEmbOfFin ha
  have hs (i : Fin k) : s (r i) = u i := by
    change (e (e.symm (q i))).val = (q i).val
    rw [e.apply_symm_apply]
  have hsv (i : Fin k) : u (r.symm i) = s i := by
    rw [← hs,r.apply_symm_apply]
  let t := OrderEmbedding.ofStrictMono (fun i => v (r.symm i)) (by
    intro i j hij
    apply (same _ _).mp
    rw [hsv,hsv]
    exact s.strictMono hij)
  refine ⟨s,t,r,hs,?_⟩
  intro i
  change v (r.symm (r i)) = v i
  rw [r.symm_apply_apply]

private theorem aligned_embeddings {k : ℕ} (p : Fin (k+2) → Fin (k+2))
    (hp : Function.Injective p) (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (p i).val (p j).val) (f g : Fin k ↪o Fin (k+2))
    (same : ∀ i j, p (f i)<p (f j) ↔ p (g i)<p (g j)) : f = g := by
  classical
  -- A survivor of rank i lies between the old positions i and i+2. Its offset
  -- from i is nondecreasing along the list of survivors.
  let extend {k : ℕ} (f : Fin k ↪o Fin (k+2)) (t : ℕ) : ℕ :=
    if ht : t < k then f ⟨t,ht⟩ else k + 2 + (t-k)

  have extend_strict {k : ℕ} (f : Fin k ↪o Fin (k+2)) : StrictMono (extend f) := by
    apply strictMono_nat_of_lt_succ
    intro t
    by_cases hs : t+1 < k
    · have ht : t < k := by omega
      simp [extend,hs,ht]
    · by_cases ht : t < k
      · have hf := (f ⟨t,ht⟩).isLt
        simp only [extend,dif_pos ht,dif_neg hs]
        omega
      · simp only [extend,dif_neg ht,dif_neg hs]
        omega

  let offset {k : ℕ} (f : Fin k ↪o Fin (k+2)) (i : Fin k) :=
    (f i).val - i.val

  have offset_facts {k : ℕ} (f : Fin k ↪o Fin (k+2)) :
      (∀ i : Fin k, (f i).val = i.val + offset f i ∧ offset f i ≤ 2) ∧ Monotone (offset f) := by
    have hsm := extend_strict f
    have eval (i : Fin k) : extend f i.val = (f i).val := by
      unfold extend
      rw [dif_pos i.isLt]
    have eval_top : extend f k = k+2 := by simp [extend]
    have hlo (i : Fin k) : i.val ≤ (f i).val := by
      rw [← eval]
      exact hsm.id_le i.val
    constructor
    · intro i
      have h := hsm.add_le_nat (k-i.val) i.val
      have he : k-i.val+i.val = k := Nat.sub_add_cancel i.isLt.le
      rw [he,eval_top,eval] at h
      have := hlo i
      have := i.isLt
      dsimp [offset]
      omega
    · intro i j hij
      have h := hsm.add_le_nat (j.val-i.val) i.val
      rw [Nat.sub_add_cancel (show i.val ≤ j.val from hij),eval,eval] at h
      have := hlo i
      have := hlo j
      dsimp [offset]
      omega

  have displacement_le {k : ℕ} (f g : Fin k ↪o Fin (k+2)) (i : Fin k) :
      Nat.dist (f i).val (g i).val ≤ 2 := by
    obtain ⟨hf,hf'⟩ := (offset_facts f).1 i
    obtain ⟨hg,hg'⟩ := (offset_facts g).1 i
    unfold Nat.dist
    omega

  -- If two embeddings differ without ever differing by one, neither can have
  -- offset one. Each must therefore skip two consecutive entries.
  have missing_pair {k : ℕ} (f g : Fin k ↪o Fin (k+2))
      (hne : f ≠ g) (hgap : ∀ i, Nat.dist (f i).val (g i).val ≠ 1) :
      ∃ c : ℕ, c ≤ k ∧ ∀ x : Fin (k+2), x ∉ Set.range f ↔ x.val = c ∨ x.val = c+1 := by
    classical
    obtain ⟨hf,mf⟩ := offset_facts f
    obtain ⟨hg,mg⟩ := offset_facts g
    have witness : ∃ j, (f j).val ≠ (g j).val := by
      by_contra! h
      exact hne (RelEmbedding.ext (fun j => Fin.ext (h j)))
    obtain ⟨j,hj⟩ := witness
    have no_one (i : Fin k) : offset f i ≠ 1 := by
      intro hi
      have yi := hf i
      have zi := hg i
      have yj := hf j
      have zj := hg j
      have di := hgap i
      have dj := hgap j
      unfold Nat.dist at di dj
      rcases le_total i j with ij | ji
      · have := mf ij
        have := mg ij
        omega
      · have := mf ji
        have := mg ji
        omega
    let P (t : ℕ) := t=k ∨ ∃ i : Fin k, i.val=t ∧ offset f i=2
    have ex : ∃ t, P t := ⟨k, Or.inl rfl⟩
    let c := Nat.find ex
    have hc : c ≤ k := Nat.find_min' ex (Or.inl rfl)
    have shape (i : Fin k) : (f i).val = if i.val<c then i.val else i.val+2 := by
      obtain ⟨v,hv⟩ := hf i
      have hno := no_one i
      split_ifs with h
      · have h2 : offset f i ≠ 2 := fun e =>
          (Nat.not_le.mpr h) (Nat.find_min' ex (Or.inr ⟨i,rfl,e⟩))
        omega
      · rcases (Nat.find_spec ex : P c) with hc' | ⟨s,hs,hs'⟩
        · have := i.isLt
          omega
        · have hsi : s ≤ i := by change s.val ≤ i.val; omega
          have := mf hsi
          omega
    refine ⟨c,hc,fun x => ?_⟩
    constructor
    · intro h
      by_contra! hbad
      apply h
      by_cases hxc : x.val < c
      · let i : Fin k := ⟨x.val,by omega⟩
        refine ⟨i, Fin.ext ?_⟩
        simpa only [i, if_pos hxc] using shape i
      · have hxt : x.val-2 < k := by have := x.isLt; omega
        let i : Fin k := ⟨x.val-2,hxt⟩
        have hcut : ¬ i.val < c := by dsimp [i]; omega
        refine ⟨i, Fin.ext ?_⟩
        calc
          (f i).val = i.val+2 := (shape i).trans (if_neg hcut)
          _ = x.val := by change x.val-2+2=x.val; omega
    · rintro hx ⟨i,rfl⟩
      have hi := shape i
      split_ifs at hi <;> omega

  by_contra hfg
  obtain ⟨s,t,r,hs,ht⟩ := sorted_coordinates (fun i => p (f i)) (fun i => p (g i))
    (hp.comp f.injective) same
  have hst : s ≠ t := by
    intro he
    apply hfg
    exact RelEmbedding.ext fun i => hp ((hs i).symm.trans (he ▸ ht i))
  have dist_pos (i : Fin k) := displacement_le f g i
  have dist_val (i : Fin k) := displacement_le s t (r i)
  have no_one (i : Fin k) :
      Nat.dist (f i).val (g i).val ≠ 1 ∧ Nat.dist (s (r i)).val (t (r i)).val ≠ 1 := by
    by_cases he : f i = g i
    · have hv : s (r i) = t (r i) := (hs i).trans ((congrArg p he).trans (ht i).symm)
      simp [he,hv]
    · have main := hd (f i) (g i) he
      have val := dist_val i
      have pos := dist_pos i
      rw [← hs i, ← ht i] at main
      omega
  obtain ⟨a,ha,hA⟩ := missing_pair f g hfg fun i => (no_one i).1
  obtain ⟨b,hb,hB⟩ := missing_pair s t hst fun j => by
    simpa using (no_one (r.symm j)).2
  let x : Fin (k+2) := ⟨a,by omega⟩
  let y : Fin (k+2) := ⟨a+1,by omega⟩
  have hx : x ∉ Set.range f := (hA x).mpr (Or.inl rfl)
  have hy : y ∉ Set.range f := (hA y).mpr (Or.inr rfl)
  have map_missing (z : Fin (k+2)) (hz : z ∉ Set.range f) : p z ∉ Set.range s := by
    rintro ⟨j,hj⟩
    have hi := hs (r.symm j)
    rw [r.apply_symm_apply] at hi
    exact hz ⟨r.symm j,hp (hi.symm.trans hj)⟩
  have hxv := (hB (p x)).mp (map_missing x hx)
  have hyv := (hB (p y)).mp (map_missing y hy)
  have hxy : x ≠ y := by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega
  have trouble := hd x y hxy
  change 4 ≤ Nat.dist a (a+1) + Nat.dist (p x).val (p y).val at trouble
  unfold Nat.dist at trouble
  omega

private theorem entry_bounds {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
    1 ≤ σ.getD i 0 ∧ σ.getD i 0 ≤ N := by
  have hi : i.val < σ.length := hσ.1.symm ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact hσ.2.2 _ (List.getElem_mem ..)

/-- For two deletions the breadth-four criterion follows from the offset
argument above, with a shared reordering of the survivor values. -/
theorem two_deletion_count {k : ℕ} {σ : List ℕ} (hσ : IsPermOf (k+2) σ)
    (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (σ.getD i 0) (σ.getD j 0)) : numPatterns k σ = (k+2).choose k := by
  let entry {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) : Fin N :=
    ⟨σ.getD i 0 - 1, by have := entry_bounds hσ i; omega⟩

  have entry_succ {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
      (entry hσ i).val + 1 = σ.getD i 0 := Nat.sub_add_cancel (entry_bounds hσ i).1

  have entry_injective {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) :
      Function.Injective (entry hσ) := by
    intro i j h
    have hi := entry_succ hσ i
    have hj := entry_succ hσ j
    rw [h] at hi
    have lookup (a : Fin N) : σ.getD a 0 = σ.get (a.cast hσ.1.symm) := by
      simpa only [Fin.val_cast] using List.getD_eq_get σ 0 (a.cast hσ.1.symm)
    have hv : σ.get (i.cast hσ.1.symm) = σ.get (j.cast hσ.1.symm) := by
      exact (lookup i).symm.trans ((hi.symm.trans hj).trans (lookup j))
    exact Fin.ext (by simpa using congrArg Fin.val (hσ.2.1.injective_get hv))

  have entry_dist {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i j : Fin N) :
      Nat.dist (entry hσ i).val (entry hσ j).val = Nat.dist (σ.getD i 0) (σ.getD j 0) := by
    have := entry_succ hσ i
    have := entry_succ hσ j
    unfold Nat.dist
    omega

  have sublist_places {k : ℕ} {σ xs : List ℕ} (hσ : IsPermOf (k+2) σ)
      (hx : xs.Sublist σ) (hl : xs.length = k) :
      ∃ f : Fin k ↪o Fin (k+2), ∀ i : Fin k,
        (entry hσ (f i)).val+1 = xs.get (i.cast hl.symm) := by
    obtain ⟨a,ha⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hx
    let f := ((Fin.castOrderIso hl.symm).toOrderEmbedding.trans a).trans
      (Fin.castOrderIso hσ.1).toOrderEmbedding
    refine ⟨f,fun i => ?_⟩
    rw [entry_succ hσ,ha]
    let j := a (i.cast hl.symm)
    change σ.getD j.val 0 = σ.get j
    exact List.getD_eq_get σ 0 j

  rw [← hσ.1]
  apply (maximal_iff hσ.2.1 k).mpr
  intro xs hx ys hy same
  obtain ⟨xsub,xlen⟩ := List.mem_sublistsLen.mp hx
  obtain ⟨ysub,ylen⟩ := List.mem_sublistsLen.mp hy
  obtain ⟨f,hf⟩ := sublist_places hσ xsub xlen
  obtain ⟨g,hg⟩ := sublist_places hσ ysub ylen
  have same_val (i j : Fin k) : entry hσ (f i)<entry hσ (f j) ↔
      entry hσ (g i)<entry hσ (g j) := by
    have ord := same.choose_spec i j (xlen.symm ▸ i.isLt) (xlen.symm ▸ j.isLt)
    change xs.get (i.cast xlen.symm) < xs.get (j.cast xlen.symm) ↔
      ys.get (i.cast ylen.symm) < ys.get (j.cast ylen.symm) at ord
    rw [← hf,← hf,← hg,← hg] at ord
    change (entry hσ (f i)).val < (entry hσ (f j)).val ↔
      (entry hσ (g i)).val < (entry hσ (g j)).val
    simpa only [Nat.add_lt_add_iff_right] using ord
  have he := aligned_embeddings _ (entry_injective hσ) (fun i j hij => by
    rw [entry_dist hσ]
    exact hd i j hij) f g same_val
  apply List.ext_getElem (xlen.trans ylen.symm)
  intro i hi hj
  let a : Fin k := ⟨i,xlen ▸ hi⟩
  have h := (hf a).symm.trans (he ▸ hg a)
  exact h

private theorem change_peak {a b : List ℕ} {v M : ℕ} (hv : v < M)
    (hl : ∀ x ∈ a, x < v) (hr : ∀ x ∈ b, x < v) :
    SamePattern (a ++ M :: b) (a ++ v :: b) := by
  let f := fun z : ℕ => if z = M then v else z
  have hf (l : List ℕ) (h : ∀ x ∈ l, x < v) : l.map f = l := by
    have e : l.map f = l.map id := List.map_congr_left fun x hx => by
      have := h x hx
      simp [f,show x ≠ M by omega]
    simpa using e
  have h : (a ++ M :: b).map f = a ++ v :: b := by
    rw [List.map_append, List.map_cons,hf a hl,hf b hr]
    simp [f]
  rw [← h]
  let s := a ++ M :: b
  have rel (x : ℕ) (hx : x ∈ s) : x = M ∨ x < v := by
    rcases List.mem_append.mp hx with ha | hb
    · exact Or.inr (hl x ha)
    exact (List.mem_cons.mp hb).imp_right (hr x)
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  have ei := rel _ (List.getElem_mem hi)
  have ej := rel _ (List.getElem_mem hj)
  simp only [List.get_eq_getElem,List.getElem_map,f]
  split_ifs <;> omega

theorem mask_score (t : List ℕ) (ht : t.Nodup) : patternDensity t ≤ 2^t.length := by
  obtain ⟨F,_,_,_,h⟩ := pattern_model
  rw [h t ht]
  exact card_image_le.trans (le_of_eq (by
    rw [List.toFinset_card_of_nodup ht.sublists,List.length_sublists]))

/-- A distance bound controls the *increment* over the list with the peak removed. -/
theorem peak_budget {m v : ℕ} {t a b c : List ℕ}
    (ht : IsPermOf (m+1) t) (hv : v < m+1)
    (hp : t = a ++ (m+1) :: (b ++ v :: c) ∨ t = a ++ v :: (b ++ (m+1) :: c))
    (ho : (t.filter (· != m+1)).length = m) :
    patternDensity t + 2 ^ (v - 1 - b.length) ≤
      patternDensity (t.filter (· != m+1)) + 2^m := by
  classical
  obtain ⟨F,hF,_,_,model⟩ := pattern_model
  let keep := fun z : ℕ => z != m+1
  let old := t.filter keep
  let small := fun z : ℕ => decide (z < v)
  let outside := a.filter small ++ c.filter small
  have lt_of {x : ℕ} {u : List ℕ} (h : x ∈ u.filter small) : x < v :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have bound : v - 1 - b.length ≤ outside.length := by
    have rang : t.toFinset = Icc 1 (m+1) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_Icc.mpr (ht.2.2 x (List.mem_toFinset.mp hx))
      · simp [List.toFinset_card_of_nodup ht.2.1,ht.1]
    have hs : Ico 1 v ⊆ outside.toFinset ∪ b.toFinset := by
      intro x hx
      obtain ⟨hl,hr⟩ := mem_Ico.mp hx
      have hmem : x ∈ t := List.mem_toFinset.mp (rang ▸ (mem_Icc.mpr ⟨hl,by omega⟩))
      have hn : x ≠ m+1 := by omega
      have hn' : x ≠ v := by omega
      rcases hp with he|he <;> rw [he] at hmem <;>
        simp only [List.mem_append,List.mem_cons,hn,hn',false_or] at hmem <;>
        simp only [mem_union,List.mem_toFinset,outside,List.mem_append,List.mem_filter,
          small,decide_eq_true_eq,hr,and_true] <;> tauto
    have n := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ico] at n
    have := List.toFinset_card_le outside
    have := List.toFinset_card_le b
    omega
  have shape (u w : List ℕ) (hu : u.Sublist a) (hw : w.Sublist c) :
      (u ++ (m+1) :: w).Sublist t ∧ (u ++ v :: w).Sublist t := by
    have h₂ (x : ℕ) := (hw.cons_cons x).trans (List.sublist_append_right b (x :: c))
    have h₃ (x : ℕ) := (hw.cons x).trans (List.sublist_append_right b (x :: c))
    rcases hp with rfl|rfl
    · exact ⟨hu.append ((h₃ v).cons_cons _), hu.append ((h₂ v).cons _)⟩
    · exact ⟨hu.append ((h₂ _).cons _), hu.append ((h₃ _).cons_cons _)⟩
  have hout : outside.Nodup := by
    have hh := (shape _ _ (List.filter_sublist (p := small)) (List.filter_sublist (p := small))).1
    exact ht.2.1.sublist ((List.Sublist.append (List.Sublist.refl _) ((List.Sublist.refl _).cons _)).trans hh)
  let U := t.sublists.toFinset
  let V := old.sublists.toFinset
  let W := U.filter fun x => F x ∈ V.image F
  have hVU : V ⊆ W := by
    intro l hl
    refine mem_filter.mpr ⟨?_,mem_image_of_mem F hl⟩
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp hl)).trans List.filter_sublist))
  have hblocked : outside.sublists.toFinset ⊆ (W \ V).image (List.filter keep) := by
    intro l hl
    obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp (List.mem_sublists.mp (List.mem_toFinset.mp hl))
    have xu : ∀ x ∈ u, x < v := fun x hx => lt_of (hu.subset hx)
    have xw : ∀ x ∈ w, x < v := fun x hx => lt_of (hw.subset hx)
    have ke (l : List ℕ) (h : ∀ x ∈ l, x < v) : l.filter keep = l :=
      List.filter_eq_self.mpr fun x hx => by
        have := h x hx
        simp [keep,show x ≠ m+1 by omega]
    obtain ⟨hm,hy⟩ := shape u w (hu.trans List.filter_sublist) (hw.trans List.filter_sublist)
    refine mem_image.mpr ⟨u ++ (m+1)::w,mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hm),
        mem_image.mpr ⟨u ++ v::w,?_,(hF (change_peak hv xu xw)).symm⟩⟩
      apply List.mem_toFinset.mpr
      apply List.mem_sublists.mpr
      have hyy := hy.filter keep
      rw [List.filter_append,List.filter_cons,ke u xu,ke w xw,if_pos (show keep v = true by simp [keep,hv.ne])] at hyy
      exact hyy
    · intro hs
      have hbad : m+1 ∈ old :=
        (List.mem_sublists.mp (List.mem_toFinset.mp hs)).subset (by simp)
      simp [old,keep] at hbad
    · rw [List.filter_append,List.filter_cons,ke u xu,ke w xw]
      simp [keep]
  have hWU : W ⊆ U := filter_subset _ _
  have hcard := (card_le_card hblocked).trans card_image_le
  rw [List.toFinset_card_of_nodup hout.sublists, List.length_sublists,card_sdiff_of_subset hVU] at hcard
  have hsub : U.image F ⊆ V.image F ∪ (U \ W).image F := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    by_cases hin : F l ∈ V.image F
    · exact mem_union_left _ hin
    · exact mem_union_right _ (mem_image_of_mem F (mem_sdiff.mpr ⟨hl,fun hw => hin (mem_filter.mp hw).2⟩))
  have hnc := (card_le_card hsub).trans (card_union_le _ _)
  have hwc : ((U \ W).image F).card ≤ U.card - W.card := by
    rw [← card_sdiff_of_subset hWU]
    exact card_image_le
  have hu : U.card = 2 * 2^m := by
    simp only [U,List.toFinset_card_of_nodup ht.2.1.sublists,List.length_sublists,ht.1,pow_succ,Nat.mul_comm]
  have hno : old.Nodup := ht.2.1.filter _
  have hvv : V.card = 2^m := by
    change old.length = m at ho
    rw [show V = old.sublists.toFinset from rfl,List.toFinset_card_of_nodup hno.sublists,List.length_sublists,ho]
  rw [model t ht.2.1, model old hno]
  change (U.image F).card + _ ≤ (V.image F).card + _
  have := Nat.pow_le_pow_right (n:=2) (by decide) bound
  have := card_le_card hWU
  have := card_le_card hVU
  omega

private theorem peak_left {xs π : List ℕ} {n : ℕ}
    (h : SamePattern xs π) (hx : ∀ x ∈ xs, x ≤ n) (hp : ∀ x ∈ π, x ≤ n) :
    SamePattern ((n+1)::xs) ((n+1)::π) := by
  obtain ⟨hl,ho⟩ := h
  refine ⟨by simp [hl],?_⟩
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      have h1 : j < xs.length := by simpa using hj
      have h2 : j < π.length := hl ▸ h1
      have he := hx xs[j] (List.getElem_mem h1)
      have hf := hp π[j] (List.getElem_mem h2)
      simp
      omega
  | succ i =>
    have h1 : i < xs.length := by simpa using hi
    have h2 : i < π.length := hl ▸ h1
    cases j with
    | zero =>
      have he := hx xs[i] (List.getElem_mem h1)
      have hf := hp π[i] (List.getElem_mem h2)
      simp
      omega
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      simpa using ho i j h1 hj'

private theorem peak_right {xs π : List ℕ} {n : ℕ}
    (h : SamePattern xs π) (hx : ∀ x ∈ xs, x ≤ n) (hp : ∀ x ∈ π, x ≤ n) :
    SamePattern (xs ++ [n+1]) (π ++ [n+1]) := by
  obtain ⟨hl,ho⟩ := h
  refine ⟨by simp [hl],?_⟩
  intro i j hi hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
  by_cases h1 : i < xs.length
  · have h2 : i < π.length := hl ▸ h1
    by_cases h3 : j < xs.length
    · have h4 : j < π.length := hl ▸ h3
      simpa [List.getElem_append,h1,h2,h3,h4] using ho i j h1 h3
    · have h4 : ¬ j < π.length := by omega
      have he := hx xs[i] (List.getElem_mem h1)
      have hf := hp π[i] (List.getElem_mem h2)
      simp [List.getElem_append,h1,h2,h3,h4,show j-xs.length=0 by omega,
        show j-π.length=0 by omega]
      omega
  · have h2 : ¬ i < π.length := by omega
    by_cases h3 : j < xs.length
    · have h4 : j < π.length := hl ▸ h3
      have he := hx xs[j] (List.getElem_mem h3)
      have hf := hp π[j] (List.getElem_mem h4)
      simp [List.getElem_append,h1,h2,h3,h4,show i-xs.length=0 by omega,
        show i-π.length=0 by omega]
      omega
    · have e : i = j := by omega
      subst j
      simp

/-- At an endpoint there is no splitting of an old pattern into several ranks. -/
theorem end_budget {m : ℕ} {q t : List ℕ} (hq : IsPermOf m q) (hm : 0 < m)
    (ht : t = (m+1)::q ∨ t = q ++ [m+1]) (hd : t.Nodup) :
    patternDensity t + 1 ≤ 2 * patternDensity q := by
  classical
  obtain ⟨F,hF,hr,_,model⟩ := pattern_model
  let extend := fun s : List ℕ => if t = (m+1)::q then (m+1)::s else s ++ [m+1]
  let V := q.sublists.toFinset
  let U := V.image F
  let W := V.image (fun l => F (extend l))
  have memV {s : List ℕ} : s ∈ V ↔ s.Sublist q := List.mem_toFinset.trans List.mem_sublists
  have sub : t.sublists.toFinset.image F ⊆ U ∪ W := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    have hh := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    by_cases h : t = (m+1)::q
    · rw [h] at hh
      rcases List.sublist_cons_iff.mp hh with z|⟨u,rfl,hu⟩
      · exact mem_union_left _ (mem_image_of_mem F (memV.mpr z))
      · exact mem_union_right _ (mem_image.mpr ⟨u,memV.mpr hu,by simp [extend,h]⟩)
    · rw [ht.resolve_left h] at hh
      obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp hh
      have : w = [] ∨ w = [m+1] := by simpa using hw
      rcases this with rfl|rfl
      · rw [List.append_nil]
        exact mem_union_left _ (mem_image_of_mem F (memV.mpr hu))
      · exact mem_union_right _ (mem_image.mpr ⟨u,memV.mpr hu,by simp [extend,h]⟩)
  have hw : W.card ≤ U.card := by
    have ex (u : List ℕ) : ∃ s, u ∈ U → s ∈ V ∧ F s = u := by
      by_cases hu : u ∈ U
      · obtain ⟨s,hs,he⟩ := mem_image.mp hu
        exact ⟨s,fun _ => ⟨hs,he⟩⟩
      exact ⟨[],fun h => (hu h).elim⟩
    choose rep rep_spec using ex
    have incl : W ⊆ U.image (fun x => F (extend (rep x))) := by
      intro x hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      have hu : F l ∈ U := mem_image_of_mem F hl
      obtain ⟨hs,he⟩ := rep_spec (F l) hu
      refine mem_image.mpr ⟨F l,hu,hF ?_⟩
      have range' (a : List ℕ) (ha : a ∈ V) : ∀ z ∈ a, z ≤ m :=
        fun z hz => (hq.2.2 z ((memV.mp ha).subset hz)).2
      dsimp only [extend]
      split
      · exact peak_left (hr he) (range' _ hs) (range' _ hl)
      · exact peak_right (hr he) (range' _ hs) (range' _ hl)
    exact (card_le_card incl).trans card_image_le
  have hpos : 1 ≤ (U ∩ W).card := by
    apply card_pos.mpr
    refine ⟨F [m+1], mem_inter.mpr ⟨?_, ?_⟩⟩
    · have hl : 0 < q.length := hq.1.symm ▸ hm
      refine mem_image.mpr ⟨[q[0]],memV.mpr ?_,hF ?_⟩
      · simp
      · refine ⟨rfl,?_⟩
        intro i j hi hj
        have : i = j := by simp at hi hj; omega
        subst i
        simp
    · exact mem_image.mpr ⟨[],memV.mpr (by simp), by simp [extend]⟩
  have := card_le_card sub
  have := card_union_add_card_inter U W
  rw [model t hd, model q hq.2.1]
  change _ ≤ 2 * U.card
  omega

theorem rotated_filter {p q : List ℕ} (h : p.IsRotated q) (f : ℕ → Bool) :
    (p.filter f).IsRotated (q.filter f) := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn,List.filter_append]
  have hp : p.filter f = (p.take n).filter f ++ (p.drop n).filter f := by
    rw [← List.filter_append,List.take_append_drop]
  rw [hp]
  exact List.isRotated_append

theorem next_optimal (m : ℕ) (hm : 2 ≤ m) :
    row m ∈ candidates m (row (m-1)) ∧
    ∀ σ ∈ candidates m (row (m-1)), patternDensity σ ≤ patternDensity (row m) := by
  obtain ⟨k,rfl⟩ := show ∃ k, m = k + 2 from ⟨m-2, by omega⟩
  have h := next_opt (k+2) (row (k+1))
  refine ⟨h.1,fun σ hs => ?_⟩
  rcases h.2 σ hs with hi | he
  · exact hi.le
  · exact he.1.le

theorem from_candidate {m : ℕ} {p q : List ℕ} (h : q ∈ candidates m p) :
    ∃ i, i ≤ p.length ∧ (insertAt i m p).IsRotated q := by
  simp only [candidates,List.mem_flatMap,List.mem_map,List.mem_range] at h
  obtain ⟨i,hi,j,hj,rfl⟩ := h
  exact ⟨i,by omega,j,List.rotate_eq_drop_append_take hj.le⟩

theorem rotation_bound {m : ℕ} {q : List ℕ} (hm : 2 ≤ m)
    (h : (row m).IsRotated q) : patternDensity q ≤ patternDensity (row m) := by
  obtain ⟨hmv,hopt⟩ := next_optimal m hm
  obtain ⟨i,hi,hr⟩ := from_candidate hmv
  obtain ⟨r,he⟩ := hr.trans h
  apply hopt
  let w := insertAt i m (row (m-1))
  have hw : 0 < w.length := by simp [w,insertAt]
  have hj := Nat.mod_lt r hw
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨r % w.length,List.mem_range.mpr hj,by
      rw [← List.rotate_eq_drop_append_take hj.le,List.rotate_mod]
      exact he⟩⟩

theorem erase_peak {m : ℕ} {t : List ℕ} (ht : t ∈ candidates (m+1) (row m)) :
    (row m).IsRotated (t.filter (· != m+1)) := by
  obtain ⟨i,_,h⟩ := from_candidate ht
  have hf := rotated_filter h (· != m+1)
  have hfix : (row m).filter (· != m+1) = row m := by
    apply List.filter_eq_self.mpr
    intro z hz
    have := ((row_perm m).2.2 z hz).2
    simp [show z ≠ m+1 by omega]
  rw [insertAt,List.filter_append,List.filter_cons,if_neg (by simp),
    ← List.filter_append,List.take_append_drop,hfix] at hf
  exact hf

theorem perm_of_rot {m : ℕ} {t : List ℕ} (h : (row m).IsRotated t) :
    IsPermOf m t := by
  have hp := row_perm m
  exact ⟨h.perm.length_eq.symm.trans hp.1, h.nodup_iff.mp hp.2.1,
    fun z hz => hp.2.2 z (h.mem_iff.mpr hz)⟩

/-- Splitting a short circular interval at the cut leaves an endpoint,
or exactly one of two specified near-end configurations. -/
theorem cut_cases {m v : ℕ} {t b c : List ℕ} (hv : v < m+1)
    (hd : b.length + (m+1-v) ≤ 2)
    (hs : (List.IsRotated t ((m+1)::(b ++ v::c))) ∨
          (List.IsRotated t (v::(b ++ (m+1)::c)))) :
    (∃ a d : List ℕ, t = a ++ (m+1)::(b ++ v::d) ∨ t = a ++ v::(b ++ (m+1)::d)) ∨
    (∃ q : List ℕ, t = (m+1)::q ∨ t = q ++ [m+1]) ∨
    (∃ (z : ℕ) (r : List ℕ), t = z::(m+1)::(r ++ [m]) ∨ t = m::(r ++ [m+1,z])) := by
  have aux {x y : ℕ} (h : t.IsRotated (x::(b ++ y::c))) :
      (∃ a d : List ℕ, t = a ++ x::(b ++ y::d)) ∨
      t = y::(c ++ x::b) ∨ (∃ z : ℕ, b = [z] ∧ t = z::y::(c ++ [x])) := by
    obtain ⟨k,hk,he⟩ := List.isRotated_iff_mod.mp h.symm
    rw [List.rotate_eq_drop_append_take hk] at he
    cases k with
    | zero => exact Or.inl ⟨[],c,by simpa using he.symm⟩
    | succ k =>
      simp only [List.drop_succ_cons,List.take_succ_cons] at he
      rcases lt_trichotomy k b.length with hlo | heq | hhi
      · obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp (show b.length = 1 by omega)
        have hk0 : k = 0 := by omega
        exact Or.inr (Or.inr ⟨z,hz,by simpa [hk0,hz] using he.symm⟩)
      · exact Or.inr (Or.inl (by simpa [heq,List.drop_left,List.take_left] using he.symm))
      · obtain ⟨i,hi⟩ : ∃ i, k = b.length + (i+1) := ⟨k-b.length-1,by omega⟩
        rw [hi,List.drop_length_add_append,List.take_length_add_append] at he
        exact Or.inl ⟨c.drop i,c.take i,by simpa using he.symm⟩
  rcases hs with h|h
  · rcases aux h with ⟨a,d,he⟩|he|⟨z,hz,he⟩
    · exact Or.inl ⟨a,d,Or.inl he⟩
    · by_cases hb : b.length = 0
      · rw [List.eq_nil_of_length_eq_zero hb] at he
        exact Or.inr (Or.inl ⟨v::c,Or.inr he⟩)
      obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (show b.length = 1 by omega)
      have : v = m := by omega
      rw [hz,this] at he
      exact Or.inr (Or.inr ⟨z,c,Or.inr he⟩)
    · exact Or.inr (Or.inl ⟨z::v::c,Or.inr he⟩)
  · rcases aux h with ⟨a,d,he⟩|he|⟨z,hz,he⟩
    · exact Or.inl ⟨a,d,Or.inr he⟩
    · exact Or.inr (Or.inl ⟨_,Or.inl he⟩)
    · have : v = m := by rw [hz,List.length_singleton] at hd; omega
      rw [this] at he
      exact Or.inr (Or.inr ⟨z,c,Or.inl he⟩)

/-- A bad pair involving the new maximum costs at least one quarter
of all masks containing that maximum. The bound holds for every cut. -/
theorem visible_budget {m v : ℕ} {t a b c : List ℕ} (hm : 2 ≤ m)
    (ht : t ∈ candidates (m+1) (row m)) (hp : IsPermOf (m+1) t)
    (hv : v < m+1) (hd : b.length + (m+1-v) ≤ 2)
    (h : t = a ++ (m+1)::(b ++ v::c) ∨ t = a ++ v::(b ++ (m+1)::c)) :
    4 * patternDensity t ≤ 4 * patternDensity (row m) + 3 * 2^m := by
  have hr := erase_peak ht
  have hh := peak_budget hp hv h (perm_of_rot hr).1
  have he := rotation_bound hm hr
  have hl := Nat.pow_le_pow_right (n:=2) (by decide)
    (show m - 2 ≤ v - 1 - b.length by omega)
  have eq : 2^m = 4 * 2^(m-2) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm,pow_add]
    omega
  omega

theorem at_end {m : ℕ} {t q : List ℕ} (hm : 2 ≤ m)
    (ht : t ∈ candidates (m+1) (row m)) (hp : IsPermOf (m+1) t)
    (he : t = (m+1)::q ∨ t = q ++ [m+1]) :
    patternDensity t < 2 * patternDensity (row m) := by
  have hq : m+1 ∉ q := by
    rcases he with rfl|rfl
    · exact (List.nodup_cons.mp hp.2.1).1
    · intro h
      exact (List.nodup_append.mp hp.2.1).2.2 _ h _ (by simp) rfl
  have hh : q.filter (· != m+1) = q := by
    apply List.filter_eq_self.mpr
    intro z hz
    have hz' : z ≠ m+1 := by rintro rfl; exact hq hz
    simp [hz']
  have hr := erase_peak ht
  have ho : t.filter (· != m+1) = q := by
    rcases he with h|h <;> simp [h,hh]
  rw [ho] at hr
  have := end_budget (perm_of_rot hr) (by omega) he hp.2.1
  have := rotation_bound hm hr
  omega

/-- A single transition. Only two challengers that cross a cut can
remain after the density test, and no other cuts need comparison. -/
theorem preserve {m : ℕ} (hm : 2 ≤ m)
    (old : ∀ (x y : ℕ) (b c : List ℕ), (row m).IsRotated (x::(b ++ y::c)) →
      3 ≤ b.length + Nat.dist x y)
    (dense : 3 * 2^m < 4 * patternDensity (row m))
    (grow : 2 * patternDensity (row m) ≤ patternDensity (row (m+1)))
    (win : ∀ (t : List ℕ), t ∈ candidates (m+1) (row m) →
      (∀ z : ℕ, ∀ r : List ℕ, t = z::(m+1)::(r ++ [m]) →
        ∃ u ∈ candidates (m+1) (row m), patternDensity t < patternDensity u) ∧
      (∀ z : ℕ, ∀ r : List ℕ, t = m::(r ++ [m+1,z]) →
        ∃ u ∈ candidates (m+1) (row m), patternDensity t < patternDensity u)) :
    ∀ (x y : ℕ) (b c : List ℕ), (row (m+1)).IsRotated (x::(b ++ y::c)) →
      3 ≤ b.length + Nat.dist x y := by
  intro x y b c rot
  have hm1 := next_optimal (m+1) (by omega)
  rw [Nat.add_sub_cancel] at hm1
  have ht := hm1.1
  have hp := row_perm (m+1)
  have hrot := perm_of_rot rot
  have hne : x ≠ y := by
    intro he
    apply (List.nodup_cons.mp hrot.2.1).1
    simp [he]
  have hx := (hrot.2.2 x (by simp)).2
  have hy := (hrot.2.2 y (by simp)).2
  by_contra! hbad
  have impossible (v : ℕ) (hv : v < m+1) (hd : b.length + (m+1-v) ≤ 2)
      (hs : ((row (m+1)).IsRotated ((m+1)::(b ++ v::c))) ∨
        ((row (m+1)).IsRotated (v::(b ++ (m+1)::c)))) : False := by
    rcases cut_cases hv hd hs with ⟨a,d,h⟩|⟨q,h⟩|⟨z,r,h|h⟩
    · have := visible_budget hm ht hp hv hd h
      omega
    · have := at_end hm ht hp h
      omega
    · obtain ⟨u,hu,hu'⟩ := (win _ ht).1 z r h
      exact (hm1.2 _ hu).not_gt hu'
    · obtain ⟨u,hu,hu'⟩ := (win _ ht).2 z r h
      exact (hm1.2 _ hu).not_gt hu'
  by_cases ex : x = m+1
  · subst x
    exact impossible y (by omega) (by unfold Nat.dist at hbad; omega) (Or.inl rot)
  by_cases ey : y = m+1
  · subst y
    exact impossible x (by omega) (by unfold Nat.dist at hbad; omega) (Or.inr rot)
  have hr := (erase_peak ht).trans (rotated_filter rot (· != m+1))
  simp only [List.filter_cons,List.filter_append, bne_iff_ne.mpr ex, bne_iff_ne.mpr ey,if_true] at hr
  have := old _ _ _ _ hr
  have := List.length_filter_le (fun z : ℕ => z != m+1) b
  omega

theorem read_pair {s : List ℕ} {i j : ℕ} (hi : i < j) (hj : j < s.length) :
    ∃ a b c : List ℕ, s = a ++ s.getD i 0 :: (b ++ s.getD j 0 :: c) ∧
      b.length + 1 = j - i := by
  have hn : i < s.length := hi.trans hj
  let d := j - i - 1
  have he : i+1+d = j := by dsimp [d]; omega
  have hd : d < (s.drop (i+1)).length := by simp; omega
  refine ⟨s.take i,(s.drop (i+1)).take d, s.drop (j+1),?_,?_⟩
  · have h := List.take_append_drop d (s.drop (i+1))
    rw [List.drop_eq_getElem_cons hd,List.drop_drop,List.getElem_drop,
      show i+1+(d+1)=j+1 by omega] at h
    simp only [he] at h
    rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hj,h,← List.drop_eq_getElem_cons hn,
      List.take_append_drop]
  · simp only [List.length_take,List.length_drop]
    dsimp [d] at *
    omega

theorem no_loss {n : ℕ} (hn : 6 < n)
    (clean : ∀ (x y : ℕ) (a b c : List ℕ), row n = a ++ x::(b ++ y::c) →
      3 ≤ b.length + Nat.dist x y) :
    T n (n-2) = n*(n-1)/2 := by
  let k := n-2
  have hN : k+2 = n := by dsimp [k]; omega
  have hσ : IsPermOf (k+2) (row n) := hN ▸ row_perm n
  have ordered (i j : Fin (k+2)) (hij : i<j) :
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    obtain ⟨a,b,c,h,e⟩ := read_pair (s:=row n) (i:=i.val) (j:=j.val) hij (by rw [hσ.1]; exact j.isLt)
    have h1 := clean _ _ _ _ _ h
    rw [Nat.dist_eq_sub_of_le (show i.val ≤ j.val from hij.le)]
    omega
  have hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ordered i j hij
    · rw [Nat.dist_comm i.val j.val,Nat.dist_comm ((row n).getD i 0) ((row n).getD j 0)]
      exact ordered j i hji
  change numPatterns k (row n) = n*(n-1)/2
  calc
    _ = (k+2).choose k := two_deletion_count hσ hd
    _ = n.choose 2 := by
      simpa only [Nat.add_sub_cancel,hN] using (Nat.choose_symm (n := k+2) (k := 2) (by omega))
    _ = _ := Nat.choose_two_right n

/-- Finite certificate. The last row is tested on the circle and exceeds
three quarters of all masks. Smaller rows need only linear spacing. -/
def H1 : Prop :=
  3 * 2^32 < 4 * patternDensity (row 32) ∧
  ∀ n : ℕ, 6 < n → n ≤ 32 → ∀ (x y : ℕ) (b c : List ℕ),
    ((∃ a, row n = a ++ x::(b ++ y::c)) ∨
      (n = 32 ∧ (row n).IsRotated (x::(b ++ y::c)))) →
    3 ≤ b.length + Nat.dist x y

/-- A challenger certificate. The insertion and the cut may depend on the row. -/
def H2 : Prop :=
  ∀ m : ℕ, 32 ≤ m → ∃ t ∈ candidates (m+1) (row m),
    2 * patternDensity (row m) ≤ patternDensity t

/-- Two cuts only. When the top two are two steps apart across the boundary
with the new maximum just inside an end, beat that score at some cut. -/
def H3 : Prop :=
  ∀ m : ℕ, 32 ≤ m → ∀ t ∈ candidates (m+1) (row m),
    (∀ z : ℕ, ∀ r : List ℕ, t = z::(m+1)::(r ++ [m]) →
      ∃ u ∈ candidates (m+1) (row m), patternDensity t < patternDensity u) ∧
    (∀ z : ℕ, ∀ r : List ℕ, t = m::(r ++ [m+1,z]) →
      ∃ u ∈ candidates (m+1) (row m), patternDensity t < patternDensity u)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a371823.main := by
  intro base improve near n hn
  apply no_loss hn
  intro x y a b c ht
  by_cases hb : n ≤ 32
  · exact base.2 n hn hb x y b c (Or.inl ⟨a,ht⟩)
  have ind (j : ℕ) (hj : 32 ≤ j) :
      3 * 2^j < 4 * patternDensity (row j) ∧
      ∀ (u v : ℕ) (d e : List ℕ), (row j).IsRotated (u::(d ++ v::e)) →
        3 ≤ d.length + Nat.dist u v := by
    induction j, hj using Nat.le_induction with
    | base =>
      exact ⟨base.1,fun u v d e h =>
        base.2 32 (by decide) le_rfl u v d e (Or.inr ⟨rfl,h⟩)⟩
    | succ m hm ih =>
      obtain ⟨t,ht',hle⟩ := improve m hm
      have ho := next_optimal (m+1) (by omega)
      rw [Nat.add_sub_cancel] at ho
      have hg := hle.trans (ho.2 _ ht')
      refine ⟨?_,preserve (by omega) ih.2 ih.1 hg (near m hm)⟩
      rw [pow_succ]
      have := ih.1
      omega
  apply (ind n (by omega)).2 x y b (c ++ a)
  rw [ht]
  simpa using (List.isRotated_append (l:=a) (l':=x::(b ++ y::c)))

end OMA.R_oeis_a371823_R2
