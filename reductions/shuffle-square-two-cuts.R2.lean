import OMAStatements.S_shuffle_square_two_cuts

/-!
# Balancing zeros after marking the ones

Fix a rearranged word and color half its ones red and the rest blue.
For a zero at i, write R i and B i for the numbers of red and blue
ones before i. This zero can be assigned to gap R i of the red copy
or to gap B i of the blue copy. Two zeros are compatible when they
can fill equal gaps of opposite copies. Thus the remaining question
for this marking is an ordinary perfect matching problem.

H1 asks for the linear relaxation, phrased entirely in terms of
prices in {-1,0,1} on gaps. Hall’s theorem upgrades these tests to
all integer prices. H2 asks to decrease the largest positive
excess in Tutte's odd-component inequalities, while retaining price
feasibility. The cuts and marking can change in a descent step.
The two requirements separate the fractional and parity obstructions.

Problem source https://arxiv.org/abs/2503.22043 section 6.3.
-/
namespace OMA.R_shuffle_square_two_cuts_R2

open OMA.S_shuffle_square_two_cuts
open Finset

/-- The weighted sum of gap sizes admits a simple right recursion. -/
lemma weights_exist :
    ∃ H : List (Fin 2) → (ℕ → ℤ) → ℤ, (∀ p, H [] p = 0) ∧
      ∀ x a p, H (x ++ [a]) p =
        H x p + if a = 0 then p (x.count 1) else 0 := by
  let update (p : ℕ → ℤ) (q : ℕ × ℤ) (a : Fin 2) : ℕ × ℤ :=
    (q.1 + (if a = 1 then 1 else 0), q.2 + if a = 0 then p q.1 else 0)
  have hc (p : ℕ → ℤ) (x : List (Fin 2)) :
      (x.foldl (update p) (0,0)).1 = x.count 1 := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih =>
      fin_cases a <;> simp [List.foldl_append,update,ih]
  refine ⟨fun x p => (x.foldl (update p) (0,0)).2,fun _ => rfl,?_⟩
  intro x a p
  simp [List.foldl_append,update,hc]

section
variable (H : List (Fin 2) → (ℕ → ℤ) → ℤ)
    (hn : ∀ p, H [] p = 0)
    (hs : ∀ x a p, H (x ++ [a]) p =
      H x p + if a = 0 then p (x.count 1) else 0)

include hn hs in
lemma weights_zero (x : List (Fin 2)) (p : ℕ → ℤ)
    (hp : ∀ t ≤ x.count 1, p t = 0) : H x p = 0 := by
  induction x using List.reverseRecOn with
  | nil => exact hn p
  | append_singleton x a ih =>
    have h : ∀ t ≤ x.count 1, p t = 0 :=
      fun t ht => hp t (by rw [List.count_append]; omega)
    rw [hs,ih h,h _ le_rfl]
    simp

include hn hs in
lemma weights_nonneg (x : List (Fin 2)) (p : ℕ → ℤ)
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ H x p := by
  induction x using List.reverseRecOn with
  | nil => rw [hn]
  | append_singleton x a ih =>
    rw [hs]
    exact add_nonneg ih (by split <;> simp [hp])

include hn hs in
lemma nil_of_equal_weights (x : List (Fin 2)) (hc : x.count 1 = 0)
    (hw : ∀ p, H x p = H [] p) : x = [] := by
  cases x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a =>
    have e := hw (fun _ => 1)
    have h := weights_nonneg H hn hs x (fun _ => 1) (by simp)
    rw [hs,hn] at e
    fin_cases a <;> simp at e hc
    omega

include hn hs in
lemma last_mark (x y : List (Fin 2)) (hc : x.count 1 = y.count 1 + 1)
    (hw : ∀ p, H (x ++ [0]) p = H (y ++ [1]) p) : False := by
  let p : ℕ → ℤ := fun i => if i = x.count 1 then 1 else 0
  have hx := weights_nonneg H hn hs x p (by intro i; unfold p; split <;> decide)
  have hy := weights_zero H hn hs y p (by intro i hi; unfold p; split <;> omega)
  have he := hw p
  rw [hs,hs,hy,if_pos rfl,if_neg (by decide : (1:Fin 2) ≠ 0),
    show p (x.count 1) = 1 by simp [p]] at he
  omega

include hn hs in
lemma equal_of_weights (x y : List (Fin 2)) (hc : x.count 1 = y.count 1)
    (hw : ∀ p, H x p = H y p) : x = y := by
  induction x using List.reverseRecOn generalizing y with
  | nil => exact (nil_of_equal_weights H hn hs y hc.symm (fun p => (hw p).symm)).symm
  | append_singleton x a ih =>
    cases y using List.reverseRecOn with
    | nil => exact nil_of_equal_weights H hn hs _ hc hw
    | append_singleton y b =>
      have he : a = b := by
        fin_cases a <;> fin_cases b
        · rfl
        · exact (last_mark H hn hs x y (by simpa using hc) hw).elim
        · exact (last_mark H hn hs y x (by simpa using hc.symm) (fun p => (hw p).symm)).elim
        · rfl
      subst b
      have hxy : x.count 1 = y.count 1 := by simpa using hc
      have heq : x = y := ih y hxy (by
        intro p
        have h := hw p
        rw [hs,hs,hxy] at h
        exact add_right_cancel h)
      rw [heq]

end

lemma lt_step (s : Finset ℕ) (n : ℕ) :
    s.filter (· < n+1) =
      if n ∈ s then insert n (s.filter (· < n)) else s.filter (· < n) := by
  ext i
  split <;> simp only [mem_insert,mem_filter] <;> grind

/-- Selecting ones A and zeros Q. The rank of i is its number of preceding marks. -/
lemma scan (H : List (Fin 2) → (ℕ → ℤ) → ℤ) (hn : ∀ p, H [] p = 0)
    (hs : ∀ x a p, H (x ++ [a]) p = H x p + if a = 0 then p (x.count 1) else 0)
    (w : List (Fin 2)) (A Q : Finset ℕ)
    (ha : A ⊆ (Finset.range w.length).filter (fun i => w[i]? = some 1))
    (hq : Q ⊆ (Finset.range w.length).filter (fun i => w[i]? = some 0)) :
    (pick w (A∪Q)).count 1 = A.card ∧
    ∀ p, H (pick w (A∪Q)) p = ∑ i ∈ Q, p ((A.filter (· < i)).card) := by
  let f := fun n => ((List.range n).filter (· ∈ A∪Q)).filterMap fun i => w[i]?
  have h (n : ℕ) : (f n).count 1 = (A.filter (· < n)).card ∧
      ∀ p, H (f n) p = ∑ i ∈ Q.filter (· < n), p ((A.filter (· < i)).card) := by
    induction n with
    | zero => simp [f,hn]
    | succ n ih =>
      have ea : n ∉ A.filter (· < n) := by simp
      have eq : n ∉ Q.filter (· < n) := by simp
      rw [lt_step A n,lt_step Q n]
      by_cases hA : n ∈ A
      · have h1 := (mem_filter.mp (ha hA)).2
        have hQ : n ∉ Q := fun g => by
          have := (mem_filter.mp (hq g)).2
          simp [h1] at this
        have hu : f (n+1) = f n ++ [1] := by simp [f,List.range_succ,hA,h1]
        simp [hu,hA,hQ,ea,hs,ih.1,ih.2]
      by_cases hQ : n ∈ Q
      · have h0 := (mem_filter.mp (hq hQ)).2
        have hu : f (n+1) = f n ++ [0] := by simp [f,List.range_succ,hQ,h0]
        simp [hu,hA,hQ,eq,hs,ih.1,ih.2,add_comm]
      have hu : f (n+1) = f n := by simp [f,List.range_succ,hA,hQ]
      simpa only [hu,if_neg hA,if_neg hQ] using ih
  have ha' : A.filter (· < w.length) = A :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp (ha hi)).1)
  have hq' : Q.filter (· < w.length) = Q :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp (hq hi)).1)
  simpa only [ha',hq',f,pick] using h w.length

lemma partition (w : List (Fin 2)) (A Q : Finset ℕ)
    (ha : A ⊆ (Finset.range w.length).filter (fun i => w[i]? = some 1))
    (hq : Q ⊆ (Finset.range w.length).filter (fun i => w[i]? = some 0)) :
    (Finset.range w.length) \ (A∪Q) =
      ((Finset.range w.length).filter (fun i => w[i]? = some 1) \ A) ∪
      ((Finset.range w.length).filter (fun i => w[i]? = some 0) \ Q) := by
  ext i
  have hA : i ∈ A → i < w.length ∧ w[i]? = some 1 := fun e => by simpa using ha e
  have hQ : i ∈ Q → i < w.length ∧ w[i]? = some 0 := fun e => by simpa using hq e
  have h : i < w.length → w[i]? = some 0 ∨ w[i]? = some 1 := by
    intro hi
    rw [List.getElem?_eq_getElem hi]
    generalize w[i] = a
    fin_cases a <;> simp
  simp only [mem_sdiff,mem_range,mem_union,mem_filter]
  have ne : (0:Fin 2) ≠ 1 := by decide
  grind

/-- A matching of the zero positions orients to a choice of one red
and one blue zero per edge, even if both orientations are possible. -/
lemma matching_split (Z : Finset ℕ) (R B : ℕ → ℕ)
    (h : ∀ U, ¬ (SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)).IsTutteViolator U) :
    ∃ Q : Finset ℕ, Q ⊆ Z ∧
      ∀ p : ℕ → ℤ, ∑ i ∈ Q, p (R i) = ∑ j ∈ Z \ Q, p (B j) := by
  classical
  let G := SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)
  obtain ⟨M,hm⟩ := (SimpleGraph.tutte (G:=G)).mpr h
  have ht := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm
  choose f hf using fun i => (ht i).exists
  have hf₂ (i : ↥Z) : f (f i) = i := hm.1.eq_of_adj_left (hf _) (hf i).symm
  have he (i : ↥Z) : i ≠ f i ∧ (R i = B (f i) ∨ R (f i) = B i) := M.adj_sub (hf i)
  let red := fun i : ↥Z => R i = B (f i) ∧ (R (f i) ≠ B i ∨ i.val < (f i).val)
  have hc (i : ↥Z) : red (f i) ↔ ¬ red i := by
    have hn : i.val ≠ (f i).val := fun e => (he i).1 (Subtype.ext e)
    have hh := (he i).2
    simp only [red,hf₂]
    omega
  let Q := Z.filter fun i => ∃ h : i ∈ Z, red ⟨i,h⟩
  have hq : Q ⊆ Z := filter_subset _ _
  have memQ (i : ↥Z) : i.val ∈ Q ↔ red i := by simp [Q,i.property]
  have memB (i : ↥Z) : i.val ∈ Z \ Q ↔ ¬ red i := by simp [memQ,i.property]
  refine ⟨Q,hq,?_⟩
  intro p
  refine Finset.sum_bij'
    (fun i hi => (f ⟨i,hq hi⟩).val)
    (fun j hj => (f ⟨j,(mem_sdiff.mp hj).1⟩).val) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact (memB _).mpr (by rw [hc]; exact not_not.mpr ((memQ ⟨i,hq hi⟩).mp hi))
  · intro j hj
    exact (memQ _).mpr ((hc _).mpr ((memB ⟨j,(mem_sdiff.mp hj).1⟩).mp hj))
  · intro i hi
    exact congrArg Subtype.val (hf₂ ⟨i,hq hi⟩)
  · intro j hj
    exact congrArg Subtype.val (hf₂ ⟨j,(mem_sdiff.mp hj).1⟩)
  · intro i hi
    exact congrArg p ((memQ ⟨i,hq hi⟩).mp hi).1

/-- The gap graph suffices for a shuffle. -/
lemma close_gaps (w : List (Fin 2)) (A : Finset ℕ)
    (ha : A ⊆ (Finset.range w.length).filter (fun i => w[i]? = some 1))
    (hc : A.card = ((Finset.range w.length).filter (fun i => w[i]? = some 1) \ A).card)
    (ht :
      let O := (Finset.range w.length).filter fun i => w[i]? = some 1
      let Z := (Finset.range w.length).filter fun i => w[i]? = some 0
      let R := fun i : ℕ => (A.filter (· < i)).card
      let B := fun i : ℕ => ((O \ A).filter (· < i)).card
      ∀ U, ¬ (SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)).IsTutteViolator U) :
    IsShuffleSquare w := by
  let O := (Finset.range w.length).filter fun i => w[i]? = some 1
  let Z := (Finset.range w.length).filter fun i => w[i]? = some 0
  let R := fun i : ℕ => (A.filter (· < i)).card
  let B := fun i : ℕ => ((O \ A).filter (· < i)).card
  obtain ⟨Q,hq,hw⟩ := matching_split Z R B ht
  obtain ⟨H,hn,hs⟩ := weights_exist
  obtain ⟨hr,hr'⟩ := scan H hn hs w A Q ha hq
  obtain ⟨hb,hb'⟩ := scan H hn hs w (O \ A) (Z \ Q) sdiff_subset sdiff_subset
  refine ⟨A∪Q,?_⟩
  rw [partition w A Q ha hq]
  apply equal_of_weights H hn hs
  · exact hr.trans (hc.trans hb.symm)
  · intro p
    exact (hr' p).trans ((hw p).trans (hb' p).symm)

/- The prices are equivalent to a permutation respecting gap
compatibility. Fixed points are allowed exactly at a position with
equal ranks. This is the relaxation of a fixed-point-free involution. -/
section
variable {V : Type} [Fintype V] {R B : V → ℕ}

theorem perm_of_unit (hp : ∀ p : ℕ → ℤ, (∀ j, -1 ≤ p j ∧ p j ≤ 1) →
    0 ≤ ∑ i, max (p (R i)) (-p (B i))) :
    ∃ f : Equiv.Perm V, ∀ i, R i = B (f i) ∨ R (f i) = B i := by
  classical
  let N := fun i : V => univ.filter (fun j => R i = B j ∨ R j = B i)
  have hall (s : Finset V) : s.card ≤ (s.biUnion N).card := by
    let r := s.image R
    let b := s.image B
    let p : ℕ → ℤ := fun t => (if t ∈ b then 1 else 0) - (if t ∈ r then 1 else 0)
    have h := hp p (by intro j; unfold p; split_ifs <;> decide)
    have e (i : V) :
        max (p (R i)) (-p (B i)) ≤
        (if i ∈ s.biUnion N then 1 else 0) - (if i ∈ s then 1 else 0) := by
      have h₁ : i ∈ s → R i ∈ r := fun hi => mem_image_of_mem _ hi
      have h₂ : i ∈ s → B i ∈ b := fun hi => mem_image_of_mem _ hi
      have h₃ : R i ∈ b → i ∈ s.biUnion N := by
        intro h
        obtain ⟨j,hj,e⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,Or.inr e.symm⟩⟩
      have h₄ : B i ∈ r → i ∈ s.biUnion N := by
        intro h
        obtain ⟨j,hj,e⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,Or.inl e⟩⟩
      unfold p
      rw [max_le_iff]
      constructor <;> split_ifs <;> first | decide | tauto
    have hu := h.trans (sum_le_sum (s:=univ) (fun i _ => e i))
    simp only [sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter] at hu
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,fun i => (mem_filter.mp (hm i)).2⟩

theorem all_prices (f : Equiv.Perm V)
    (hf : ∀ i, R i = B (f i) ∨ R (f i) = B i) (p : ℕ → ℤ) :
    0 ≤ ∑ i, max (p (R i)) (-p (B i)) := by
  let g := fun i => max (p (R i)) (-p (B i))
  have h (i : V) : 0 ≤ g i + g (f i) := by
    unfold g
    rcases hf i with e|e <;> rw [e] <;> omega
  have t := sum_nonneg (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,Equiv.sum_comp f g] at t
  change 0 ≤ ∑ i, g i
  omega

theorem three_values (Z : Finset ℕ) (R B : ℕ → ℕ) :
    (∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) ↔
    (∀ p : ℕ → ℤ, (∀ j, -1 ≤ p j ∧ p j ≤ 1) →
        0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) := by
  refine ⟨fun h p _ => h p,?_⟩
  intro h p
  let r : ↥Z → ℕ := fun i => R i
  let b : ↥Z → ℕ := fun i => B i
  have eq (p : ℕ → ℤ) :
      ∑ i, max (p (r i)) (-p (b i)) = ∑ i ∈ Z, max (p (R i)) (-p (B i)) :=
    sum_attach Z (fun i => max (p (R i)) (-p (B i)))
  obtain ⟨f,hf⟩ := perm_of_unit (R:=r) (B:=b)
    (fun p hp => by rw [eq]; exact h p hp)
  rw [←eq]
  exact all_prices f hf p

end

lemma finite_excess {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ d : ℕ, ∀ U : Set V, ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
        U.ncard + d := by
  classical
  let f := fun U : Set V => ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  refine ⟨∑ U : Set V, f U,?_⟩
  intro U
  have ht : f U ≤ ∑ T : Set V, f T :=
    Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact ht.trans (Nat.le_add_left _ _)

/-- Choose a rearrangement and a balanced marking passing the
three-valued gap price test.
For a zero at i, its best possible signed contribution is
max (p (R i)) (-p (B i)). -/
def H1 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) →
  ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ σ : Equiv.Perm (Fin 3),
      let v := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
      let O := (Finset.range v.length).filter fun i => v[i]? = some 1
      let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
      ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
        let R := fun i : ℕ => (A.filter (· < i)).card
        let B := fun i : ℕ => ((O \ A).filter (· < i)).card
        (∀ p : ℕ → ℤ, (∀ j, -1 ≤ p j ∧ p j ≤ 1) →
          0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i)))

/-- Among the price-feasible choices, improve any positive upper bound
on excess odd components after deletions by at least one. -/
def H2 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) →
  let feasible := fun d : ℕ =>
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let v := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (Finset.range v.length).filter fun i => v[i]? = some 1
        let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          let R := fun i : ℕ => (A.filter (· < i)).card
          let B := fun i : ℕ => ((O \ A).filter (· < i)).card
          (∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) ∧
          let G := SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)
          ∀ U : Set ↥Z, ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + d
  ∀ d : ℕ, feasible (d+1) → feasible d

theorem main : H1 → H2 → type_of% @OMA.S_shuffle_square_two_cuts.main := by
  intro h₁ h₂ w he
  let feasible := fun d : ℕ =>
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let v := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (Finset.range v.length).filter fun i => v[i]? = some 1
        let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          let R := fun i : ℕ => (A.filter (· < i)).card
          let B := fun i : ℕ => ((O \ A).filter (· < i)).card
          (∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) ∧
          let G := SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)
          ∀ U : Set ↥Z, ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + d
  have init : ∃ d, feasible d := by
    obtain ⟨a,b,c,hw,σ,A,ha,hc,hp⟩ := h₁ w he
    let v := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
    let O := (Finset.range v.length).filter fun i => v[i]? = some 1
    let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
    let R := fun i : ℕ => (A.filter (· < i)).card
    let B := fun i : ℕ => ((O \ A).filter (· < i)).card
    obtain ⟨d,h⟩ := finite_excess (SimpleGraph.fromRel (fun i j : ↥Z => R i = B j))
    exact ⟨d,a,b,c,hw,σ,A,ha,hc,(three_values Z R B).mpr hp,h⟩
  have descend (d : ℕ) (h : feasible d) : feasible 0 := by
    induction d with
    | zero => exact h
    | succ d ih => exact ih (h₂ w he d h)
  obtain ⟨d,h⟩ := init
  obtain ⟨a,b,c,hw,σ,A,ha,hc,_,hb⟩ := descend d h
  refine ⟨a,b,c,hw,σ,close_gaps _ A ha hc ?_⟩
  exact fun U => Nat.not_lt_of_ge (hb U)

end OMA.R_shuffle_square_two_cuts_R2
