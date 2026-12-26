import OMAStatements.S_opg_negative_association_in_uniform_forests
import Mathlib

-- Credit: @erubboli
namespace OMA.R_opg_negative_association_in_uniform_forests_R2
open OMA.S_opg_negative_association_in_uniform_forests SimpleGraph Set
open scoped Classical

/-- Two edges indistinguishable by minimal dependent sets (a series pair). -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    (∀ C ⊆ G.edgeSet, Minimal (fun F => ¬ (fromEdgeSet F).IsAcyclic) C → (e ∈ C ↔ f ∈ C)) →
    numForests G {e,f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The remaining weighted problem has one bit for each distinct cycle
incidence pattern, not one per edge. Complete classes have weight one;
incomplete classes have weight equal to the number of proper subsets. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (I : Type) [Fintype I] [DecidableEq I] (B : I → Set (Sym2 V)),
    (∀ i, (B i).Nonempty) → (⋃ i, B i) = G.edgeSet →
    (∀ i j, ∀ x ∈ B i, ∀ y ∈ B j, (i = j ↔ ∀ C ⊆ G.edgeSet,
      Minimal (fun F => ¬ (fromEdgeSet F).IsAcyclic) C → (x ∈ C ↔ y ∈ C))) →
    let Z := fun J : Finset I => ∑ S : Set I,
      if (fromEdgeSet (⋃ i ∈ S, B i)).IsAcyclic ∧ Disjoint S (J : Set I) then
        ∏ i, (if i ∈ S then 1 else 2 ^ (B i).ncard - 1 : ℕ) else 0
    ∀ i j : I, i ≠ j → Z {i,j} * Z ∅ ≤ Z {i} * Z {j}

section Counting
variable {X I : Type} [Fintype X] [Fintype I]

lemma ncard_as_card (T : Set X) : T.ncard = Fintype.card ↥T := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

lemma by_mask (T : Set X) (mask : X → I) :
    T.ncard = ∑ S, {x | x ∈ T ∧ mask x = S}.ncard := by
  let f : ↥T → I := fun x => mask x.val
  have count := Fintype.sum_fiberwise f (fun _ => (1:ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at count
  rw [ncard_as_card, ← count]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun := fun a => ⟨a.val.val, a.val.prop, a.prop⟩
    invFun := fun a => ⟨⟨a.val,a.prop.1⟩,a.prop.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Independent choices on disjoint classes. The assembly map takes their union. -/
lemma cell_count (B : I → Set X) (pair : Pairwise (fun i j => Disjoint (B i) (B j)))
    (P : I → Set (Set X)) (sub : ∀ i, ∀ U ∈ P i, U ⊆ B i) :
    {F | F ⊆ ⋃ i, B i ∧ ∀ i, F ∩ B i ∈ P i}.ncard = ∏ i, (P i).ncard := by
  have restrict (g : ∀ i, ↥(P i)) (j : I) : (⋃ i, (g i).val) ∩ B j = (g j).val := by
    ext x
    constructor
    · rintro ⟨hx,hj⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have eq : i = j := by
        by_contra ne
        exact Set.disjoint_left.mp (pair ne) (sub i _ (g i).prop hi) hj
      subst i
      exact hi
    · exact fun h => ⟨mem_iUnion.mpr ⟨j,h⟩,sub j _ (g j).prop h⟩
  conv_rhs => simp only [ncard_as_card]
  rw [← Nat.card_coe_set_eq, ← Fintype.card_pi, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine {
    toFun := fun F i => ⟨F.val ∩ B i, F.prop.2 i⟩
    invFun := fun g => ⟨⋃ i, (g i).val, iUnion_mono fun i => sub i _ (g i).prop,
      fun j => by rw [restrict]; exact (g j).prop⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro F
    apply Subtype.ext
    change (⋃ i, F.val ∩ B i) = F.val
    rw [← inter_iUnion, inter_eq_self_of_subset_left F.prop.1]
  · intro g
    funext i
    exact Subtype.ext (restrict g i)

/-- Restricting a class to be complete, proper, or to miss one marked
edge gives respectively one, 2^k−1, or 2^(k−1) choices. -/
lemma local_weight (B A : Set X) (c m : Prop) [Decidable c] [Decidable m] (h : m ↔ ¬ Disjoint B A)
    (unique : ∀ a ∈ B, a ∈ A → ∀ b ∈ B, b ∈ A → a = b) :
    {U | U ⊆ B ∧ (B ⊆ U ↔ c) ∧ Disjoint U A}.ncard *
        (if m then 2^B.ncard - 1 else 1) =
      if ¬ (c ∧ m) then
        (if c then 1 else 2^B.ncard - 1) * (if m then 2^(B.ncard-1) else 1) else 0 := by
  by_cases hm : m
  · obtain ⟨a,ha,hA⟩ := Set.not_disjoint_iff.mp (h.mp hm)
    by_cases hc : c
    · have empty : {U | U ⊆ B ∧ (B ⊆ U ↔ c) ∧ Disjoint U A} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro U hu
        exact Set.disjoint_left.mp hu.2.2 ((hu.2.1.mpr hc) ha) hA
      rw [empty]; simp [hm,hc]
    · have eq : {U | U ⊆ B ∧ (B ⊆ U ↔ c) ∧ Disjoint U A} = 𝒫 (B \ {a}) := by
        ext U
        constructor
        · intro hu x hx
          exact ⟨hu.1 hx, fun e => Set.disjoint_left.mp hu.2.2 hx ((show x = a from e).symm ▸ hA)⟩
        · intro hu
          change U ⊆ B \ {a} at hu
          refine ⟨fun _ hx => (hu hx).1, iff_of_false (fun k => (hu (k ha)).2 rfl) hc, ?_⟩
          exact Set.disjoint_left.mpr fun x hx hy => (hu hx).2 (unique x (hu hx).1 hy a ha hA)
      rw [eq, Set.ncard_powerset, Set.ncard_sdiff_singleton_of_mem ha]
      simp [hc, hm, mul_comm]
  · have dis : Disjoint B A := not_not.mp (mt h.mpr hm)
    by_cases hc : c
    · have eq : {U | U ⊆ B ∧ (B ⊆ U ↔ c) ∧ Disjoint U A} = {B} := by
        ext U
        exact ⟨fun hu => Set.Subset.antisymm hu.1 (hu.2.1.mpr hc), fun e => by
          change U = B at e; subst U; exact ⟨Set.Subset.rfl, iff_of_true Set.Subset.rfl hc, dis⟩⟩
      rw [eq]; simp [hc,hm]
    · have eq : {U | U ⊆ B ∧ (B ⊆ U ↔ c) ∧ Disjoint U A} = 𝒫 B \ {B} := by
        ext U
        exact ⟨fun hu => ⟨hu.1, fun e => hc (hu.2.1.mp ((show U = B from e) ▸ Set.Subset.rfl))⟩,
          fun hu => ⟨hu.1, iff_of_false (fun k => hu.2 (Set.Subset.antisymm hu.1 k)) hc,
            dis.mono_left hu.1⟩⟩
      rw [eq, Set.ncard_sdiff_singleton_of_mem (show B ∈ 𝒫 B from Set.Subset.rfl), Set.ncard_powerset]
      simp [hm,hc]
end Counting

section Profiles
variable {X I : Type} [Fintype X]

/-- Each minimal forbidden set is a union of cells. Thus membership of a
subset F in the hereditary family is determined by the cells it contains
in full. -/
lemma saturated (E : Set X) (P : Set X → Prop) (down : ∀ F H, F ⊆ H → P H → P F)
    (B : I → Set X) (cover : (⋃ i, B i) = E)
    (same : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, ∀ C ⊆ E, Minimal (fun F => ¬ P F) C → x ∈ C → y ∈ C)
    (F : Set X) (sub : F ⊆ E) : P F ↔ P (⋃ i ∈ {j | B j ⊆ F}, B i) := by
  constructor
  · exact down _ _ (iUnion₂_subset fun _ h => h)
  intro good
  by_contra bad
  obtain ⟨C, ⟨cf, dep⟩, minimal⟩ := (Set.toFinite {C | C ⊆ F ∧ ¬ P C}).exists_minimal
    ⟨F,Set.Subset.rfl,bad⟩
  have mc : Minimal (fun H => ¬ P H) C :=
    ⟨dep, fun Y hY h => minimal ⟨h.trans cf,hY⟩ h⟩
  apply dep
  refine down _ _ ?_ good
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ sub (cf hx) : x ∈ ⋃ i, B i)
  exact mem_iUnion₂.mpr ⟨i, fun y hy => cf (same i x hi y hy C (cf.trans sub) mc hx), hi⟩

variable [Fintype I]

lemma complete_count (E : Set X) (P : Set X → Prop) (B : I → Set X)
    (cover : (⋃ i, B i) = E) (pair : Pairwise (fun i j => Disjoint (B i) (B j)))
    (sat : ∀ F ⊆ E, P F ↔ P (⋃ i ∈ {j | B j ⊆ F}, B i)) (A : Set X) (S : Set I) :
    {F | (F ⊆ E ∧ P F ∧ Disjoint F A) ∧ {i | B i ⊆ F} = S}.ncard =
      if P (⋃ i ∈ S, B i) then
        ∏ i, {U | U ⊆ B i ∧ (B i ⊆ U ↔ i ∈ S) ∧ Disjoint U A}.ncard else 0 := by
  split_ifs with ok
  · let T := fun i => {U | U ⊆ B i ∧ (B i ⊆ U ↔ i ∈ S) ∧ Disjoint U A}
    rw [← cell_count B pair T (fun i _ h => h.1)]
    congr 1
    ext F
    constructor
    · rintro ⟨⟨sub, -, dis⟩, eq⟩
      refine ⟨by rwa [cover], fun i => ⟨inter_subset_right, ?_, dis.mono_left inter_subset_left⟩⟩
      rw [← eq]
      exact ⟨fun h _ hx => (h hx).1, fun h _ hx => ⟨h hx,hx⟩⟩
    · rintro ⟨sub, cells⟩
      rw [cover] at sub
      have eq : {i | B i ⊆ F} = S := by
        ext i
        exact ⟨fun h => (cells i).2.1.mp (fun _ hx => ⟨h hx,hx⟩),
          fun h _ hx => ((cells i).2.1.mpr h hx).1⟩
      refine ⟨⟨sub,(sat F sub).mpr (by rwa [eq]), Set.disjoint_left.mpr ?_⟩,eq⟩
      intro x hx ha
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ sub hx : x ∈ ⋃ i, B i)
      exact Set.disjoint_left.mp (cells i).2.2 ⟨hx,hi⟩ ha
  · apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
    apply Set.eq_empty_of_forall_notMem
    rintro F ⟨⟨sub, good, -⟩, eq⟩
    apply ok
    rw [← eq]
    exact (sat F sub).mp good

/-- Exact change of measure for any collection of forbidden edges with
at most one edge in each class. Cross multiplication keeps it integral. -/
lemma scale (E : Set X) (P : Set X → Prop) (B : I → Set X)
    (cover : (⋃ i, B i) = E) (pair : Pairwise (fun i j => Disjoint (B i) (B j)))
    (sat : ∀ F ⊆ E, P F ↔ P (⋃ i ∈ {j | B j ⊆ F}, B i))
    (A : Set X) (J : Finset I) (hit : ∀ i, i ∈ J ↔ ¬ Disjoint (B i) A)
    (unique : ∀ i, ∀ a ∈ B i, a ∈ A → ∀ b ∈ B i, b ∈ A → a = b) :
    {F | F ⊆ E ∧ P F ∧ Disjoint F A}.ncard * (∏ i ∈ J, (2^(B i).ncard - 1 : ℕ)) =
      (∑ S : Set I, if P (⋃ i ∈ S, B i) ∧ Disjoint S (J : Set I) then
        ∏ i, (if i ∈ S then 1 else 2 ^ (B i).ncard - 1 : ℕ) else 0) *
      (∏ i ∈ J, (2^((B i).ncard-1) : ℕ)) := by
  rw [by_mask _ (fun F => {i | B i ⊆ F}), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Set.mem_ofPred_eq]
  rw [complete_count E P B cover pair sat A S]
  by_cases good : P (⋃ i ∈ S, B i)
  · rw [if_pos good]
    have prod (f : I → ℕ) : (∏ i ∈ J, f i) = ∏ i, if i ∈ J then f i else 1 := by
      rw [← Finset.prod_filter]; simp
    rw [prod (fun i => 2^(B i).ncard - 1), prod (fun i => 2^((B i).ncard-1)),
      ← Finset.prod_mul_distrib]
    have weight (i : I) := local_weight (B i) A (i ∈ S) (i ∈ J) (hit i) (unique i)
    rw [show (∏ i, {U | U ⊆ B i ∧ (B i ⊆ U ↔ i ∈ S) ∧ Disjoint U A}.ncard *
        (if i ∈ J then 2^(B i).ncard - 1 else 1)) =
        ∏ i, (if ¬ (i ∈ S ∧ i ∈ J) then (if i ∈ S then 1 else 2^(B i).ncard - 1 : ℕ) *
          (if i ∈ J then 2^((B i).ncard-1) else 1) else 0) from
        Finset.prod_congr rfl fun i _ => weight i]
    rw [Finset.prod_ite_zero, Finset.prod_mul_distrib]
    have dis : (∀ i ∈ (Finset.univ : Finset I), ¬ (i ∈ S ∧ i ∈ J)) ↔
        Disjoint S (J : Set I) := by
      simp [Set.disjoint_left]
    simp only [dis, good, true_and, ite_mul, zero_mul]
  · simp [good]

end Profiles

section Forests
variable {V : Type} [Fintype V]

/-- Negative correlation is unchanged by complementing both indicators. -/
lemma complements (G : SimpleGraph V) (e f : Sym2 V) :
    let D := fun A : Set (Sym2 V) =>
      {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ Disjoint F A}.ncard
    D {e,f} * D ∅ ≤ D {e} * D {f} →
      numForests G {e,f} * numForests G ∅ ≤ numForests G {e} * numForests G {f} := by
  intro D h
  let T := {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic}
  let U := fun x => {F ∈ T | x ∈ F}
  have empty : D ∅ = T.ncard := by simp [D,T]
  have empty' : numForests G ∅ = T.ncard := by simp [numForests,T]
  have single (x : Sym2 V) : numForests G {x} = (U x).ncard := by
    simp [numForests,U,T,and_assoc]
  have both : numForests G {e,f} = (U e ∩ U f).ncard := by
    unfold numForests
    congr 1
    ext F
    simp only [U,T,mem_inter_iff,mem_ofPred_eq,insert_subset_iff,singleton_subset_iff]
    tauto
  have split (x : Sym2 V) : D {x} + (U x).ncard = T.ncard := by
    have eq : {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ Disjoint F {x}} = T \ U x := by
      ext F
      simp only [U,T,disjoint_singleton_right,mem_sdiff,mem_ofPred_eq]
      tauto
    unfold D
    rw [eq]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)
  have split₂ : D {e,f} + (U e ∪ U f).ncard = T.ncard := by
    have eq : {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ Disjoint F {e,f}} =
        T \ (U e ∪ U f) := by
      ext F
      simp only [U,T,disjoint_insert_right,disjoint_singleton_right,mem_union,mem_sdiff,mem_ofPred_eq]
      tauto
    unfold D
    rw [eq]
    exact Set.ncard_sdiff_add_ncard_of_subset (union_subset (fun _ h => h.1) (fun _ h => h.1))
  rw [both, empty', single, single]
  rw [empty] at h
  have ee := split e
  have ff := split f
  have un := Set.ncard_union_add_ncard_inter (U e) (U f)
  nlinarith only [h,congrArg (fun k => k * T.ncard) split₂,
    congrArg (fun k => k * T.ncard) un, congrArg (fun k => k * T.ncard) ff,
    congrArg (fun k => k * D {f}) ee, congrArg (fun k => k * (U e).ncard) ff]

lemma same_class : H1 := by
  intro V _ G e f he hf ne twins
  apply complements
  let T := fun A : Set (Sym2 V) =>
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ Disjoint F A}
  have free (F : Set (Sym2 V)) (h : F ∈ T {e,f}) : insert f F ∈ T {e} := by
    have sub := insert_subset hf h.1
    have left : e ∉ F := fun hx => Set.disjoint_left.mp h.2.2 hx (by simp)
    have outside : e ∉ insert f F := by simp [ne,left]
    refine ⟨sub,?_, disjoint_singleton_right.mpr outside⟩
    by_contra bad
    obtain ⟨C, ⟨cs, dep⟩, mini⟩ := (Set.toFinite {C | C ⊆ insert f F ∧
      ¬ (fromEdgeSet C).IsAcyclic}).exists_minimal ⟨_,Set.Subset.rfl,bad⟩
    have fc : f ∉ C := fun hc => outside (cs ((twins C (cs.trans sub)
      ⟨dep, fun _ h1 h2 => mini ⟨h2.trans cs,h1⟩ h2⟩).mpr hc))
    exact dep (h.2.1.anti (fromEdgeSet_mono (fun x hx =>
      (cs hx).resolve_left (fun eq => fc (eq ▸ hx)))))
  have first : 2 * (T {e,f}).ncard ≤ (T {e}).ncard := by
    have sub : T {e,f} ⊆ T {e} := fun _ h => ⟨h.1,h.2.1,h.2.2.mono_right (by simp)⟩
    have miss (F) (h : F ∈ T {e,f}) : f ∉ F := fun hx => Set.disjoint_left.mp h.2.2 hx (by simp)
    have le : (T {e,f}).ncard ≤ (T {e} \ T {e,f}).ncard := by
      apply Set.ncard_le_ncard_of_injOn (insert f)
      · intro F h
        exact ⟨free F h,fun hb => miss _ hb (mem_insert _ _)⟩
      · intro F h H k eq
        have e' := congrArg (fun U : Set (Sym2 V) => U \ {f}) eq
        simpa [miss F h,miss H k] using e'
    have := Set.ncard_sdiff_add_ncard_of_subset sub
    omega
  have second : (T ∅).ncard ≤ 2 * (T {f}).ncard := by
    have sub : T {f} ⊆ T ∅ := fun _ h => ⟨h.1,h.2.1,by simp⟩
    have present (F) (h : F ∈ T ∅ \ T {f}) : f ∈ F := by
      by_contra miss
      exact h.2 ⟨h.1.1,h.1.2.1,disjoint_singleton_right.mpr miss⟩
    have le : (T ∅ \ T {f}).ncard ≤ (T {f}).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun F => F \ {f})
      · intro F h
        exact ⟨sdiff_subset.trans h.1.1,h.1.2.1.anti (fromEdgeSet_mono sdiff_subset),by simp⟩
      · intro F h H k eq
        have e' := congrArg (insert f) eq
        simpa [present F h,present H k] using e'
    have := Set.ncard_sdiff_add_ncard_of_subset sub
    omega
  exact (Nat.mul_le_mul_left _ second).trans (by rw [← mul_assoc, mul_comm _ 2]; exact Nat.mul_le_mul_right _ first)

end Forests

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → type_of% @OMA.S_opg_negative_association_in_uniform_forests.main := by
  intro same weighted V _ G e f he hf ne
  let P := fun F : Set (Sym2 V) => (fromEdgeSet F).IsAcyclic
  let sig := fun x : Sym2 V => {C | C ⊆ G.edgeSet ∧ Minimal (fun F => ¬ P F) C ∧ x ∈ C}
  have equiv (x y : Sym2 V) : sig x = sig y ↔ ∀ C ⊆ G.edgeSet,
      Minimal (fun F => ¬ P F) C → (x ∈ C ↔ y ∈ C) := by
    constructor
    · intro h C sub mc
      have := Set.ext_iff.mp h C
      simpa [sig, sub, mc] using this
    · intro h
      ext C
      exact ⟨fun hx => ⟨hx.1,hx.2.1,(h C hx.1 hx.2.1).mp hx.2.2⟩,
        fun hy => ⟨hy.1,hy.2.1,(h C hy.1 hy.2.1).mpr hy.2.2⟩⟩
  by_cases equal : sig e = sig f
  · exact same V G e f he hf ne ((equiv e f).mp equal)
  let I := ↥(sig '' G.edgeSet)
  let B := fun i : I => {x ∈ G.edgeSet | sig x = i.val}
  have nonempty (i : I) : (B i).Nonempty := i.prop
  have cover : (⋃ i, B i) = G.edgeSet := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hx⟩ := mem_iUnion.mp h
      exact hx.1
    · intro hx
      exact mem_iUnion.mpr ⟨⟨sig x,mem_image_of_mem _ hx⟩,hx,rfl⟩
  have slots (i j : I) (x : Sym2 V) (hx : x ∈ B i) (y : Sym2 V) (hy : y ∈ B j) :
      i = j ↔ ∀ C ⊆ G.edgeSet, Minimal (fun F => ¬ P F) C → (x ∈ C ↔ y ∈ C) := by
    rw [← equiv x y, hx.2, hy.2]
    exact Subtype.ext_iff
  have pair : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij (Subtype.ext (hx.2.symm.trans hy.2))
  have sat := saturated G.edgeSet P (fun _ _ h p => p.anti (fromEdgeSet_mono h)) B cover
    (fun i x hx y hy C hc mc => ((slots i i x hx y hy).mp rfl C hc mc).mp)
  let i : I := ⟨sig e,mem_image_of_mem _ he⟩
  let j : I := ⟨sig f,mem_image_of_mem _ hf⟩
  have ij : i ≠ j := fun eq => equal (congrArg Subtype.val eq)
  have left (k : I) : e ∈ B k ↔ k = i :=
    ⟨fun h => Subtype.ext h.2.symm, fun h => by subst k; exact ⟨he,rfl⟩⟩
  have right (k : I) : f ∈ B k ↔ k = j :=
    ⟨fun h => Subtype.ext h.2.symm, fun h => by subst k; exact ⟨hf,rfl⟩⟩
  let W := fun k : I => (2^(B k).ncard - 1 : ℕ)
  let L := fun k : I => (2^((B k).ncard-1) : ℕ)
  let Z := fun J : Finset I => ∑ S : Set I,
    if P (⋃ i ∈ S, B i) ∧ Disjoint S (J : Set I) then
      ∏ i, (if i ∈ S then 1 else W i) else 0
  let D := fun A : Set (Sym2 V) => {F | F ⊆ G.edgeSet ∧ P F ∧ Disjoint F A}.ncard
  have scaled (A : Set (Sym2 V)) (J : Finset I) (hit : ∀ k, k ∈ J ↔ ¬ Disjoint (B k) A)
      (once : ∀ k, ∀ a ∈ B k, a ∈ A → ∀ b ∈ B k, b ∈ A → a = b) :
      D A * (∏ k ∈ J, W k) = Z J * ∏ k ∈ J, L k :=
    scale G.edgeSet P B cover pair sat A J hit once
  have zero : D ∅ = Z ∅ := by
    simpa using scaled ∅ ∅ (by simp) (by simp)
  have a : D {e} * W i = Z {i} * L i := by
    simpa using scaled {e} {i} (by simp [left]) (by simp; grind)
  have b : D {f} * W j = Z {j} * L j := by
    simpa using scaled {f} {j} (by simp [right]) (by simp; grind)
  have ab : D {e,f} * (W i * W j) = Z {i,j} * (L i * L j) := by
    have hit : ∀ k, k ∈ ({i,j} : Finset I) ↔ ¬ Disjoint (B k) {e,f} := by
      simp only [Finset.mem_insert, Finset.mem_singleton, disjoint_insert_right,
        disjoint_singleton_right, left, right]
      tauto
    have once : ∀ k, ∀ a ∈ B k, a ∈ ({e,f} : Set (Sym2 V)) →
        ∀ b ∈ B k, b ∈ ({e,f} : Set (Sym2 V)) → a = b := by
      intro k a ha h b hb h'
      simp only [mem_insert_iff, mem_singleton_iff] at h h'
      rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> first | rfl | exact
        (ij (((left _).mp ha).symm.trans ((right _).mp hb))).elim | exact
        (ij (((left _).mp hb).symm.trans ((right _).mp ha))).elim
    simpa [ij] using scaled {e,f} {i,j} hit once
  have pos (k : I) : 0 < W k := by
    have h := (Set.ncard_pos (Set.toFinite _)).mpr (nonempty k)
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) h.ne')
  have corr : Z {i,j} * Z ∅ ≤ Z {i} * Z {j} := weighted V G I B nonempty cover slots i j ij
  apply complements
  change D {e,f} * D ∅ ≤ D {e} * D {f}
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos i) (pos j))
  calc
    _ = (D {e,f} * (W i * W j)) * D ∅ := by ring
    _ = (Z {i,j} * Z ∅) * (L i * L j) := by rw [ab,zero]; ring
    _ ≤ (Z {i} * Z {j}) * (L i * L j) := Nat.mul_le_mul_right _ corr
    _ = (D {e} * W i) * (D {f} * W j) := by rw [a,b]; ring
    _ = _ := by ring

end OMA.R_opg_negative_association_in_uniform_forests_R2
