import OMAStatements.S_mo_503485

open OMA.S_mo_503485
open MeasureTheory Set Filter Topology

namespace OMA.P_mo_503485

abbrev W := Set.Iio (Ordinal.omega.{0} 1)

theorem countable_below (a : Ordinal.{0}) (ha : a < Ordinal.omega.{0} 1) :
    (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
  have h : a.card < Cardinal.aleph 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact ha
  rw [← Cardinal.succ_aleph0, Order.lt_succ_iff] at h
  rw [← Cardinal.lift_aleph0.{1, 0}]
  exact Cardinal.lift_le.2 h

theorem sup_lt {ι : Type} [Countable ι] (f : ι → Ordinal.{0})
    (h : ∀ i, f i < Ordinal.omega.{0} 1) : iSup f < Ordinal.omega.{0} 1 :=
  Ordinal.iSup_lt_omega_one h

theorem zero_lt : (0 : Ordinal.{0}) < Ordinal.omega.{0} 1 := Ordinal.omega_pos 1

theorem succ_lt {a : Ordinal.{0}} (h : a < Ordinal.omega.{0} 1) :
    Order.succ a < Ordinal.omega.{0} 1 :=
  (Cardinal.isSuccLimit_omega 1).succ_lt h

section tree

variable {Z : Type} (K : List ℕ → Set Z)

/-- The points whose tree has rank at least a at the node s. -/
def E (a : Ordinal.{0}) (s : List ℕ) : Set Z :=
  K s ∩ ⋂ b : Set.Iio a, ⋃ n, E b.1 (s ++ [n])
termination_by a
decreasing_by exact b.2

theorem mem_E (a : Ordinal.{0}) (s : List ℕ) (z : Z) :
    z ∈ E K a s ↔ z ∈ K s ∧ ∀ b < a, ∃ n, z ∈ E K b (s ++ [n]) := by
  rw [E]; simp

theorem E_anti {a b : Ordinal.{0}} (h : a ≤ b) (s : List ℕ) : E K b s ⊆ E K a s := by
  intro z hz
  rw [mem_E] at hz ⊢
  exact ⟨hz.1, fun c hc => hz.2 c (hc.trans_le h)⟩

theorem E_meas [MeasurableSpace Z] (hK : ∀ s, MeasurableSet (K s)) (a : Ordinal.{0})
    (ha : a < Ordinal.omega.{0} 1) : ∀ s, MeasurableSet (E K a s) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro s
    rw [E]
    have : Countable (Set.Iio a) := (countable_below a ha).to_subtype
    exact (hK s).inter (MeasurableSet.iInter fun b => MeasurableSet.iUnion fun n =>
      ih b.1 b.2 (lt_trans b.2 ha) _)

/-- z has an infinite branch. -/
def Br (z : Z) : Prop := ∃ x : ℕ → ℕ, ∀ n, z ∈ K ((List.range n).map x)

theorem br_mem {z : Z} (h : Br K z) (a : Ordinal.{0}) : z ∈ E K a [] := by
  obtain ⟨x, hx⟩ := h
  have : ∀ n, z ∈ E K a ((List.range n).map x) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro n
      rw [mem_E]
      refine ⟨hx n, fun b hb => ⟨x n, ?_⟩⟩
      have := ih b hb (n + 1)
      simpa [List.range_succ] using this
  simpa using this 0

theorem br_of_step {z : Z} (G : List ℕ → Prop) (h0 : G []) (h1 : ∀ s, G s → z ∈ K s)
    (h2 : ∀ s, G s → ∃ n, G (s ++ [n])) : Br K z := by
  classical
  choose! g hg using h2
  let t : ℕ → List ℕ := fun n => Nat.rec [] (fun _ s => s ++ [g s]) n
  have ht : ∀ n, t (n + 1) = t n ++ [g (t n)] := fun n => rfl
  have hG : ∀ n, G (t n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [ht]; exact hg _ ih
  refine ⟨fun n => g (t n), fun n => ?_⟩
  have : (List.range n).map (fun n => g (t n)) = t n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ih, ht]; rfl
  rw [this]
  exact h1 _ (hG n)

theorem br_of_all {z : Z} (h : ∀ a < Ordinal.omega.{0} 1, z ∈ E K a []) : Br K z := by
  refine br_of_step K (fun s => ∀ a < Ordinal.omega.{0} 1, z ∈ E K a s) h
    (fun s hs => ((mem_E K _ _ _).1 (hs 0 zero_lt)).1) (fun s hs => ?_)
  by_contra hcon
  push Not at hcon
  choose f hf hf' using hcon
  have hs' := (mem_E K _ _ _).1 (hs (Order.succ (iSup f)) (succ_lt (sup_lt f hf)))
  obtain ⟨n, hn⟩ := hs'.2 (iSup f) (Order.lt_succ _)
  exact hf' n (E_anti K (Ordinal.le_iSup f n) _ hn)

/-- Rank stabilizes at stage a. -/
def Stab (a : Ordinal.{0}) : Set Z :=
  E K a [] ∩ ⋂ s : List ℕ, (E K a s)ᶜ ∪ E K (Order.succ a) s

theorem br_iff_stab (z : Z) : Br K z ↔ ∃ a < Ordinal.omega.{0} 1, z ∈ Stab K a := by
  constructor
  · intro h
    have : ∀ s : List ℕ, ∃ a < Ordinal.omega.{0} 1,
        (z ∉ E K a s) ∨ ∀ b < Ordinal.omega.{0} 1, z ∈ E K b s := by
      intro s
      by_cases hs : ∀ b < Ordinal.omega.{0} 1, z ∈ E K b s
      · exact ⟨0, zero_lt, Or.inr hs⟩
      · push Not at hs
        obtain ⟨a, ha, h⟩ := hs
        exact ⟨a, ha, Or.inl h⟩
    choose f hf hf' using this
    have hlt := sup_lt f hf
    refine ⟨iSup f, hlt, br_mem K h _, mem_iInter.2 fun s => ?_⟩
    rcases hf' s with h1 | h1
    · exact Or.inl fun h2 => h1 (E_anti K (Ordinal.le_iSup f s) _ h2)
    · exact Or.inr (h1 _ (succ_lt hlt))
  · rintro ⟨a, -, h0, h1⟩
    refine br_of_step K (fun s => z ∈ E K a s) h0 (fun s hs => ((mem_E K _ _ _).1 hs).1)
      (fun s hs => ?_)
    have h2 : z ∈ E K (Order.succ a) s := (mem_iInter.1 h1 s).resolve_left (fun h => h hs)
    exact ((mem_E K _ _ _).1 h2).2 a (Order.lt_succ a)

end tree

theorem unions {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (hS : AnalyticSet S) : UnionOfAleph1Borel S ∧ UnionOfAleph1Borel Sᶜ := by
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨f, hf, rfl⟩
  · refine ⟨⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp⟩,
      ⟨fun _ => univ, fun _ => MeasurableSet.univ, ?_⟩⟩
    have : Nonempty W := ⟨⟨0, zero_lt⟩⟩
    simp only [iUnion_const, compl_empty]
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let K : List ℕ → Set X := fun s => closure (f '' {x | (List.range s.length).map x = s})
  have hK : ∀ s, MeasurableSet (K s) := fun s => isClosed_closure.measurableSet
  have key : ∀ z, z ∈ range f ↔ Br K z := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, fun n => subset_closure ⟨x, by simp, rfl⟩⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      by_contra hne
      have hpos : 0 < dist (f x) z / 2 := half_pos (dist_pos.2 hne)
      have hnhds : f ⁻¹' Metric.ball (f x) (dist (f x) z / 2) ∈ 𝓝 x :=
        hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hpos)
      obtain ⟨U, hxU, hU, hUs⟩ : ∃ n : ℕ, True ∧ True ∧
          ∀ y : ℕ → ℕ, (∀ i < n, y i = x i) → y ∈ f ⁻¹' Metric.ball (f x) (dist (f x) z / 2) := by
        obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hnhds
        obtain ⟨I, u, hu, huV⟩ := isOpen_pi_iff.1 hVo x hxV
        refine ⟨I.sup id + 1, trivial, trivial, fun y hy => hV (huV fun i hi => ?_)⟩
        rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
        exact (hu i hi).2
      have h1 : K ((List.range U).map x) ⊆ Metric.closedBall (f x) (dist (f x) z / 2) := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        rintro _ ⟨y, hy, rfl⟩
        refine Metric.ball_subset_closedBall (hUs y fun i hi => ?_)
        have hy' : (List.range U).map y = (List.range U).map x := by simpa using hy
        exact (List.map_inj_left.1 hy') i (List.mem_range.2 hi)
      have h2 := h1 (hx U)
      rw [Metric.mem_closedBall, dist_comm] at h2
      linarith
  constructor
  · refine ⟨fun a => Stab K a.1, fun a => ?_, ?_⟩
    · exact (E_meas K hK _ a.2 _).inter (MeasurableSet.iInter fun s =>
        (E_meas K hK _ a.2 _).compl.union (E_meas K hK _ (succ_lt a.2) _))
    · ext z
      rw [key, br_iff_stab, mem_iUnion]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
  · refine ⟨fun a => (E K a.1 [])ᶜ, fun a => (E_meas K hK _ a.2 _).compl, ?_⟩
    ext z
    rw [mem_compl_iff, key, mem_iUnion]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      exact h (br_of_all K fun a ha => not_not.1 (hcon ⟨a, ha⟩))
    · rintro ⟨a, ha⟩ h
      exact ha (br_mem K h _)

theorem sigma12 {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (hS : IsSigma12 S) : UnionOfAleph1Borel S := by
  obtain ⟨C, hC, rfl⟩ := hS
  borelize (ℕ → ℕ)
  obtain ⟨B, hB, hBC⟩ := (unions Cᶜ hC).2
  rw [compl_compl] at hBC
  have h1 : ∀ a, UnionOfAleph1Borel (Prod.fst '' B a) := fun a =>
    (unions _ ((hB a).analyticSet.image_of_continuous continuous_fst)).1
  choose D hD hD' using h1
  have hinf : Infinite W := by
    refine Infinite.of_injective (fun n : ℕ => (⟨(n : Ordinal), ?_⟩ : W)) ?_
    · exact (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one
    · intro m n h
      exact Nat.cast_injective (congrArg Subtype.val h)
  obtain ⟨e⟩ : Nonempty (W ≃ W × W) := by
    refine Cardinal.eq.1 ?_
    have h := Cardinal.mul_eq_self (Cardinal.infinite_iff.1 hinf)
    simpa [Cardinal.mk_prod] using h.symm
  refine ⟨fun a => D (e a).1 (e a).2, fun a => hD _ _, ?_⟩
  rw [hBC, image_iUnion]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    rw [hD', mem_iUnion] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨e.symm (a, b), by simpa using hb⟩
  · rintro ⟨a, ha⟩
    refine ⟨(e a).1, ?_⟩
    rw [hD', mem_iUnion]
    exact ⟨_, ha⟩

theorem nullMeas {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (hμ : Aleph1Additive μ) (S : Set X) (hS : UnionOfAleph1Borel S) : NullMeasurableSet S μ := by
  obtain ⟨B, hB, rfl⟩ := hS
  obtain ⟨ν, hν, hμν, hνμ⟩ : ∃ ν : Measure X, IsFiniteMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ :=
    ⟨μ.toFinite, inferInstance, absolutelyContinuous_toFinite μ, toFinite_absolutelyContinuous μ⟩
  let U : W → Set X := fun a => ⋃ b : {b : W // b ≤ a}, B b.1
  have hcount : ∀ a : W, Countable {b : W // b ≤ a} := by
    intro a
    have : Countable (Set.Iio (Order.succ a.1)) :=
      (countable_below _ (succ_lt a.2)).to_subtype
    refine Function.Injective.countable
      (f := fun b : {b : W // b ≤ a} => (⟨b.1.1, Order.lt_succ_of_le (Subtype.coe_le_coe.2 b.2)⟩ : Set.Iio (Order.succ a.1))) ?_
    intro b c h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  have hU : ∀ a, MeasurableSet (U a) := fun a => by
    have := hcount a
    exact MeasurableSet.iUnion fun b => hB _
  have hmono : ∀ {a b : W}, a ≤ b → U a ⊆ U b := by
    intro a b hab z hz
    obtain ⟨c, hc⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨⟨c.1, c.2.trans hab⟩, hc⟩
  obtain ⟨m, hm⟩ : ∃ m : W, ∀ a, ν (U a) ≤ ν (U m) := by
    obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sSup
      (S := range fun a : W => ν (U a)) ⟨ν (U ⟨0, zero_lt⟩), ⟨0, zero_lt⟩, rfl⟩ (OrderTop.bddAbove _)
    choose v hv using hu'
    let m : W := ⟨iSup fun n => (v n).1, sup_lt _ fun n => (v n).2⟩
    refine ⟨m, fun a => (le_sSup (a := ν (U a)) (mem_range_self a)).trans (le_of_tendsto' hu fun n => ?_)⟩
    rw [← hv]
    exact measure_mono (hmono (Ordinal.le_iSup (fun n => (v n).1) n))
  have hnull : ∀ a, μ (U a \ U m) = 0 := by
    intro a
    apply hμν
    rcases le_total a m with h | h
    · rw [sdiff_eq_empty.2 (hmono h), measure_empty]
    · rw [measure_sdiff (hmono h) (hU m).nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_eq_zero_of_le (hm a)
  have h3 : (⋃ a, B a) = U m ∪ ⋃ a, (U a \ U m) := by
    ext z
    simp only [mem_union, mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨a, ha⟩
      by_cases h : z ∈ U m
      · exact Or.inl h
      · exact Or.inr ⟨a, mem_iUnion.2 ⟨⟨a, le_rfl⟩, ha⟩, h⟩
    · rintro (h | ⟨a, h, -⟩) <;>
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        exact ⟨b.1, hb⟩
  rw [h3]
  exact (hU m).nullMeasurableSet.union (NullMeasurableSet.of_null (hμ _ hnull))

end OMA.P_mo_503485

open OMA.P_mo_503485

theorem OMA.solution : type_of% @OMA.S_mo_503485.main := by
  intro X _ _ _ _
  exact ⟨unions, sigma12, fun μ _ hμ S hS => nullMeas μ hμ S (sigma12 S hS)⟩
